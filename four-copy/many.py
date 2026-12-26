"""Generate and independently check applications of the Jang/Beisel patterns.
Uses Adam Karabatakis's copy_checks and check_seed unmodified.
"""
import lzma,sys,hashlib
from pathlib import Path
from copy_checks import pattern_proof,mark,check
from check_seed import verify
from validate import path
CASES={'7-7-8':(7,7,715,4999),'7-8-9':(12,7,715,8569),'9-9-10':(12,9,1975,23689)}
def run(key,write=False):
 m,r,value,goal=CASES[key];n=value-1
 seed=path(f'3-{r}-{r}',value)
 data=verify(seed.read_bytes(),101 if r==7 else 281)
 rc,t,_=pattern_proof(m,r-1)
 caps=[2*t+1,r,rc+1]
 order=sorted(range(3),key=caps.__getitem__)
 check(sorted(caps)==list(map(int,key.split('-'))) and goal==m*n+1,'claim')
 tr=bytes(48+order.index(i) for i in range(3))
 S=data.translate(bytes.maketrans(b'012',tr))
 blue,green,red=(bytes([j]) for j in tr)
 file=path(key,goal)
 if write:
  rows=[bytearray(blue*n) for i in range(n)]
  k=0
  for i in range(n):
   for j in range(i+1,n):
    rows[i][j]=rows[j][i]=S[k];k+=1
  with lzma.open(file,'wb',preset=3) as out:
   for i in range(m):
    for v in range(n):
     row=rows[v][v+1:]
     for j in range(i+1,m):
      symbol=mark(m,i,j)
      if symbol=='Q':row.extend(rows[v])
      else:
       start=len(row);row.extend(blue*n)
       if symbol=='P':row[start+v]=red[0]
     out.write(row)
   out.write(b'\n')
  return
 offsets=[i*(2*n-i-1)//2 for i in range(n)]
 with lzma.open(file,'rb') as inp:
  for i in range(m):
   for x in range(n):
    right=S[offsets[x]:offsets[x]+n-1-x]
    left=bytes(S[offsets[y]+x-y-1] for y in range(x))
    check(inp.read(len(right))==right,'within layer')
    for j in range(i+1,m):
     k=mark(m,i,j)
     row=inp.read(n)
     check(row[x:x+1]==(red if k=='P' else blue),'diagonal')
     check(row[:x]+row[x+1:]==(left+right if k=='Q' else blue*(n-1)),'off diagonal')
  check(inp.read()==b'\n','trailing bytes')
 print('PASS',key,goal,'edges',(goal-1)*(goal-2)//2,'xz',hashlib.sha256(file.read_bytes()).hexdigest(),flush=True)
if __name__=='__main__':
 for key in [k for k in sys.argv[1:] if k!='--write'] or CASES:
  if '--write' in sys.argv:run(key,True)
  run(key)
