"""Check and regenerate monochromatic joins. Python 3.10+, standard library.
The large three-color inputs are bound to their separately checked hashes.
"""
import hashlib,lzma,sys
from pathlib import Path
from itertools import combinations
D=Path(__file__).resolve().parent
CASES={
 '7-8-10':('7-8-9',8569,2,219,'15267ee47e646c1cbc101a04ae87868880af37c2145ddaa507c0d3dc078d1b03'),
}
def check(ok):
 if not ok:raise ValueError('check failed')
def clique(adj,S,k):
 if k==1:return bool(S)
 while S.bit_count()>=k:
  bit=S&-S;S^=bit
  if clique(adj,S&adj[bit.bit_length()-1],k-1):return True
 return False
def graph(a,b,m):
 s=(D/f'ramsey-{a}-{b}-lower-{m+1}.g6').read_bytes().strip()
 check(s[0]==126 and sum((s[i]-63)<<(6*(3-i)) for i in (1,2,3))==m)
 bits=iter((x-63)>>i&1 for x in s[4:] for i in range(5,-1,-1))
 A=[0]*m
 for j in range(m):
  for i in range(j):
   if next(bits):A[i]|=1<<j;A[j]|=1<<i
 full=(1<<m)-1
 check(not clique(A,full,a))
 check(not clique([full^v^(1<<i) for i,v in enumerate(A)],full,b))
 return A
def run(key,write=False):
 sys.path.insert(0,str(D.parent/'four-copy'))
 import many
 many.run('7-8-9')
 source,value,c,small,digest=CASES[key]
 caps=list(map(int,source.split('-')));caps[c]+=1
 check(caps==list(map(int,key.split('-'))))
 i,j=[x for x in range(3) if x!=c]
 n=value-1;m=small-1
 A=graph(caps[i],caps[j],m)
 orig=(D/f'three-color-ramsey-{source}-lower-{value}.txt.xz').read_bytes()
 check(hashlib.sha256(orig).hexdigest()==digest)
 seed=lzma.decompress(orig)
 check(len(seed)==n*(n-1)//2+1 and seed[-1:]==b'\n')
 path=D/f'three-color-ramsey-{key}-lower-{n+m+1}.txt.xz'
 if write:
  with lzma.open(path,'wb',preset=3) as f:
   off=0
   for r in range(n):
    nxt=off+n-1-r;f.write(seed[off:nxt]+bytes([48+c])*m);off=nxt
   f.write(bytes(48+(i if A[u]>>v&1 else j) for u,v in combinations(range(m),2))+b'\n')
 with lzma.open(path,'rb') as f:
  for r in range(n):
   row=f.read(n+m-1-r)
   k=r*(2*n-1-r)//2
   check(row[:-m]==seed[k:k+n-1-r] and row[-m:]==bytes([48+c])*m)
  for u,v in combinations(range(m),2):check(f.read(1)==bytes([48+(i if A[v]>>u&1 else j)]))
  check(f.read()==b'\n')
 print('PASS',key,n+m+1,'edges',(n+m)*(n+m-1)//2,'xz',hashlib.sha256(path.read_bytes()).hexdigest(),flush=True)
if __name__=='__main__':
 for key in [k for k in sys.argv[1:] if k!='--write'] or CASES:run(key,'--write' in sys.argv)
