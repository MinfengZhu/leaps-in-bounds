from pathlib import Path
import numpy as np,lzma,sys,time
cases={'5-7-8':2857,'3-7-7':715,'3-9-9':1975,'5-7-7':1827,'5-9-9':5067}
def expand(triple,lb):
 a,b,c=map(int,triple.split('-'));n=lb-1
 seed=Path(f'witnesses/three-color-ramsey-{triple}-lower-{lb}.txt.xz')
 data=lzma.decompress(seed.read_bytes()).strip()
 A=np.zeros((n,n),dtype='u1')
 r,u=np.triu_indices(n,1);A[r,u]=np.frombuffer(data,dtype='u1')-48;A[u,r]=A[r,u]
 del r,u,data
 # Input color 2 increases by one. Input color 0 doubles its clique cap.
 target=[2*a-1,b,c+1]
 ix=sorted(range(3),key=target.__getitem__)
 out='-'.join(str(target[i]) for i in ix)
 colors=np.argsort(ix).astype('u1')+48
 table=colors[A];np.fill_diagonal(table,colors[0])
 opp=np.full((n,n),colors[0],dtype='u1');np.fill_diagonal(opp,colors[2])
 path=Path(f'witnesses/three-color-ramsey-{out}-lower-{4*n+1}.txt.xz')
 with lzma.open(path,'wb',preset=5) as f:
  for i in range(4):
   for v in range(n):
    row=table[v,v+1:].tobytes()
    for j in range(i+1,4):row+=(opp if j-i==2 else table)[v].tobytes()
    f.write(row)
  f.write(b'\n')
 print(path,path.stat().st_size,flush=True)
if __name__=='__main__':
 for s in sys.argv[1:]:expand(s,cases[s])
