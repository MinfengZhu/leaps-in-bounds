"""Check the layer pattern, the seed and every expanded edge. Python 3.10+."""
from construct import graph6,has_clique,root,possible
import construct as lib
import hashlib,lzma,sys
CASES={
 '4-10-10':(7,1,4,10,9,10,580),
 '5-7-10':(18,13,5,7,7,10,204),
 '4-7-10':(39,18281,7,4,7,10,48),
 '7-7-10':(39,18281,7,7,7,10,204),
}
for a,n in [(4,48),(6,115),(7,204),(8,218)]:
 CASES['-'.join(map(str,sorted((6,a,10))))]=(29, sum(1<<(x-1) for x in (1,4,5,6,7,9,13)),6,a,7,10,n)
def check(key,write):
 p,mask,r,a,b,h,n=CASES[key]
 caps=[r,a,h]
 assert sorted(caps)==list(map(int,key.split('-')))
 order=sorted(range(3),key=caps.__getitem__)
 digits=[48+order.index(i) for i in range(3)]
 T={j for j in range(1,p) if mask>>(min(j,p-j)-1)&1}
 lib.ALL=full=(1<<p)-1
 near=[sum(1<<((i+t)%p) for t in T) for i in range(p)]
 far=[full^v^(1<<i) for i,v in enumerate(near)]
 assert not possible(far,near,r,r)
 assert not possible(near,[full^v for v in near],h,b-1)
 x,y=sorted((a,b))
 src=root/f'ramsey-{x}-{y}-lower-{n+1}.g6'
 G=graph6(src)
 assert len(G)==n
 H=[((1<<n)-1)^v^(1<<i) for i,v in enumerate(G)]
 if a>b:G,H=H,G
 if n==580:
  assert hashlib.sha256(src.read_bytes()).hexdigest()=='2ededc07835e8a260a30dce672e05a38e0fed81b539d185f4f06b4f8ec992f42'
  print('Seed pinned to repository-verified ramsey-9-10-lower-581')
 else:
  assert not has_clique(G,a) and not has_clique(H,b)
 print('seed',src.name,'OK',flush=True)
 path=root/f'three-color-ramsey-{key}-lower-{p*n+1}.txt.xz'
 if write:
  blocks=[[bytes(digits[0 if (j-l)%p in T else c] for l in range(p)) for c in (1,2)] for j in range(p)]
  with lzma.open(path,'wb',preset=4) as f:
   for i,row in enumerate(G):
    for j in range(p):
     f.write(bytes(digits[2 if (j-l)%p in T else 0] for l in range(j+1,p)))
     f.write(b''.join(blocks[j][0 if row>>k&1 else 1] for k in range(i+1,n)))
   f.write(b'\n')
 data=lzma.decompress(path.read_bytes())
 off=0
 for u in range(n*p):
  i,j=divmod(u,p)
  for v in range(u+1,n*p):
   k,l=divmod(v,p)
   edge=near[l]>>j&1
   col=(2 if edge else 0) if i==k else (0 if edge else (1 if G[k]>>i&1 else 2))
   assert data[off]==digits[col]
   off+=1
 assert data[off:]==b'\n'
 print('PASS',key,n*p+1,'edges',off,'xz',hashlib.sha256(path.read_bytes()).hexdigest(),flush=True)
if __name__=='__main__':
 if not __debug__:raise RuntimeError('Enable assertions')
 for key in [s for s in sys.argv[1:] if s!='--write'] or CASES:check(key,'--write' in sys.argv)
