"""Check XXER four-copy colorings against their independently verified seeds.

For the clique argument, see PROOF.md. Run with Python 3.10+ from the
directory containing this file. All checks are local.
"""
import sys, lzma
from pathlib import Path
from hashlib import sha256
import check_distance
import check_seed

CASES = {
    '7-9-9': ('5-7-8', 2857, 11425),
    '5-7-8': ('3-7-7', 715, 2857),
    '5-9-10': ('3-9-9', 1975, 7897),
    '7-8-9': ('5-7-7', 1827, 7305),
    '9-9-10': ('5-9-9', 5067, 20265),
}
def path(key,value):
    return Path(__file__).resolve().parent/'witnesses'/f'three-color-ramsey-{key}-lower-{value}.txt.xz'
def require(flag):
    if not flag:
        raise ValueError('Failed exact construction check')
def check(key):
    source,value,goal=CASES[key]
    p=path(source,value)
    if source in CASES:
        check(source)
        digits=lzma.decompress(p.read_bytes())[:-1]
    elif source.startswith('3-'):
        digits=check_seed.verify(p.read_bytes(),101 if value==715 else 281)
    else:
        label,_,h=check_distance.verify(p,source+'-'+str(value))
        digits=lzma.decompress(p.read_bytes())[:-1]
        require(label==source+'-'+str(value) and sha256(digits).hexdigest()==h)
    n=value-1
    c,b,a=map(int,source.split('-'))
    caps=(2*c-1,b,a+1)
    require(a>=4 and sorted(caps)==list(map(int,key.split('-'))) and goal==4*n+1)
    target=sorted(range(3),key=caps.__getitem__)
    translate=bytes(48+target.index(i) for i in range(3))
    blue,green,red=(bytes([x]) for x in translate)
    s=digits.translate(bytes.maketrans(b'012',translate))
    require(len(s)==n*(n-1)//2)
    offsets=[i*(2*n-i-1)//2 for i in range(n)]
    full=[]
    for i in range(n):
        left=bytes(s[offsets[j]+i-j-1] for j in range(i))
        right=s[offsets[i]:offsets[i]+n-1-i]
        full.append(left+blue+right)
    with lzma.open(path(key,goal),'rb') as f:
        for z in range(4*n):
            layer,i=divmod(z,n)
            expected=full[i][i+1:]
            for other in range(layer+1,4):
                if other==layer+2:
                    expected+=blue*i+red+blue*(n-i-1)
                else:
                    expected+=full[i]
            require(len(expected)==4*n-1-z and f.read(len(expected))==expected)
        require(f.read()==b'\n')
    print('PASS',key,goal,'edges',4*n*(4*n-1)//2,'xz',sha256(path(key,goal).read_bytes()).hexdigest(),flush=True)
if __name__=='__main__':
    for key in sys.argv[1:] or CASES:
        check(key)
