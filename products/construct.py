"""Reproduce and certify the 29-layer construction, Python 3.10+, standard library only."""
from pathlib import Path
import lzma, hashlib, sys
from functools import lru_cache
from itertools import combinations

root = Path(__file__).resolve().parent
T = {1,4,5,6,7,9,13}
T |= {29-r for r in T}
ALL = (1<<29)-1
near = [sum(1<<((i+t)%29) for t in T) for i in range(29)]

def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit

def graph6(path):
    a = [x-63 for x in path.read_bytes().strip()]
    if a[0] < 63:
        n,off = a[0],1
    else:
        assert a[1]!=63
        n,off = (a[1]<<12) + (a[2]<<6) + a[3],4
    assert len(a) == off+(n*(n-1)//2+5)//6 and all(0<=v<64 for v in a)
    stream = (x>>j&1 for x in a[off:] for j in reversed(range(6)))
    adj = [0]*n
    for j in range(n):
        for i in range(j):
            if next(stream):
                adj[i] |= 1<<j
                adj[j] |= 1<<i
    return adj

def has_clique(adj, k):
    def visit(mask, k):
        if k == 1:
            return bool(mask)
        while mask.bit_count() >= k:
            b = mask & -mask
            mask ^= b
            if visit(mask & adj[b.bit_length()-1], k-1):
                return True
        return False
    return visit((1<<len(adj))-1, k)

def certify_seed(adj,t=7):
    assert all((a>>i&1)==0 for i,a in enumerate(adj))
    assert all((adj[i]>>j&1)==(adj[j]>>i&1) for i,j in combinations(range(len(adj)),2))
    complement = [((1<<len(adj))-1) ^ a ^ (1<<i) for i,a in enumerate(adj)]
    for name,graph,k in [('graph',adj,t),('complement',complement,7)]:
        assert not has_clique(graph,k)
        print('seed',len(adj),name,'has no K'+str(k),flush=True)

def possible(within, across, target, groups):
    # Each group is the set of Z29 coordinates in one fibre i of a monochromatic clique.
    # Inside a group require within. Across distinct groups require across.
    choices = []
    def extend(mask, subset, allowed):
        if subset:
            choices.append((subset.bit_count(), subset, allowed))
        while mask:
            b = mask & -mask
            mask ^= b
            j = b.bit_length()-1
            extend(mask & within[j], subset | b, allowed & across[j])
    extend(ALL,0,ALL)
    choices.sort(reverse=True)
    @lru_cache(None)
    def search(allowed, needed, left, cap):
        if needed<=0:
            return True
        if left<=0 or left*cap < needed or not allowed:
            return False
        for size, subset, allowed_by_group in choices:
            if size > cap:
                continue
            if left*size < needed:
                break
            if subset & ~allowed:
                continue
            if left == groups and not (subset & 1):
                continue  # translate a vertex of the largest group to 0
            if search(allowed & allowed_by_group, needed-size, left-1, size):
                return True
        return False
    found = search(ALL,target,groups,target)
    print('target',target,'groups <=',groups,'possible',found,'group choices',len(choices),
          'states',search.cache_info().currsize,flush=True)
    return found

def verify_pattern():
    # Zero: within a fibre coordinates differ and are not T-adjacent.
    # Between distinct fibres they must be T-adjacent.
    far = [ALL ^ a ^ (1<<i) for i,a in enumerate(near)]
    assert not possible(far,near,6,6)
    # One: a clique projects injectively to a clique in G, hence at most six.
    # Two: distinct fibres project to an independent set in G, hence at most six.
    # Equal Z29 coordinates in different fibres are allowed here.
    assert not possible(near,[ALL ^ a for a in near],10,6)

def color(adj,i,j,k,l):
    t = (j-l)%29 in T
    if i==k:
        assert j!=l
        return 2 if t else 0
    if t:
        return 0
    return 1 if adj[i]>>k&1 else 2

def verify_atlas():
    d = 'X'+(root/'seed202.txt').read_text().strip()
    assert len(d)==202 and d[1:]==d[:0:-1]
    adj = [sum(1<<j for j in range(202) if d[(j-i)%202]=='1') for i in range(202)]
    certify_seed(adj)
    row = (root/'row.txt').read_text().strip()
    assert len(row)==5857 and all(int(row[x-1])==color(adj,0,0,x%202,x%29) for x in range(1,5858))
    print('Atlas v26 (6,7,10;5858) matches at all 5857 distances',flush=True)

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Enable assertions')
    verify_pattern()
    verify_atlas()
