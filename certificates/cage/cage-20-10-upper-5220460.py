"""Remove the full elliptic spread of H(q), then match each line's points.
The hexagon and sparse6 routines are adapted from calderaprime's
cage-18-11-upper-3016986.py. The matching is invariant under SL(2,q).
Each new edge replaces a two-step path. Since spread lines are opposite,
paths in the remaining incidence graph between distinct spread lines'
points have length at least four. Thus two new edges allow girth ten.
"""
import numpy as np
import sys
Q=P=19
DEG, LOW = 1, 0
def field():
    dig = [[(x // P**i) % P for i in range(DEG)] for x in range(Q)]
    enc = lambda cs: sum((c % P) * P**i for i, c in enumerate(cs))

    def mult(a, b):
        co = [0] * (2 * DEG - 1)
        for i, x in enumerate(dig[a]):
            for j, y in enumerate(dig[b]):
                co[i + j] += x * y
        for i in range(len(co) - 1, DEG - 1, -1):
            for j, c in enumerate(dig[LOW]):
                co[i - DEG + j] -= co[i] * c
        return enc(co[:DEG])

    add = np.array([[enc([u + v for u, v in zip(x, y)]) for y in dig] for x in dig], dtype=np.uint8)
    mul = np.array([[mult(x, y) for y in range(Q)] for x in range(Q)], dtype=np.uint8)
    neg = np.array([int(np.nonzero(add[x] == 0)[0][0]) for x in range(Q)], dtype=np.uint8)
    inv = np.array([0] + [int(np.nonzero(mul[x] == 1)[0][0]) for x in range(1, Q)], dtype=np.uint8)
    return add, mul, neg, inv


ADD, MUL, NEG, INV = field()


def normalize(V):
    lead = V[np.arange(len(V)), np.argmax(V != 0, axis=1)]
    return MUL[INV[lead][:, None], V]


def key(V):
    pv = np.argmax(V != 0, axis=1)
    k = np.zeros(len(V), dtype=np.int64)
    for i in range(1, 7):
        k = k * Q + np.where(i > pv, V[:, i], 0)
    return k + pv.astype(np.int64) * Q**6


def on_quadric(V):
    a, b, c, d, e, f, g = V.T
    return ADD[ADD[MUL[a, a], MUL[b, e]], ADD[MUL[c, f], MUL[d, g]]] == 0


def build_points():
    out = []
    for pv in range(7):
        free = 6 - pv
        head = min(2, free)
        rest = free - head
        tail = np.indices((Q,) * rest, dtype=np.uint8).reshape(rest, -1).T if rest else np.zeros((1, 0), np.uint8)
        for h in range(Q**head):
            block = np.zeros((len(tail), 7), dtype=np.uint8)
            block[:, pv] = 1
            x = h
            for i in range(head - 1, -1, -1):
                block[:, pv + 1 + i] = x % Q
                x //= Q
            if rest:
                block[:, pv + 1 + head:] = tail
            block = block[on_quadric(block)]
            if len(block):
                out.append(block)
    return np.concatenate(out)


def directions(points):
    """the Q+1 other-point directions of the lines on each of the given points"""
    n = len(points)
    a, b, c, d, e, f, g = points.T
    A, B, C, D, E, F, G = NEG[points].T
    z = np.zeros(n, dtype=np.uint8)
    unit = np.zeros((n, 7), dtype=np.uint8)
    unit[np.arange(n), np.argmax(points == 1, axis=1)] = 1
    rows = [[a, z, z, z, b, c, d], [B, a, z, z, z, g, F], [C, z, a, z, G, z, e], [D, z, z, a, f, E, z],
            [e, z, D, c, A, z, z], [f, d, z, B, z, A, z], [g, C, b, z, z, z, A], [a, e, f, g, z, z, z]]
    R = np.stack([np.stack(r, axis=1) for r in rows] + [unit], axis=1).copy()
    h = np.zeros(n, dtype=np.int64)
    pivot = np.full((n, 7), -1, dtype=np.int64)
    idx = np.arange(n)
    for j in range(7):
        cand = (R[:, :, j] != 0) & (np.arange(9)[None, :] >= h[:, None])
        w = idx[cand.any(axis=1)]
        if not len(w):
            continue
        src = np.argmax(cand[w], axis=1)
        hw = h[w]
        row = R[w, src].copy()
        R[w, src] = R[w, hw]
        row = MUL[INV[row[:, j]][:, None], row]
        R[w, hw] = row
        fac = NEG[R[w, :, j]]
        fac[np.arange(len(w)), hw] = 0
        R[w] = ADD[R[w], MUL[fac[:, :, None], row[:, None, :]]]
        pivot[w, j] = hw
        h[w] += 1
    assert np.all(h == 5)
    free = np.nonzero(pivot < 0)[1].reshape(n, 2)
    basis = []
    for s in range(2):
        fr = free[:, s]
        x = np.zeros((n, 7), dtype=np.uint8)
        x[idx, fr] = 1
        for j in range(7):
            w = idx[pivot[:, j] >= 0]
            x[w, j] = NEG[R[w, pivot[w, j], fr[w]]]
        basis.append(x)
    t = np.arange(Q, dtype=np.uint8)
    out = np.empty((n, Q + 1, 7), dtype=np.uint8)
    out[:, 0] = basis[1]
    out[:, 1:] = ADD[basis[0][:, None, :], MUL[t[None, :, None], basis[1][:, None, :]]]
    return out


class Hexagon:
    """points 0..m-1 (in lexicographic order by leading position), lines m..2m-1 (sorted by their points)"""

    def __init__(self):
        self.pts = build_points()
        m = self.m = len(self.pts)
        assert m == (Q**6 - 1) // (Q - 1)
        self.keys = key(self.pts)
        assert np.all(np.diff(self.keys) > 0)
        L = np.empty((m, Q + 1), dtype=np.int32)
        count = 0
        t = np.arange(Q, dtype=np.uint8)
        for lo in range(0, m, 20000):
            points = self.pts[lo:lo + 20000]
            d = directions(points)
            pv = np.argmax(points != 0, axis=1)
            pd = np.argmax(d != 0, axis=2)
            # record a line at its least point
            bi, di = np.nonzero((pd > pv[:, None]) & (np.take_along_axis(points, pd, axis=1) == 0))
            d = normalize(d[bi, di])
            p = points[bi]
            on = ADD[p[:, None, :], MUL[t[None, :, None], d[:, None, :]]]
            ids = np.empty((len(p), Q + 1), dtype=np.int32)
            ids[:, :Q] = self.index(on.reshape(-1, 7)).reshape(len(p), Q)
            ids[:, Q] = self.index(d)
            ids.sort(axis=1)
            assert np.all(ids[:, 0] == lo + bi)
            L[count:count + len(p)] = ids
            count += len(p)
        assert count == m
        lk = L[:, 0].astype(np.int64) * m + L[:, 1]
        order = np.argsort(lk)
        self.linekey = lk[order]
        assert np.all(np.diff(self.linekey) > 0)
        self.lines = L[order]
        del L, lk, order

    def neighbours(self):
        m = self.m
        N = np.empty((2 * m, Q + 1), dtype=np.int32)
        N[m:] = self.lines
        assert np.all(np.bincount(self.lines.ravel(), minlength=m) == Q + 1)
        filled = np.zeros(m, dtype=np.int64)
        for lo in range(0, m, 100000):                  # the lines on each point, in increasing order
            flat = self.lines[lo:lo + 100000].ravel()
            order = np.argsort(flat, kind="stable")
            p = flat[order]
            rank = np.arange(len(p)) - np.searchsorted(p, p, side="left")
            N[p, filled[p] + rank] = m + lo + order // (Q + 1)
            np.add.at(filled, p, 1)
        assert np.all(filled == Q + 1)
        return N

    def index(self, V):
        k = key(V)
        i = np.searchsorted(self.keys, k)
        assert np.all(self.keys[i] == k)
        return i.astype(np.int32)

    def permutation(self, matrix):
        """the collineation given by a 7x7 matrix, on points and lines"""
        m = self.m
        img = np.empty(m, dtype=np.int32)
        M = np.array(matrix, dtype=np.uint8).reshape(7, 7)
        for lo in range(0, m, 100000):
            points = self.pts[lo:lo + 100000]
            V = np.zeros_like(points)
            for i in range(7):
                for j in range(7):
                    if M[i, j]:
                        V[:, i] = ADD[V[:, i], MUL[M[i, j], points[:, j]]]
            assert np.all(on_quadric(V))
            img[lo:lo + 100000] = self.index(normalize(V))
        out = np.empty(2 * m, dtype=np.int32)
        out[:m] = img
        for lo in range(0, m, 100000):
            W = np.sort(img[self.lines[lo:lo + 100000]], axis=1)
            k = W[:, 0].astype(np.int64) * m + W[:, 1]
            i = np.searchsorted(self.linekey, k)
            assert np.all(self.linekey[i] == k) and np.array_equal(self.lines[i], W)
            out[m + lo:m + lo + 100000] = m + i
        return out


def encode_sparse6(out, n, M):
    """M: (n, k) neighbour array with sorted rows"""
    w = max(1, (n - 1).bit_length())
    head = bytearray(b":")
    if n < 258048:
        head.append(126)
        head.extend(63 + ((n >> s) & 63) for s in (12, 6, 0))
    else:
        head.extend((126, 126))
        head.extend(63 + ((n >> s) & 63) for s in (30, 24, 18, 12, 6, 0))
    out.write(bytes(head))
    carry = np.zeros(0, dtype=np.uint8)
    previous = 0
    powers = np.array([32, 16, 8, 4, 2, 1], dtype=np.uint8)
    for lo in range(0, n, 40000):
        rows = M[lo:lo + 40000]
        r, c = np.nonzero(rows < np.arange(lo, lo + len(rows))[:, None])
        if not len(r):
            continue
        v = r.astype(np.int64) + lo
        u = rows[r, c].astype(np.int64)
        before = np.concatenate([[previous], v[:-1]])
        previous = int(v[-1])
        jump = v - before
        size = 1 + (jump > 1)
        at = np.cumsum(size) - size
        items = np.zeros(int(size.sum()), dtype=np.int64)
        items[at + size - 1] = ((jump == 1).astype(np.int64) << w) | u
        far = jump > 1
        items[at[far]] = (1 << w) | v[far]
        bits = ((items[:, None] >> np.arange(w, -1, -1)) & 1).astype(np.uint8).ravel()
        bits = np.concatenate([carry, bits])
        whole = len(bits) // 6 * 6
        carry = bits[whole:].copy()
        out.write((bits[:whole].reshape(-1, 6) @ powers + 63).astype(np.uint8).tobytes())
    if len(carry):
        bits = np.concatenate([carry, np.ones(6 - len(carry), dtype=np.uint8)])
        out.write(bytes([int(bits @ powers) + 63]))
    out.write(b"\n")


def spread(H):
    """Use the lines contained in the elliptic section b = t e."""
    t = next(i for i in range(1, Q) if pow(-i, (Q - 1)//2, Q) == Q - 1)
    a,b,c,d,e,f,g = H.pts.T
    inside = b == MUL[t,e]
    idx = np.nonzero(inside[H.lines].all(axis=1))[0]
    assert len(idx) == Q**3 + 1
    L = H.lines[idx]
    assert len(np.unique(L)) == inside.sum() == L.size
    # No two selected lines are at distance four.
    assert (inside[H.lines].sum(axis=1) != 2).all()
    # On a generic line the ratio [a:e] distinguishes the Q+1 points.
    # Pair consecutive ratios, including infinity as Q.
    exceptional = ((a[L] == 0) & (e[L] == 0)).all(axis=1)
    regular = L[~exceptional]
    ratio = np.where(e[regular] == 0, Q, MUL[a[regular], INV[e[regular]]])
    order = np.argsort(ratio, axis=1)
    assert np.all(np.take_along_axis(ratio, order, axis=1) == np.arange(Q + 1))
    pairs = np.take_along_axis(regular, order, axis=1).reshape(-1, 2).tolist()
    # On the exceptional lines swap the two axes. Pair the others
    # by negating (c,d) and leaving (f,g) unchanged.
    assert exceptional.sum() == Q + 1
    for line in L[exceptional]:
        axes = line[((c[line] == 0) & (d[line] == 0)) | ((f[line] == 0) & (g[line] == 0))]
        assert len(axes) == 2
        pairs.append(axes.tolist())
        P = H.pts[line].copy()
        P[:,2:4] = NEG[P[:,2:4]]
        mates = H.index(normalize(P))
        assert np.array_equal(np.sort(mates),line)
        pairs.extend([int(x),int(y)] for x,y in zip(line,mates) if x < y)
    return idx + H.m, np.array(pairs, dtype=np.int32)


def generators():
    # Elementary matrices of SL(2,Q) on (c,d) and the contragredient on (f,g).
    for i,j in [(2,3),(3,2)]:
        M = np.eye(7, dtype=np.uint8)
        M[i,j] = 1
        M[j+3,i+3] = Q-1
        yield M


def main():
    H = Hexagon()
    m = H.m
    n = 2*m
    lines, ends = spread(H)
    N = H.neighbours()
    removed = np.zeros(n,dtype=bool)
    removed[lines] = True
    partner = np.full(n,-1,dtype=np.int32)
    partner[ends[:,0]] = ends[:,1]
    partner[ends[:,1]] = ends[:,0]
    assert np.array_equal(np.sort(ends.ravel()), np.sort(N[lines].ravel()))
    assert np.array_equal(np.sort(partner[N[lines]],axis=1),N[lines])
    keep = np.nonzero(~removed)[0]
    nn = len(keep)
    newid = np.full(n,-1,dtype=np.int32)
    newid[keep] = np.arange(nn)
    for lo in range(0,nn,100000):
        old = keep[lo:lo+100000]
        row = N[old]
        gone = removed[row]
        assert np.array_equal(gone.sum(axis=1), (partner[old] >= 0).astype(int))
        row[gone] = partner[old][gone.any(axis=1)]
        row = newid[row]
        assert row.min() >= 0
        row.sort(axis=1)
        assert np.all(np.diff(row,axis=1)>0)
        N[lo:lo+len(row)] = row
    out = sys.stdout.buffer
    encode_sparse6(out,nn,N[:nn])
    del N
    for M in generators():
        perm = H.permutation(M)
        p = ends[:,0]
        assert np.array_equal(partner[perm[p]],perm[partner[p]])
        perm = newid[perm[keep]]
        assert perm.min() >= 0
        for lo in range(0,nn,100000):
            out.write((b" " if lo else b"") + " ".join(map(str,perm[lo:lo+100000].tolist())).encode())
        out.write(b"\n")


if __name__ == "__main__":
    main()
