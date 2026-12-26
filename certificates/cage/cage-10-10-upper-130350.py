"""A 10-regular graph of girth 10 on 130350 vertices.
Start with calderaprime's cage-10-11-upper-132747 and excise 2397
further vertices. CUTS encodes each vertex and a matching of its
current neighbors in mixed radix, with bases 9, 7, ..., 1.
"""
import base64
import lzma
import struct
import sys
import numpy as np

Q = 9
# GF(Q) = GF(P)[t]/(reduction): t^DEG = the element LOW, elements are integers written in base P
P, DEG, LOW = (3, 2, 1)

# the deleted lines (vertex numbers) and the new edges (pairs of points)
REMOVED = [66489, 66519, 67265, 67285, 68096, 68136, 68863, 68893, 68943, 69694, 71297, 71367, 72925, 72941, 74392, 74425, 75123, 75131, 75135, 75167, 76588, 76606, 77336, 78057, 78063, 78069, 78094, 78753, 78760, 79506, 79526, 80271, 81014, 81019, 83185, 83198, 83895, 83908, 84652, 85340, 85397, 86803, 86825, 87524, 87563, 88259, 88980, 89026, 89039, 89729, 90447, 90457, 91936, 92622, 93387, 94863, 97046, 97073, 97768, 98495, 99197, 99239, 99981, 100704, 100714, 101393, 101451, 102862, 104327, 105784, 105833, 106503, 106563, 108020, 108745, 109414, 110191, 110199, 110216, 110886, 111636, 111656, 111667, 112352, 112358, 112371, 113799, 113807, 114526, 115277, 115298, 115310, 115321, 115985, 115998, 116014, 116718, 117502, 118971, 119663, 119695, 121097, 121116, 121154, 121865, 122556, 122626, 123357, 124051, 124077, 124777, 132760, 132810]
NEW = [(5, 46836), (8, 42995), (83, 23624), (85, 47571), (166, 42593), (170, 63138), (243, 8302), (246, 37921), (251, 41781), (326, 30024), (486, 41381), (493, 63466), (649, 18137), (651, 62973), (811, 65486), (815, 51298), (892, 23373), (893, 26954), (894, 60303), (897, 16113), (1055, 13929), (1057, 47809), (1138, 11622), (1218, 48867), (1219, 10244), (1220, 56973), (1223, 60955), (1296, 45104), (1297, 25001), (1379, 30106), (1382, 60381), (1463, 31083), (1546, 52182), (1547, 35895), (1787, 21997), (1789, 60548), (1866, 48054), (1868, 14417), (1950, 38649), (2027, 49347), (2033, 42103), (2188, 23944), (2191, 64351), (2268, 14734), (2273, 7330), (2350, 31809), (2430, 60468), (2435, 32052), (2437, 33227), (2513, 49841), (2593, 52269), (2594, 61521), (2759, 38083), (2835, 22813), (2919, 25890), (3083, 51621), (3325, 33146), (3328, 49107), (3406, 53573), (3486, 61766), (3564, 56492), (3569, 40976), (3650, 52840), (3731, 57786), (3732, 38245), (3807, 43966), (3814, 19354), (3971, 55270), (4133, 39221), (4295, 38814), (4301, 27762), (4374, 22647), (4381, 62731), (4543, 51779), (4623, 37681), (4698, 55757), (4784, 49672), (4785, 17811), (4787, 21678), (4861, 54947), (4944, 18304), (4947, 43723), (4948, 24917), (5024, 8950), (5025, 17248), (5026, 43807), (5184, 8138), (5185, 16274), (5265, 6762), (5348, 25969), (5350, 12194), (5352, 56322), (5353, 27598), (5427, 7655), (5428, 64760), (5430, 52344), (5508, 36139), (5595, 54385), (5758, 23783), (5834, 60787), (5838, 20133), (5994, 30839), (5996, 35980), (6000, 50239), (6079, 40484), (6156, 44131), (6164, 37595), (6245, 27273), (6322, 42912), (6325, 8627), (6403, 62171), (6599, 21599), (6678, 16442), (6679, 54466), (6763, 40891), (6843, 14653), (6846, 30757), (6926, 25892), (6927, 36627), (7006, 24595), (7084, 58272), (7165, 14167), (7166, 45182), (7171, 57861), (7253, 60794), (7488, 13442), (7491, 34442), (7493, 28731), (7570, 62004), (7574, 19515), (7652, 55352), (7732, 24025), (7735, 40080), (7812, 45508), (7817, 33793), (8055, 49516), (8059, 22484), (8061, 13761), (8143, 55761), (8144, 16029), (8222, 35730), (8299, 42264), (8384, 46275), (8387, 64272), (8460, 22893), (8546, 55113), (8626, 28404), (8630, 52345), (8707, 65408), (8786, 47491), (8788, 62813), (8953, 31483), (9029, 19595), (9035, 53245), (9110, 37601), (9192, 29139), (9193, 38813), (9197, 46520), (9353, 63546), (9436, 62732), (9520, 29464), (9598, 38976), (9676, 31246), (9679, 48379), (9840, 62165), (9841, 52026), (10003, 59091), (10007, 50889), (10080, 65244), (10083, 29951), (10164, 18707), (10243, 26302), (10245, 13607), (10412, 22973), (10485, 61764), (10487, 45749), (10489, 16361), (10572, 54789), (10573, 61116), (10653, 58757), (10654, 50813), (10655, 23381), (10890, 22807), (10897, 52927), (10976, 50650), (10979, 13523), (11055, 43811), (11139, 34356), (11221, 27030), (11377, 57051), (11378, 32378), (11457, 17003), (11464, 52266), (11543, 15786), (11544, 65084), (11623, 54222), (11783, 40242), (11786, 29786), (11787, 55431), (11864, 13930), (11865, 47569), (12024, 17974), (12109, 62249), (12267, 39922), (12268, 33625), (12350, 64999), (12351, 23138), (12353, 35575), (12514, 26706), (12593, 39680), (12754, 64681), (12921, 47082), (13194, 56248), (13197, 28001), (13360, 62980), (13362, 55600), (13440, 31730), (13518, 34191), (13519, 42831), (13602, 64112), (13682, 33549), (13688, 29538), (13765, 57462), (13768, 51703), (13844, 34596), (13925, 38651), (14007, 51619), (14012, 40158), (14092, 61440), (14172, 57218), (14174, 24350), (14253, 60221), (14330, 61033), (14332, 53005), (14413, 55838), (14415, 65241), (14498, 36704), (14579, 39132), (14658, 26379), (14737, 50481), (14817, 39434), (15061, 23458), (15139, 27274), (15307, 26708), (15463, 19815), (15549, 39592), (15625, 42670), (15712, 47004), (15872, 56647), (15873, 44781), (15874, 38247), (16114, 27680), (16195, 28896), (16196, 47411), (16198, 36061), (16272, 38567), (16279, 21758), (16280, 53576), (16360, 57055), (16436, 64519), (16441, 24434), (16522, 60140), (16678, 29219), (16680, 62411), (16762, 44377), (16765, 37917), (16922, 29705), (16924, 40403), (16928, 61518), (17007, 22079), (17009, 50165), (17167, 28971), (17170, 55028), (17244, 24833), (17332, 39998), (17573, 35492), (17574, 40085), (17576, 26463), (17649, 53249), (17654, 59413), (17731, 57378), (17735, 34037), (17813, 28573), (17817, 22328), (17979, 63548), (18219, 53975), (18297, 24999), (18303, 52028), (18945, 25400), (18949, 28243), (18951, 46924), (19113, 29782), (19191, 64192), (19275, 49678), (19352, 46188), (19512, 33463), (19598, 30915), (19973, 57783), (19976, 44053), (20141, 36622), (20222, 63541), (20383, 47813), (20459, 41133), (20461, 57383), (20621, 38816), (20623, 51053), (20945, 42027), (20947, 36222), (20950, 27108), (21025, 59331), (21110, 42107), (21275, 32375), (21592, 47087), (21597, 52601), (21679, 61520), (21837, 43325), (21840, 30435), (22000, 32458), (22004, 56488), (22078, 49833), (22083, 37836), (22241, 31808), (22326, 26784), (22487, 51777), (22570, 55755), (22808, 62653), (22968, 47406), (23135, 44617), (23217, 51459), (23218, 35570), (23300, 50806), (23374, 55115), (23380, 61357), (23454, 42589), (23461, 54544), (23538, 28809), (23540, 41462), (23617, 40648), (23780, 55598), (23859, 64921), (23860, 45586), (24023, 50327), (24102, 60384), (24349, 37277), (24427, 38490), (24428, 43562), (24433, 31162), (24514, 26628), (24589, 65484), (24671, 52683), (24677, 50081), (24757, 40969), (24914, 34597), (24996, 53980), (25159, 53732), (25163, 36057), (25239, 36386), (25317, 50406), (25323, 61683), (25325, 57214), (25398, 42754), (25399, 46272), (25483, 56646), (25566, 54791), (25568, 38168), (25645, 34843), (25647, 26387), (25803, 57540), (25810, 42675), (25887, 35082), (25972, 41863), (26049, 46514), (26053, 57457), (26130, 43157), (26133, 61596), (26298, 39058), (26304, 41136), (26462, 63143), (26623, 47733), (26625, 35494), (26785, 37593), (26951, 43803), (27028, 54543), (27114, 46270), (27278, 43162), (27352, 61195), (27355, 52024), (27600, 62895), (27602, 44618), (28005, 57864), (28081, 36786), (28162, 65083), (28163, 52679), (28648, 58024), (28652, 62656), (28729, 44134), (28894, 45263), (29052, 65323), (29060, 36462), (29295, 34439), (29303, 50405), (29544, 58190), (29703, 52765), (29869, 41859), (29950, 54136), (30109, 35327), (30113, 55998), (30271, 63621), (30275, 57133), (30430, 50569), (30437, 36710), (30513, 59735), (30514, 40892), (30595, 41049), (30755, 43563), (30999, 44374), (31003, 56081), (31077, 59417), (31084, 42023), (31164, 54378), (31166, 60219), (31241, 58428), (31323, 64357), (31325, 35164), (31326, 46033), (31488, 56330), (31727, 58755), (31807, 51618), (31812, 34117), (31814, 54708), (31889, 63378), (32213, 50319), (32216, 60952), (32292, 41542), (32297, 49027), (32298, 53164), (32379, 49835), (32821, 41786), (32822, 47326), (32976, 48704), (33143, 51862), (33219, 64271), (33225, 50645), (33544, 39837), (33710, 53812), (33713, 62654), (33787, 52022), (33792, 45185), (34031, 44452), (34114, 57379), (34115, 43884), (34274, 55595), (34435, 62170), (34761, 51622), (34846, 43319), (34920, 52189), (35009, 56732), (35086, 46599), (35328, 61196), (35491, 50400), (35653, 52102), (35655, 61279), (35732, 51131), (35812, 50320), (35813, 42513), (35818, 56974), (35897, 40077), (35977, 46843), (35979, 57625), (36059, 53649), (36135, 43406), (36707, 42184), (36791, 63627), (36869, 55030), (37115, 57458), (37275, 39436), (37434, 50967), (37594, 43240), (37675, 48785), (37758, 57704), (37759, 65079), (37839, 59251), (38086, 39758), (38160, 43967), (38161, 60462), (38327, 40651), (38487, 42266), (38732, 48296), (38734, 61925), (39433, 55921), (39834, 51292), (39918, 54951), (40082, 64436), (40244, 60874), (40806, 65491), (40893, 51055), (41050, 57058), (41054, 47003), (41219, 55599), (41861, 61354), (41866, 55677), (42348, 48539), (42514, 51137), (42672, 47893), (42677, 63542), (42757, 49354), (42919, 52105), (43158, 53329), (43163, 59490), (43890, 48295), (44049, 54872), (44370, 65086), (44372, 49109), (44533, 59902), (44858, 57706), (44860, 61194), (44942, 47407), (45105, 50078), (45585, 49760), (45589, 56486), (45828, 55760), (45832, 61600), (45946, 58753), (46028, 62244), (46273, 54784), (46676, 63462), (46922, 53899), (46925, 59333), (47001, 53655), (47085, 55518), (47327, 61841), (47488, 61037), (49108, 62892), (49112, 58186), (49676, 61926), (49756, 57787), (50244, 63786), (50401, 59901), (50486, 59415), (51210, 55756), (51457, 53819), (51864, 55351), (52597, 62412), (52763, 60624), (52924, 64274), (53006, 63706), (53736, 61840), (53893, 64758), (54220, 63467), (54710, 64839), (55029, 62246), (56005, 59085), (56243, 64675), (56491, 61118), (56808, 64513), (65529, 65534), (65530, 65537), (65531, 66429), (65532, 65536), (65533, 65535), (65934, 66428), (65935, 65936), (65937, 65940), (65938, 65942), (65939, 65941)]
# generators of a group of automorphisms: 7x7 matrices acting on the coordinates (may be empty)
AUTOMORPHISMS = []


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
        flat = self.lines.ravel()
        assert np.all(np.bincount(flat, minlength=m) == Q + 1)
        order = np.argsort(flat, kind="stable")
        order //= Q + 1
        N[:m] = order.reshape(m, Q + 1)
        N[:m] += m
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


CUTS = (
    "{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;7aEqZ(RU<82lPwa0YE-;HBgcJ*S;P2~RRzln^T5+E-tQ04BR)J6a>$>X&J&e-@2HPlCDlGRA<K_BY_8"
    "Siw<>zP)xdzH`mX6&Lvz-)A`cyL~S+u3~~WEqBip^X0E>o5&=SjL|bC3+nSSz-YH-p9Dd*dY+M%y~o@8`3f-FwaBpW23wk+Q4n%(^%^KC2M3{{"
    "e2fjPRFR2e+sYU%%93&Uv3+A#=zU9`-Ft+g!=lTCsX71P<Gwde;v8S8p<#W&7abd;>d@3(T=r~Effv7)&SNZ_wd;_KHKD(4X0=os(<WC_zAR+_"
    "3JX(0rClazfWI&>g*3igOpC%Ux<6^T<~v+-U+~#Dh19Ms$fdXFLS;2-%+t~Ec1~<P(i;L!BXS^0RN9r8Z&Znd=33Dy{vQk>fvQhytIWHB@9ek7"
    "jKwWaJFEC__+mEPO)CK1bKwyBqHI2|NWj)d-of;SPge;l*^wAFma9^O#;icW*|j$z-kVRZk3b?6`88YL$D-0GfSp2Vp4Ig$1opc@<$m}*3zg^;"
    "<BlK6XTM~sYkVj%1NhJoVsuGVoz|(t_!L;%W?T1~v3K!$fK4L&;(jioGNuw{hBf_rEF^Vz#_i9Ttm{zSx2P>ac&96QHgp!t_~|Il#UzqUwD>=o"
    "thDCEMaY3LvJOUV>%Stc2w7T~a{j77E#i`pfuM8!={wj$*BE(MDWCpc!t_iS&-h0m;T&nI>?y1afF+<JO0qZ?YXXO!V#VPu@}q7`cG774AU}(l"
    "z~!85Yv$2T(#;g@M|?{lETaK=UZH@!oRx$l?-Y5u4q;|nCCVj?9ZO{D=uwH{5OteCGn50kp7Nr1bUAK7IHkEhIZNup*-cnqhHR6TI8l(hQMTg%"
    "_7J76kgSG0R)!Tv9~`=larU-w;#V(n)8pvu#v*jspUTqB;WzRY?s>^z*cg9H0Z|B9#Q#d+^)#&!BaY3cmhKwyKLw+W2pa8@rpVXMhTY=S8f3-p"
    "_ppEawr5kYsU05=_p;GYv&KJ#%3=xWMHb7qS8{tGabA2ulDS=;g@;W@PhIuG?iKXlXS~6LAvOx9v+x*_^L5&y-}|7{^Sl3Z_3$XdA5;H&7K*60"
    "WFQ$z@RKwv+&@W49Wpj>(NHGO+tKMw3m!_bWrjD5_o+Wet<x!RooB7u>FG5xNw5`>Z7>Ze)6{LmGkYG3T?H+-0Z`4dscG9^jNa7DZtOdrjUe#~"
    "w42{aLT_j}z}3bfLemXH-smf_dlu&UoIhIqP=gYx?qL4_;c6to_@yhiVNU594A+p>G<%m5*m~)fW^vqi-`e!p5rv=@gBmF!(K2@F(t2i>_E0Wx"
    "WP_DPsPc{G{z8XrV9MYiY>&NBGvr4VPn2Q8G*bNQos0T<JZN<BskL;j#5<cU?O}wS49+#6=6}C>iHP+MV`rwPC)O?43Q~>W5N!hE$t#NBUag3_"
    "bSm_7q-ys#^Vyy)FXcF?8Tge?!c`-NzS4Y{8iQFF*q;LB-VK16mt4>yQ^c`NIskp-_#5oQ$@nbm+}^1-v!UAIjjCgfhDVqH$wC<yN=R{bnhF+S"
    "J;CKiV4|IC>J=I2S=W9!o6~Y!Vn?J}@rFJ^&UQD;Da5xmq*9%~H6;b5<_19&FZW+cU^h@S9VsMoKZJ3O0ag$IXjzxIsm$nQra!jlg=r*H{a6qX"
    "|9KRqU2ZkW4dnQ<e*3lcNw75TrNS%~$uXw#h<G<w>n8ua8iVrYtg#`nSFFHQz}KH{TUqivX;d+*^fbZR`LlmU^6yapdNT)3m)a>HU)~dG6oYds"
    "Az&TV%Rkt_$}?|LAgOY!9szbUTse?--5pk%&|gaOx4yzO#56mPxg2?(y1rvjVo5nDADzan-BA>dneiU~BKux&lPYN&rhE-#6wg1Feyt%%m&g~w"
    "95dapZo6tv55dj2+oG!;lq1*%VH_ZOIjf)hpc+W1Ek;R(We1mWu0$5ebl(&3kszaBRnx=cM0+sW;ZowP{zzjn4c_xw625k7lrHjGF2*ygl2-DD"
    "cyg0mhEY$5EVEFp+-%|qG!K&+9=uTI-yR$Mkn9iQU%~+|A_1e><H?35*Ed9~Og$gXM<*+c?fNbgl*6B7byAZt`+%213i!Bn5`I<Pa<%}?Awdh$"
    "Q}b5v-*f3_5#kTf_#1mE2r8TYjxO_Gtte6RVSgg3xF=}E0pN`&J9L(=__jfvidj?dXf(l(@qMVBJ$R2^@`0hpb;t_{zrpp74%6=U2uwrAeEuf9"
    "F2@XmXx<GMCEb9B!Yh{)I5j-kAy*#Z9L+brXM+K+nI+7c=AAp*>M{?(;RuVRTqF^=m?#klMquYT+ER^n$G!kUr{(0`k-yi`AFyh4IBN~>QEuFJ"
    "K)}Sy5^8K57Bx3>%gv6m4h?|QHMzPF?F(x1omPI_SG|o3u%<*Z3N}4RwY30Q_MM(<t%^|kqGJzwaaByUMxEly3tLuqY`T29S2snJP@!wPt}|Gg"
    "q5gE;hJ4-NfsjfGaw88;#UlSDKS(oqvHAgCigwgYTJPN}Yt)<vr`<}TnrKu#BwoAoYE69LDeHv2n%Qui5|y)knP#lc+r-ubU;%01rgr)Jr%3JM"
    "3ybNQj&bpUb-kT5gD$k+jZWf_<ur8k;b%alM48@=Mt`qIHy$1xgI~msS>f0*`dzL~S?=VbIIPk2)~0c-<MTysLeQ7#bvrzhr4rdn5oC%(iq%GC"
    "vGW-NZ&jRqrWI<^>6`TYuwwO|ju8od2b8W{aTD)2bZ25*9jM%?UcU(s2u4RriaDR0`*Hs;0%DMYg{^ymhF2o&QMt2x)2WXiHVsjMV2|a90-(N+"
    "&W$HLrND4_>>2i$WE39ky2dBKU{h#l_%OMC7F#J~bpP{H$zXr<CJ&y)U!wFHN$=Y-1T-zDH4*IhT;y81z-#02KNRFl=&<|Wi{_b#868S?y&u+g"
    "WWxzem!I&Jz+4yx^;1@UV`?yKFG?b>Ro+P~vmsH^j;ptEl$Kh1SSzP58;w6uQpRuYWN|$Z;k)t6nLA4FR(2p@@WA<R<nTRs3H`WKtvL}fvGcpP"
    "@r`HzV$zSd{N_L;wCULVM2)%BkD170rTh|ywL8!%hQ&rpXe^qO#0~m~&EsCw%P}Di2gR{hYTU&bX4_+PF6xs`i)|UY>OUBRetTzos?W__ey7jV"
    "T?x$6fBdS-nl-1^`sM6;2t;M_7R0{3u$|Gu^ZBQdu_|CTI|t%n)>nkX%Z!{kP;fcp_{bn3t*omGVrb`|v}e+EG`XrH-W`hT?!MMD?9TT-smAMq"
    "4jLp5J2Dfzi6&+~$AVNE!TKN%0R6U9GepIY25Xpl1T9j<3T>W2=NNyin6rJywk+iLd38jDW7Rqeu)fYIrb)_@_0KBlbdWQBP9^5aSj2(~v)+m|"
    "r}3q(e10%#W;-Z#TKUig%yRU!(c>A3N>E*#s=6QK3pgtCJ3Y_K?OD9vjdd`qB$M2@2PM(-NNn^HmvvR$bh5muWsD${Rg}KOE@dqlZfMnkig&l-"
    "V@~mYK3o}synEm3hVDS_01>6jl5={hWVleTqcXuONKHrQb1xf=ApX_n6#x9WkqqQh=VH4J8lEc)LslN2oWj`r;!St0@RdIBL*Omgg<c0hP=7Ft"
    "_<m*`L+KQOh-w{E6xJ{omfM?9YWnCo+4?kio<J3o&V`^*d%<d@68{9f3`;gDc9^%HNJ6r@tmPG+go)Hu9iQoG2agn>N47=p8<x#dXnCaTi9H!*"
    "o@?2a09Q})TYEGLCE26)@bs8hxEc)wJKQIO^<pNPKTW`aXHCC03)`R@COc|Eb;g2$#@iJOD7$a83UMtuVm`~Myx@Hcb9rlpI-8Pj8g+aO+CZX+"
    "30cq7VbtzzJecKbboN`_DH4^F0hiVFLZuz*4F0gLLws6W-0%&aDS8MS{oH4Wbf_VzN6~)ur?j~~Q_kD$T$;9FfDBwH|2~IIv?vtQLI#SewN(&-"
    "xiWra&ZwUjzQXEB(QXg^{dmfW6W{9{zmYRkc~M)=6=(6XqKvM?+Vp$7bvj4H>XQmNc&n>q6h&7Q@I>&+eA!DMnG(8V&+;saQG|tP5PWz@Cw$$0"
    "Sj&Bo^&9A=iY8Di{!z#Dlpi6g)^WLc-iK#_C+*~Cg)J-b!%|?GwzSNuGHTQ#v0n1$>}OAB99%x@)^bbJV*(i4!3vzSP-QC`!tQB3OpC9xSbXaF"
    "e}ithi1fRcCL7j=lUGv1e*Ofil7o_PEO$xmAfHDF^!#!EVA$9q;2C{=oZGYX+yoPJ`5oWU{V^S^Dmk=y05F~lp2o%BBv#&l!(Hy>Mw^oJzsUlT"
    "t3y(FYc32~?<YINX8`lE=CoWyMLs4Ni}-B*rYmnivmhJ^sJ2oBr;Y4#u=?uP$CC_{KFPgW>qJ3AYx%gL`v-1^gq6;aXiDlA5f?c!|H^XU1KguQ"
    "?vb{Jb=6$;ZB!2HF}&|BJ^e+S;$bSpgQ=w96M5=T9m~O1%CD}ov$EHuv`sq$gK5OO8U;3XB*C@y8dueCra!7hYU5M>9r({;2QEQb(cMM0RVnKm"
    "Gy(#%(CIyU#JBx9zuq|J+lu+sZSZ1ys;r(r*(;thlmlY0v8UiLWj}h>!-Q8{;k?LyEjx>VM%EWS`9rqPetGSaeqhdWVb`*vSnECodg=GhgZX0%"
    "+HIF6qWdyi_E*(ObLdG<ZN)G)DGu+{08Z&mOG6JBt0W=T+Vg-&P3&`bF=d;SPO{IK8H)|t64T~S<xyDvYCqGvka1F?G=*VD7sV9E#BQwMSiVeB"
    "BrBCGEYR+2Yc`5pVe~}}(*RE)Bqo2NcQR)SB_q4KP}M*4`;rzZ!Se_SLbT3|t-)f|@kb!yo24QgB`BElaOE%SCPCY@{trw}8S~lnPVatT`tAhc"
    "Xy9B8+hK=Yg>Oj*XVPXneMb-NlNTwG%^KkZrU9K*6kP4X3wk-5foj=HP@m<C*!2(*#SZsb$Bxb5RHkQ-wM=T8IzVDeebF{cRjf96JoUFaHZ(7R"
    "J-OPV`8J^NsGz?m#JeC@>~O9j4>MBcNn7&eYP2ulT=C+1)$sx(H|vIHkI9T4?U&q$KUX`rmOV-dcF?d+9P`}K|FNzjmQ^mW8XuLvbMxer?a`FH"
    "7<USrA-X07$eHWs(R<^kYcgLFWfRv&?|z#d&0W%6z0v&R-@ITFyzwp~|8T)h&y_~9C_637LLjhKKX@Z`UvOTpj4bbIJ-7wYkvr#REN}RpK6c-G"
    "-~f{E1mAZU-7}cwwq!p83Qi-eGzCx(BJ<*EcQ~@tg4201%ia81gulfkx<WafWy+nB&|YB(A>UiBy_asW%RLUh(myifCvA~WE4v-Pqy8Vu{S-?8"
    "OnWIWc>D6vDah1=8%ILBkaOsjIB_1#Nc0tu7Ej>AK0J6`n-j(8U3C4^H_sE2cNIbaGjB&3{)+#qE@3T9AvZiwAfr)@F7Tr(1LxWof7JRb{{vV4"
    "@dRn8w}t%m;KMST_t{c1<sxGxFe)!v-jS;!!yP4vMGZ#bK2+KXvYZoBnYJv8H=%y!&$qvf9I3>6gON#SwlY{I7st?|6aJv7KhuA+S^t7|N*5JG"
    "^%`iR`W{IKn_ERuS3+l#Po~oWU}KrS9WDi^^oR*Gm9Q$CpTr6bvpF6B<=AyuyTG9NR+tta27!icvYMz**^$uVn};bCUJc@}L58&V^0sT^wZ=?%"
    "SL^jncU+1(m_=b*+^KON>`i`E+H13i0b*7ipt{)}9Jm_H%4{T+=&sTgs-QCXYZToVL-1Pd`24Qge*Ahw6bgqlbJe-aZn8lz^D>uuMne1F*h0&Q"
    "_l(4ZPyC(Nk;^o`dH9Hkq8^&^X(YR{0&j=^-xc|eo!P-oQ*TU)vY78@co?MR-e~15`k0C;llND}{WLkZLWfnkTo<z<JHu}s426NF&H6xNyATar"
    "ajSV=s2Xzc89$+vYbA7k&kT5wGy23nIl2fIfIQzq9!0B=wrU+~-P21%IQ9kzEh#FuaGd834{K?yD2}hT+e5+?N-lu37T&=ESAWrOTfq_)*g}iu"
    "@ENS_9i|%T$I*GeIh-XCvl*DM1wyvXyR(ctH?G3>btn(bd40eXFk95IVQHp5YB1a?IBlDq+mjOkbrfK2ch7-{0Y~}ESJM|VNqB9B_Nr2z%GZBh"
    ">7~TQ`Q(fm%Tx=L+4^;EZp_!ZC<WNDjhW{MNO8hdrsJB8N#`11v5||%<!;?LnobaMEkB{Vv(gdVe9_pO(YivF`&6-vzkQtiH#(cqHj6VSnx97M"
    "Fj(9$J~y<5PR3=)NEGm66c<0qKT9fd8$U~BLg8$Vef`G~_znFMY?Vo+4ioMJ)2+ahL=dwT=|6OIG8I1rSHsGC56SbFYEg#`M;v+QH2&o;2*U^;"
    "MAA7z?pclY#(v35{TXjmoz({^e}|H`87vx4GbW+=>ihX~lJx0tLJl6RJe?4sxbaLiN3%KEurfCd`C{*ti*3-D^Q^$(w23F~<jn<3AP{$OXq0l-"
    "`<85KTz7<jzcWhQSI?*S754kO-j^Pics%vl>X2=M=j9LB&MuS)y3VMio_mLFT*n&Q{rC10tsLo(7E>o%i@}Dk!W>+dvE0J%90;GzyKw6&Jw@EH"
    "NtrR7STmfk?DYr1nv<Zm;LtUpX+g^Qfr(9rOSsEmgC;3{)ru)v*d3oXWlb?#xR|j;>QtDI*%MF+-W2>zlStwxCNw7}NdjpUJ_eM3<l`d&ryt9J"
    "MOj|&k=ZxE=1-Ac5!(T~pWXJ_L_n~A9tE5r$GqOlh<q8DB(uSL!Ph#z<TyL8;P$;FR!dg$+vw(GA5#vvA3iwkk{Uh!NnZ&^``c(v>w$6j)$^M1"
    "udg-D<ma814zOwOSDzG=B=zN{<AY@e=S6zI``j*_%~#RqP>L@m5d5H;ppH&=))enITD!`FjH7D)KI39aY)u}ixYS`ajfhxSa<fUpGta;`M-E~*"
    "bOr+c?BG(5`gD}!2L_)Qk##*lfdw}5_LHJYIrySe{7~cq>=^G~P72Sd?al@8m@r`2Cb*jxmsWH-ssO}%mc)q4O{rU4Vmx|~T}hn(I>C;~;7Jm^"
    "4jrbFo;kc)ST`Wqja`4a8L*)`G@MVwM;nuW6ouv8Y`Y*UkId?+&%3bVSm4k!$CEc+^|;DdZ$7>}Qt5TWoJW{FKXdXO`a4E-Q+^cRl?`;Ak~pdp"
    "H~|inCHMz~&P?hg=~^<u$4Uaqf8}l3i+putxWBgyNoEE$@yFTVveqwgI7=T=ul8r&X@Nf;KQU$NGvmup`qTDBTYr5)yfFkz+%qN2j7SEKT8^+W"
    "DmwV~@|Li%JridIm46Q@;x^N&w)h*96J*%;+I~Wa9fLr0B3*h|cj<5?NZaxkkR9VB(tqjX5ym4XEJ-cVS(_nQVOB>B>h01%(i`qy!~Nw1r%$As"
    "921o+OpqVhvlf;+%$%>xx_wK(|1beOofndS@t-m&4!Ki>+InUgxb({%P4xnXS|@V?#W`uu13=$(Mwas$Y?IrU#;MWRMxX-mwkHUY2pOf1m|nM0"
    "#tTSQC-Uu+#!r-~EWkXHodbP{eBfi5fzq-OSeGU~sOm9oRXyR;F(4)YOti4gY5H|88?0zCZuV=c3Jb3M{j~ef)*}@aL=Z;1?wp*8!^xz35Rc2#"
    "O6hd~<?Akik!O$03i68^_8;<=jTY}|yf6I2(8+~#xSDobGSEMRbPU01)&CKQ7G3gdStlmh{aZ&``&qTFdauT0d8^mh_OiKlaKO*(o*~Sx)F)m2"
    "fTOI&VP`k<l69s<TIGT&pBo}8%br+n3}bHNVy_xEx-eQzq6|QydhCib?XK!J4e`V~nk`zu%+Q@gE6#MKJ3%jK9!8LhI+bG2O~Z2%xG#yVvH`ua"
    "T69}--@Ku!cPLGh72zl0^};xl?1eY5<g%YpC!rE4L?F-(Py;By6CFvu>P@<A7zheH&0MfoPxj@K#7FR$;X!L5eRvn3oxdzD*Zp<m0cGMeY|2z5"
    "sA8=#khU2!@IxEdux15O>wpwvqNHh}5Qp^zYzg}A!HNEvgoh=T!A(8b^98Y`rGf&(qz00NupH+?kl-DwAJlRe;)bktW8??98I|0l8@)0Z1y~(6"
    "i2u(~JebR&&@yv5yh#7ZXu;7u?gnFD%j?>Nk2YBD;p)(+xz*Y<{I^=@d5Hyqn^Mi70PKg#KJ-pwr*rTdS7gG1H1Ug+(&rkY;_gCscfAfrqDQqJ"
    "O0x9eUt)Skc2&3`Z}z=Ay`mMwU|0w6;S>-TGM`kGl^xc^ZZ0|nTxh_Hy&AvDZKpSulYZVu*lsO~$jgFR2E(sYIw7W+aHJvC>t$tL=pfGmJ>iSG"
    ")bmi|@gGK|T&RQ=*skG&bllb%o$VwE3GNxZi}r}HxPwecJ6$&eG$ktLmcG7%WkV`ihLH8<WMBlSSNEp-XERq_nQ+ygN)D#+Z&_M-h6^xONIy)_"
    "Q_?j+l-;#R^p0gl)iNfkbg4(4IcnWimr`pZ1g*&!2_`g;<sd{%m4+@~DlQd*IKkS#c-G(UE0h!Hi09g)4-Nm`Vi1zY8w35xNhGL9Iua^gzW#pd"
    "CY*x^$m_fi<ZI5^b^nzfrC8-48IlzT12?bvkHb~N0>lofM%A)%EzvSz@v>V}Fv*@p1-Lg`P9eb9QD6Fz21`j@y=L3}A&Yv?x`ptF-XgDZGi&t_"
    "ozzpLBzON+;wmy|-(Np5uf{1x3GK%gR4@}RtgQoy&Pq%Kki&q0R1p(8P@-p^J0!++vbDztF1)$}(A**=mA*oB!6J+&nx{f1K~jRl#Wn?SVY=&B"
    "!^JMmAg`2N<(Fu<=1Ax=Te{%aDJrNL$giMqmOe^C3gE#}oPFopqq*($bC1SYZ0kfn6H*6Q-h*dT9H+#r3u`P>E1eyrIaUI7Ep7JPRpu^$Gzo2Z"
    "L|(S!%ICeWZ4tJqS7zvj3eh^DJR?5wlr8T-A7G~hWZm=uuY{-=Ui-4^<Ysth1iphY?=iOyAx|E{65BbN#hs0o*=pa$Nyj=MT>HmtG8pUiXLbP7"
    "hk9jZ=mlQIk7M_kz#Vs!_4V@AfQ`xu1Y&xg^XaFOG=n;yZszwwlyuE-M+EA!KMNJ8L0;e{d2?}2lI^eL)1=JWsxyEu_`p<YmYrm!1Ac6f5XZ1W"
    "%N~Erzgbu(PG!AUYv&b-C;Zt$O|s>;Zb#apZ;o*oW!ebq9Y4zHiS0^B-Ga`R8>CMjeE1rzU*}jv03x2pXJ&0<nURA-;8CbStk6RH#T2A%SfB9L"
    "8kq~<C1Q97bS+;V*&(|Xd=K&U_Gd<Cx@S^e+p8z0LtgO*DnaxoIvXf)ZfLczSXLiXkQ%!L(|vH59SmTNw+YiQPK)XN=FlHCcb`@co`vC%)-a6@"
    "^>!5@?NB8f2J$*JvfXAR$4pBTctg~2jY<fQkqNmpah|ZxGFr#QrMy)m#sPtg7Rz{F6B=`7i!%g068r)%0#UnEPd-H??1YUY2X1m49PoAiColE@"
    "IstbBY1j2FqFXDHMlmb`q1iatv$5CHi?zy0poE~*U!FWuNMtkFFEN;yWP^Y6Zt*Ox+~66pKr4rD4FRT(P5N>3`d5y6`!W7TyOY+)!?&&hvoqvi"
    "j}8n5<`@kcq^YEhxw|Z0jF48CH^uW+a$2k81fHkV%B#B5@A+yZe+a<el=jea)xQmnY7$g{6kv+#iQ4K#Tlhr;-V46*RiX3I`=}oKmZM*cZ6H1w"
    "OFvZV?!S*{aTJAez78*2lsX1?17Jv2Jpp0p>@OlV;=q-$%-eu{2Q6()!j2rv;N0!t%)BFpUBR|A@Zz^8KYfd%bkxapDQr5(x}!99anvaWsgpjj"
    "i2iLca@xKcCG;5ycL?G0Osfn$qhLvKw(x!lT-HI(0({I9MnY*|yXz!0yr}fv@R1A2E4%|)MW!g)ZG0xB+T}C)vh+?d!IJ1~4GZS=9LCBsI%db)"
    "wUF>*TdM$Ppfr6iaz>MMAe@B&7QsP;+aV>KaQx#_<E6=R9gg0Q<RWBHGHEnHy&70YPzP~`Q>6;a>Egjo(BoJk*&48*W3wTH_%DHerkvlhMjQvu"
    "$yypZF;`2z02r!~@HF>QF-U`N^3p<7qprid+~gOkH2$U0+!?z7J$!qx3*QRmKwTr6&1icdVR7tk%dm7}r6?YgXlAq~Y1<_i-<FMDRUJ3kuvy@D"
    "5uNUCI)~XqLFKBD%vU0BvXm}SZ5No;>jo0XFGFEsylpN_c)JC5$AjUIg%%sz`ckkYuz#F^KT55y6&9f5Y14Ya9j-15Jqm4EO3yT2hUjDu2m}tx"
    "X*$GdR&?Mh5QIFc3Ls*5IY!ZikzU=>_ZYaZoaMaIOXPv=o6j;V%&*;h(9(YV<>?&Rhso*Mq$h5+Wn!pi)I*qqIvrVfkM`5^<`uWxQ29wq=n`Ip"
    "t66}i?4I9+n3LSQpT;<8><45LC0LnjEvjw);|FZ4_gRcWJ+!f^Ezm*rbnc*cxFuAlT%wrYz5U7GdRb?_+FySWZ0=axe7I5=ZGe=`1=%51<ZI!+"
    "p$L};@Do;sx`!{wfX(8J?b8aLDvg++`o38p6Gc`-TWdqXnWXTFbj>scjR(oK@^T#zj0|)5+vO@%v%`pKn*of>x_ajoi**U?gRzw~jlYV)8B7;g"
    "D9!w7L~!!OX5MauRKF8Enfk8CsUa<x=5~^V+ctlVNV>WNa&V&_02xGW+6hD1ChJU6v{4{QRkD<~(`@5wtlAO+;<T7Vl87)w)bB;xZHNL*i(<z*"
    "wN&d&)i7$uO)P5qzhzhwLV#C+U7Hk3=SBc~|GhgwcWF3@5shLZA?6Fa9%O=)6x6o;78i2_s%bkC_!pIooyo^G*dFa<((|dprS;Tn&W*~16zM65"
    "vF#$K0X1-6q&X%AJ0etH&aB(%q|L{bk`#M3PwXO~j!iOF!!Jnp_0q34-!zJ;Ta3ISJ-|*@<G55y>49zx0BTq5mm!YNjU}YNFF$b1hc4w?J}%yz"
    "gYYAVvlL*<VarHkE|*O7&Qk<;WU40{-rh_8gq4FFSQxGY7^_`nwiFc=Y&GAzI7*mIO~_Ebc(-0qb(df6xDMT}@wwjt@jfW49ddKeV}(oulHiK#"
    "Yg}t>2X0>Yf--O_6?plka0MFqCxT}|l1+zI#y|Bo9GN%qwC#m#g*7NtLIqaKPS9~M+OYrt&Sef_9<=g;00E0b=#>Eg(lB{hvBYQl0ssI200dcD"
)


def main():
    H = Hexagon()
    m = H.m
    n = 2 * m
    N = H.neighbours()
    removed = np.zeros(n, dtype=bool)
    removed[REMOVED] = True
    assert removed.sum() == len(REMOVED) and not removed[:m].any()          # distinct lines
    ends = np.array(NEW, dtype=np.int64)
    partner = np.full(n, -1, dtype=np.int64)
    partner[ends[:, 0]] = ends[:, 1]
    partner[ends[:, 1]] = ends[:, 0]
    lost = np.zeros(n, dtype=np.int64)
    np.add.at(lost, N[removed].ravel(), 1)
    # every point of a deleted line lies on only one of them, and is in exactly one new edge, inside its line
    assert lost.max() == 1 and len(np.unique(ends)) == 2 * len(ends) == lost.sum()
    assert np.array_equal(partner >= 0, lost == 1)
    for a, b in NEW:
        assert np.any(removed[N[a]] & np.isin(N[a], N[b]))

    keep = np.nonzero(~removed)[0]
    nn = len(keep)
    assert nn == n - len(REMOVED)
    newid = np.full(n, -1, dtype=np.int32)
    newid[keep] = np.arange(nn)
    for lo in range(0, nn, 100000):
        old = keep[lo:lo + 100000]
        row = N[old]
        gone = removed[row]
        assert np.array_equal(gone.sum(axis=1), lost[old])
        row[gone] = partner[old][gone.any(axis=1)]
        row = newid[row]
        assert row.min() >= 0
        row.sort(axis=1)
        assert np.all(np.diff(row, axis=1) > 0)
        N[lo:lo + len(row)] = row            # in place: the new number of a vertex is at most its old one
    del partner, lost
    # Delete each center and join pairs in the evolving neighborhood.
    live = np.ones(nn, dtype=bool)
    for center, rank in struct.iter_unpack("<II", lzma.decompress(base64.b85decode(CUTS))):
        assert live[center]
        live[center] = False
        left = sorted(N[center].tolist())
        while left:
            x = left.pop(0)
            rank, j = divmod(rank, len(left))
            y = left.pop(j)
            assert live[x] and live[y] and center in N[x] and center in N[y]
            N[x, N[x] == center] = y
            N[y, N[y] == center] = x
        assert rank == 0
    remap = np.full(nn, -1, dtype=np.int32)
    remap[live] = np.arange(live.sum())
    M = remap[N[:nn][live]]
    M.sort(axis=1)
    assert M.min() >= 0 and np.all(np.diff(M, axis=1) > 0)
    encode_sparse6(sys.stdout.buffer, len(M), M)


if __name__ == "__main__":
    main()
