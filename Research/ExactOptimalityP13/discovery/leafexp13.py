# Ported from Research/ExactOptimalityP16/discovery/leafexp.py by port_export13.py, 2026-12-24.
"""p = 13 leaf exporter (discovery tooling, NOT part of any proof).

Turns an audited relaxation leaf of the engine loc13m (text dump, options auditm= / emission) into a certificate for
the Lean leaf checker `P13.FF.chkL` (leaf/parts/L1_defs.lean).  Every check of the Lean checker is mirrored here in exact
integer arithmetic only to build data that will pass; the verification is the Lean kernel's.
"""
import math
from fractions import Fraction as Fr
import os
SB = int(os.environ.get('SB', '12'))     # scale 3125 * 2^SB
MB = int(os.environ.get('MB', '16'))     # bits of the tip parameter
DB = int(os.environ.get('DB', '4'))     # reference differences in units 2^DB / SC
SC = 3125 * 2 ** SB
T2N = 377572977 * 2 ** (2 * SB - 10)
RLN = 12173121 * 25 * 2 ** (2 * SB - 10)
RRN = math.isqrt(T2N) + 1
M = 1 << MB
NP = 13
ANC = [(100000, 66667), (40000, 100000), (40000, 33333), (80000, 33333), (0, 33333), (60000, 66667), (20000, 66667), (100000, 0), (60000, 0), (20000, 0), (80000, 100000), (0, 100000)]
ANCN = [(a * SC // 100000, b * SC // 100000) for a, b in ANC]


class Fail(Exception):
    pass


def tsub(a, b): return a - b if a > b else 0
def fl(x): return max(0, math.floor(Fr(x) * SC))
def cl(x): return max(0, math.ceil(Fr(x) * SC))


def far4(X0, X1, Y0, Y1, rho, q):
    gx = tsub(X0, q[1]) + tsub(q[0], X1)
    gy = tsub(Y0, q[3]) + tsub(q[2], Y1)
    return rho < gx * gx + gy * gy


# ------------------------------------------------------------------------------------------------------- parser
def parse(lines):
    leaves, cur, w, c = [], None, None, None
    hx = float.fromhex
    for line in lines:
        t = line.split()
        if not t: continue
        k = t[0]
        if k == 'WEIGHT': w = (float(t[1]), int(t[2]), int(t[3]), int(t[4]), int(t[5]))
        elif k == 'LEAF': cur = {'W': [], 'certs': [], 'w': w}; leaves.append(cur)
        elif k == 'BOX':
            v = [hx(x) for x in t[1:]]; cur['box'] = [(v[2 * i], v[2 * i + 1]) for i in range(2 * NP)]
        elif k == 'WIT':
            a = t[1:]
            cur['W'].append(dict(kind=int(a[1]), ban=int(a[2]), used=int(a[3]), relu=int(a[4]), drank=int(a[5]),
                                 nown=int(a[6]), own=[int(a[7]), int(a[8]), int(a[9])], nalt=int(a[10]),
                                 alt=[int(x) for x in a[11:15]], dep=int(a[15]), sd=int(a[16]), dr=int(a[17]),
                                 ti=int(a[18]), tj=int(a[19]), tsg=int(a[20]), lo=(hx(a[23]), hx(a[24])),
                                 hi=(hx(a[25]), hx(a[26]))))
        elif k == 'CERT': c = {'ch': [int(x) for x in t[3:3 + int(t[2])]]}; cur['certs'].append(c)
        elif k == 'CW': c['wi'] = [int(x) for x in t[2:]]
        elif k == 'CC':
            n = int(t[1]); c['cc'] = [(int(t[2 + 3 * i]), int(t[3 + 3 * i]), hx(t[4 + 3 * i])) for i in range(n)]
        elif k == 'CX': c['x'] = [hx(x) for x in t[2:]]
    return leaves


# ------------------------------------------------------------------------------------------------------ tip trees
def cell(B, ml, mh):
    a0, a1, b0, b1, c0, c1, d0, d1 = B[:8]
    X0 = tsub(M * (a0 + c0) + 2 * ml * tsub(d0, b1), 2 * mh * tsub(b1, d0)) >> (MB + 1)
    X1 = (tsub(M * (a1 + c1) + 2 * mh * tsub(d1, b0), 2 * ml * tsub(b0, d1)) >> (MB + 1)) + 1
    Y0 = tsub(M * (b0 + d0) + 2 * ml * tsub(a0, c1), 2 * mh * tsub(c1, a0)) >> (MB + 1)
    Y1 = (tsub(M * (b1 + d1) + 2 * mh * tsub(a1, c0), 2 * ml * tsub(c0, a1)) >> (MB + 1)) + 1
    return X0, X1, Y0, Y1


def mus(B):
    a0, a1, b0, b1, c0, c1, d0, d1, ra, rb = B
    llo = (tsub(c0, a1) + tsub(a0, c1)) ** 2 + (tsub(d0, b1) + tsub(b0, d1)) ** 2
    if 4 * rb < llo: return 'X'
    if llo == 0: return None
    lhi = tsub(c1, a0) ** 2 + tsub(a1, c0) ** 2 + tsub(d1, b0) ** 2 + tsub(b1, d0) ** 2
    mh = math.isqrt(max(0, (4 * M * M * rb - llo * M * M) // (4 * llo)))
    while 4 * M * M * rb > llo * (M * M + 4 * mh * mh): mh += 1
    v = 4 * M * M * ra - lhi * M * M
    ml = 0 if v <= 0 else math.isqrt(v // (4 * lhi))
    while ml > 0 and lhi * (M * M + 4 * ml * ml) > 4 * M * M * ra: ml -= 1
    return ml, mh


E_COST, M_COST, RW = 40, 10, 0.7


def build(B, ms, reg, d, cnt):
    """Tree, number of cells, estimated operations."""
    cnt[0] += 1
    if cnt[0] > 20000 or d > 50: raise Fail('tip tree')
    mu = mus(B)
    if mu == 'X': return ('x',), 1, 8
    rest = ms
    if mu:
        L = cell(B, *mu)
        rest = [q for q in ms if not far4(*L, B[9], q)]
        if not rest and L[0] >= reg[0] and L[1] <= reg[1] and L[2] >= reg[2] and L[3] <= reg[3]:
            return ('l',) + mu, 1, E_COST + M_COST * len(ms)
    w = [B[1] - B[0], B[3] - B[2], B[5] - B[4], B[7] - B[6], RW * (math.sqrt(B[9]) - math.sqrt(B[8]))]
    q = max(range(5), key=lambda k: w[k])
    mid = (B[2 * q] + B[2 * q + 1]) // 2
    b1, b2 = list(B), list(B)
    b1[2 * q + 1] = mid; b2[2 * q] = mid
    t1, l1, c1 = build(b1, rest, reg, d + 1, cnt)
    t2, l2, c2 = build(b2, rest, reg, d + 1, cnt)
    nl, dis, t = l1 + l2, len(ms) - len(rest), ('s', q, t1, t2)
    ev = E_COST + len(ms) * M_COST
    if dis and nl * dis * M_COST > ev: return ('e',) + mu + (t,), nl, c1 + c2 + ev + 5
    return t, nl, c1 + c2 + nl * dis * M_COST + 5


# ---------------------------------------------------------------------------------------------------------- facts
class Fact:
    def __init__(self, b, cs, al): self.b, self.cs, self.al = b, cs, al


def mkF(b, cs, al): return Fact(b, [al[0]] + cs, []) if len(al) == 1 else Fact(b, cs, al)


def rest_of(B, skip): return [B[m] for m in range(NP) if m not in skip]


def flX(b, q): return (tsub(SC, q[1]), tsub(SC, q[0]), q[2], q[3]) if b else q
def flY(b, q): return (q[0], q[1], tsub(SC, q[3]), tsub(SC, q[2])) if b else q
def swQ(b, q): return (q[2], q[3], q[0], q[1]) if b else q
def tbox(T, q): return flY(T[2], flX(T[1], swQ(T[0], q)))
def tibox(T, q): return swQ(T[0], flX(T[1], flY(T[2], q)))


TR = {(0, 0): (0, 0, 0), (0, 1): (0, 1, 0), (1, 0): (0, 0, 1), (1, 1): (0, 1, 1),
      (2, 0): (1, 0, 0), (2, 1): (1, 1, 0), (3, 0): (1, 0, 1), (3, 1): (1, 1, 1)}


def side_pieces(B, T, k, cm, klo, nr):
    K = tbox(T, B[k])
    near = [q for q in (tbox(T, q) for q in rest_of(B, (k, cm))) if q[2] < RRN]
    r0, r1 = math.sqrt(RLN), math.sqrt(T2N)
    rho = [RLN] + [int((r0 + (r1 - r0) * p / nr) ** 2) for p in range(1, nr)] + [T2N]
    ps, a0s, a1s = [], [], []
    for p in range(nr):
        ra, rb = rho[p], rho[p + 1]
        v = ra - K[3] ** 2
        wmin = 0 if v <= 0 else math.isqrt(v)
        v2 = rb - K[2] ** 2
        wmax = 0 if v2 <= 0 else math.isqrt(v2 - 1) + 1
        ps.append((rb, wmin, wmax))
        a0, a1 = max(klo, K[0] + wmin), K[1] + wmax
        if a1 < a0: continue
        if not a1 < SC or not all(far4(a0, a1, 0, 0, rb, q) for q in near): raise Fail('side')
        a0s.append(a0); a1s.append(a1)
    return ps, (min(a0s) if a0s else 0), (max(a1s) if a1s else 0), (12 + 10 * len(near)) * nr + 16 * 12


def step_side(B, F, w, qf):
    T = TR[(w['sd'], w['dr'])]
    k, cm = w['own'][0], w['own'][1]
    S = tbox(T, F[qf].b)
    if S[3] != 0 or k not in F[qf].cs: raise Fail('side start')
    for nr in (1, 2, 3, 6, 12):
        try: ps, x0, x1, cost = side_pieces(B, T, k, cm, S[0], nr); break
        except Fail:
            if nr == 12: raise
    return ('side', T, k, cm, qf, x0, x1, ps), Fact(tibox(T, (x0, x1, 0, 0)), [k, cm], []), cost


def midB(p, q): return ((p[0] + q[0]) // 2, (p[1] + q[1]) // 2 + 1, (p[2] + q[2]) // 2, (p[3] + q[3]) // 2 + 1)


# ------------------------------------------------------------------------------------------------------------ dual
def dual(B, F, wts):
    """Mirror of dualRun; wts[q] = list of (mu, ax, ay) aligned with F[q].cs.  Returns the margin."""
    a = [[0, 0] for _ in range(NP)]
    L = Mu = S = 0
    for f, w in zip(F, wts):
        vx = vy = 0
        for k, (mu, ax, ay) in zip(f.cs, w):
            vx += mu * ax; vy += mu * ay
            a[k][0] += mu * ax; a[k][1] += mu * ay
            Mu += mu; S += mu * (ax * ax + ay * ay)
        L += vx * (f.b[0] if vx > 0 else f.b[1]) + vy * (f.b[2] if vy > 0 else f.b[3])
    for k in range(NP):
        L -= a[k][0] * (B[k][1] if a[k][0] > 0 else B[k][0]) + a[k][1] * (B[k][3] if a[k][1] > 0 else B[k][2])
    return 2 * 2 ** DB * L - T2N * Mu - 4 ** DB * S


def make_dual(B, F, fmap, cert):
    x, wi = cert['x'], cert['wi']
    raw = []
    for k, w, mu in cert['cc']:
        if mu <= 0: continue
        q = (-1 - w) if w < 0 else fmap[wi[w]]
        P = [Fr(v, SC) for v in (F[q].b[0], F[q].b[2])] if w < 0 else [Fr(x[2 * NP + 2 * w]), Fr(x[2 * NP + 2 * w + 1])]
        if k not in F[q].cs: raise Fail('dual contact')
        # (ax, ay) is only the reference of a linear bound: any value is valid, so clamp it to the 19-bit field of pack13
        ax, ay = (max(-2 ** 18, min(2 ** 18 - 1, round((P[e] - Fr(x[2 * k + e])) * SC / 2 ** DB))) for e in (0, 1))
        raw.append((q, F[q].cs.index(k), mu, ax, ay))
    mx = max(r[2] for r in raw)
    for mb in (10, 12, 14, 17, 20):
        for tau in (1e-1, 3e-2, 1e-2, 3e-3, 1e-3, 1e-4, 1e-5, 0.0):
            wts = [[] for _ in F]
            for q, c, mu, ax, ay in raw:
                m = round(mu / mx * (2 ** mb - 1))
                if mu < tau * mx or m == 0: continue
                while len(wts[q]) <= c: wts[q].append((0, 0, 0))
                wts[q][c] = (m, ax, ay)
            if dual(B, F, wts) > 0: return wts, sum(len(w) for w in wts)
    raise Fail('dual margin')


# ----------------------------------------------------------------------------------------------------------- leaf
def needed(L):
    W = L['W']
    s = set(q for q, w in enumerate(W) if w['used'] and not w['ban'])
    ml = max((len(c['ch']) for c in L['certs']), default=0)
    s |= set(q for q, w in enumerate(W) if 0 <= w['drank'] < ml and not w['ban'])
    for c in L['certs']: s |= set(c['wi'])
    st = list(s)
    while st:
        d = W[st.pop()]['dep']
        if d >= 0 and d not in s: s.add(d); st.append(d)
    return sorted(s)


def export_leaf(L, box=None):
    """Certificate of a leaf dump; `box` = thirteen integer boxes (default: the dumped box rounded outwards)."""
    if box is None:
        b = [(fl(a), cl(c)) for a, c in L['box']]
        box = [b[2 * k] + b[2 * k + 1] for k in range(NP)]
    B, W = box, L['W']
    F = [Fact((a, a, c, c), [k], []) for k, (a, c) in enumerate(ANCN)]
    fmap, midf, steps = {}, {}, []
    st = dict(fix=0, mid=0, side=0, tip=0, cells=0, ops=0, dual=0, split=0)

    def push(s, f, kind, cost):
        steps.append(s); F.append(f); st[kind] += 1; st['ops'] += cost
        return len(F) - 1

    def idx(q, n): return n - 1 - q if q >= NA else (n - NA) + q      # position in the Lean fact list of length n
    NA = NP - 1
    for q in needed(L):
        w = W[q]
        if w['kind'] == 2:
            px, py, f = round(w['lo'][0] * SC), round(w['lo'][1] * SC), w['own'][0]
            px, py = min(max(px, 0), SC), min(max(py, 0), SC)
            if not all(far4(px, px, py, py, T2N, r) for r in rest_of(B, (f,))): raise Fail('fix')
            fmap[q] = push(('fix', px, py, f), Fact((px, px, py, py), [f], []), 'fix', 200)
        elif w['kind'] == 0:
            qf = w['own'][0] if w['dep'] < 0 else fmap[w['dep']]
            s, f, c = step_side(B, F, w, qf)
            fmap[q] = push(s[:4] + (idx(qf, len(F)),) + s[5:], f, 'side', c)
        else:
            i, j = w['ti'], w['tj']
            if w['dep'] == -2:
                if (i, j) not in midf:
                    mb = midB(B[i], B[j])
                    if not all(far4(*mb, T2N, r) for r in rest_of(B, (i, j))): raise Fail('mid')
                    midf[(i, j)] = push(('mid', i, j), Fact(mb, [i, j], []), 'mid', 200)
                qm = midf[(i, j)]
            else: qm = fmap[w['dep']]
            if w['tsg'] > 0: i, j = j, i
            if i not in F[qm].cs or j not in F[qm].cs: raise Fail('tip meet')
            al = [w['own'][2]] if w['nown'] == 3 else w['alt'][:w['nalt']]
            reg = (max(1, fl(w['lo'][0]) - 2), min(SC - 1, cl(w['hi'][0]) + 2),
                   max(1, fl(w['lo'][1]) - 2), min(SC - 1, cl(w['hi'][1]) + 2))
            t, nl, c = build(list(B[i] + B[j]) + [RLN, T2N], rest_of(B, (i, j, *al)), reg, 0, [0])
            st['cells'] += nl
            fmap[q] = push(('tip', i, j, idx(qm, len(F)), al, reg, t), mkF(reg, [i, j], al), 'tip', c)
    certs = {tuple(c['ch']): c for c in L['certs']}

    def tree(prefix, F, fmap):
        if prefix in certs:
            wts, nc = make_dual(B, F, fmap, certs[prefix])
            st['dual'] += 1; st['ops'] += 30 * nc + 200
            o = wts[:NA - 1:-1] if len(F) > NA else []
            o = o + wts[:NA]
            while o and not o[-1]: o.pop()
            return ('dual', o)
        lev = len(prefix)
        wq = [q for q, w in enumerate(W) if w['drank'] == lev and not w['ban']]
        if len(wq) != 1: raise Fail('no disjunction at level %d' % lev)
        wq = wq[0]
        al = W[wq]['alt'][:W[wq]['nalt']]
        if len(al) < 2: return tree(prefix + (0,), F, fmap)

        def chain(fi, js, F):
            f, n = F[fi], len(F)
            st['split'] += 1
            c1 = tree(prefix + (js[0],), F + [Fact(f.b, [al[js[0]]] + f.cs, [])], {**fmap, wq: n})
            F2 = F + [mkF(f.b, f.cs, [al[b] for b in js[1:]])]
            c2 = tree(prefix + (js[1],), F2, {**fmap, wq: n}) if len(js) == 2 else chain(n, js[1:], F2)
            return ('split', idx(fi, n), c1, c2)
        return chain(fmap[wq], list(range(len(al))), F)
    return B, steps, tree((), F, fmap), st


# ---------------------------------------------------------------------------------------------------- Lean source
def q4(b): return '⟨%d,%d,%d,%d⟩' % tuple(b)


def ltt(t):
    if t[0] == 'x': return '.xx'
    if t[0] == 'l': return '(.lf %d %d)' % t[1:]
    if t[0] == 'e': return '(.ev %d %d %s)' % (t[1], t[2], ltt(t[3]))
    return '(.s%d %s %s)' % (t[1], ltt(t[2]), ltt(t[3]))


def lstep(s):
    k = s[0]
    if k == 'fix': return '(.fix %d %d %d)' % s[1:]
    if k == 'mid': return '(.mid %d %d)' % s[1:]
    if k == 'side':
        _, T, kk, cm, qf, x0, x1, ps = s
        return '(.side ⟨⟨%s⟩,%d,%d,%d,%d,%d,[%s]⟩)' % (','.join('true' if b else 'false' for b in T), kk, cm, qf, x0, x1,
                                                     ','.join('(%d,%d,%d)' % p for p in ps))
    _, i, j, qm, al, R, t = s
    return '(.tip ⟨%d,%d,%d,[%s],%s,%s⟩)' % (i, j, qm, ','.join(map(str, al)), q4(R), ltt(t))


def lwt(w): return '⟨%d,%d,%d,%d,%d⟩' % (w[0], max(w[1], 0), max(-w[1], 0), max(w[2], 0), max(-w[2], 0))


def lcert(steps, t):
    if t[0] == 'dual': b = '(.dual [%s])' % ','.join('[%s]' % ','.join(lwt(w) for w in ws) for ws in t[1])
    else: b = '(.split %d %s %s)' % (t[1], lcert([], t[2]), lcert([], t[3]))
    for s in reversed(steps): b = '(.step %s %s)' % (lstep(s), b)
    return b
