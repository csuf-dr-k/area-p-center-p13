# Ported from Research/ExactOptimalityP16/discovery/pack16.py by port_export13.py, 2026-12-24.
"""p = 13: exact integer replay of engine streams (`loc13m emit`, `skel`, option cpr) and packing into the node codes of
the Lean tree checker `P13.FF.runN` (leaf/parts/L1_defs.lean).  Discovery tooling, NOT part of any proof: every check here
mirrors a check of the Lean checker only to build data that will pass.

Stream lines (C99 hex floats on the grid 1/SC): A k j v | C f j v px py | N k | W px py | P x1 y1 x2 y2 | E f | Y | Z j |
S q m | X j | M + leaf dump (LEAF ... END)."""
import sys
from leafexp13 import *

import json, os
_b = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'leaf', 'rootacc.json')   # written by leaf/port_leaf.py
ACC = json.load(open(_b))['acc'] if os.path.exists(_b) else None      # acceptance boxes: lists of thirteen (x0, x1, y0, y1)


class Bad(Exception):
    pass


def gi(s):
    v = float.fromhex(s) * SC; r = round(v)
    if abs(v - r) > 1e-4: raise Bad('off grid %s' % s)
    return r


def readbox(t):
    v = [gi(x) for x in t]
    return [(v[4 * k], v[4 * k + 1], v[4 * k + 2], v[4 * k + 3]) for k in range(NP)]


def con_ok(q, px, py, j, v):
    gx = tsub(px, q[1]) + tsub(q[0], px); gy = tsub(py, q[3]) + tsub(q[2], py)
    if j == 0: return v <= px and T2N <= (px - v) ** 2 + gy ** 2
    if j == 1: return px <= v and T2N <= (v - px) ** 2 + gy ** 2
    if j == 2: return v <= py and T2N <= (py - v) ** 2 + gx ** 2
    return py <= v and T2N <= (v - py) ** 2 + gx ** 2


def set_s(q, j, v): return q[:j] + (v,) + q[j + 1:]
def set_b(B, k, q): return B[:k] + [q] + B[k + 1:]
def fix_ok(B, px, py, f): return 0 <= px <= SC and 0 <= py <= SC and all(far4(px, px, py, py, T2N, q) for q in rest_of(B, (f,)))


def one_more(B, f):
    """Constraint group ((0, f, px, py), [(j, v)]) that empties box f, which has width 0 in one direction; None if not found."""
    q = B[f]
    for d in (0, 1):
        if q[2 * d] != q[2 * d + 1]: continue
        a, c = q[2 * d], 2 - 2 * d      # degenerate coordinate; c: index of the other coordinate's range
        for s in (0, 200, 500, 1000, 1700, 2600, 3600, 5000, 7000, 10000, 15000, 25000, 40000, 70000, 120000, 200000, 350000):
            for o in {q[c + 1] + s, q[c] - s}:
                for j, v, e in ((2 * d, a + 1, SC), (2 * d + 1, a - 1, 0)):
                    p = (e, o) if d == 0 else (o, e)
                    if fix_ok(B, p[0], p[1], f) and con_ok(q, p[0], p[1], j, v): return (0, f, p[0], p[1]), [(j, v)]
    return None


def uncovered(B, f):
    """A point of Q far from every box, next to the degenerate box f (terminal 'W'); None if not found."""
    q = B[f]
    for d in (0, 1):
        if q[2 * d] != q[2 * d + 1]: continue
        c = 2 - 2 * d
        for s in range(0, 6000, 40):
            for o in (q[c + 1] + s, q[c] - s):
                for e in (SC, 0):
                    p = (e, o) if d == 0 else (o, e)
                    if far4(p[0], p[0], p[1], p[1], T2N, q) and fix_ok(B, p[0], p[1], f): return p
    return None


def replay(lines, i=0, root=None):
    """Replay from line i (a node); returns (tree, next line).  tree: ('s', groups, q, m, l, r, box) | ('t', groups, term, box)."""
    def node(i, B):
        gs = []; B0 = B
        while True:
            t = lines[i].split(); i += 1
            k = t[0]
            if k == 'A':
                f, j, v = int(t[1]), int(t[2]), gi(t[3]); px, py = ANCN[f]; key = (1, f, px, py)
            elif k == 'C':
                f, j, v, px, py = int(t[1]), int(t[2]), gi(t[3]), gi(t[4]), gi(t[5]); key = (0, f, px, py)
            else: break
            if not gs or gs[-1][0] != key or len(gs[-1][1]) == 7:
                if key[0] == 0 and not fix_ok(B, px, py, f): raise Bad('C owner')
                gs.append((key, []))
            if not con_ok(B[f], px, py, j, v): raise Bad('con')
            gs[-1][1].append((j, v)); B = set_b(B, f, set_s(B[f], j, v))
        if k == 'S':
            q, m = int(t[1]), gi(t[2]); f, d = q >> 1, q & 1
            l, i = node(i, set_b(B, f, set_s(B[f], 2 * d + 1, m)))
            r, i = node(i, set_b(B, f, set_s(B[f], 2 * d, m)))
            return ('s', gs, q, m, l, r, B0), i
        if k == 'M':
            j = i
            while lines[j].split()[:1] != ['END']: j += 1
            return ('t', gs, ('m', B, lines[i:j + 1]), B0), j + 1
        if k == 'W':
            a = [gi(x) for x in t[1:]]
            if not all(far4(a[0], a[0], a[1], a[1], T2N, q) for q in B): raise Bad('W')
            return ('t', gs, ('w', *a), B0), i
        if k == 'P':
            a = [gi(x) for x in t[1:]]
            if not (fix_ok(B, a[0], a[1], 12) and fix_ok(B, a[2], a[3], 12) and (a[0] - a[2]) ** 2 + (a[1] - a[3]) ** 2 > 4 * T2N): raise Bad('P')
            return ('t', gs, ('p', *a), B0), i
        if k == 'E':
            q = B[int(t[1])]
            if not (q[1] < q[0] or q[3] < q[2]):
                g = one_more(B, int(t[1])); w = None if g else uncovered(B, int(t[1]))
                if w: return ('t', gs, ('w', *w), B0), i
                if g is None: raise Bad('E')
                gs.append(g)
            return ('t', gs, ('e', int(t[1])), B0), i
        if k == 'N':
            a = ANCN[int(t[1])]
            if not far4(a[0], a[0], a[1], a[1], T2N, B[int(t[1])]): raise Bad('N')
            return ('t', gs, ('n', int(t[1])), B0), i
        if k == 'Y':
            if not SC < 2 * B[12][0]: raise Bad('Y')
            return ('t', gs, ('y',), B0), i
        if k == 'Z':
            if ACC and not all(b[0] >= a[0] and b[1] <= a[1] and b[2] >= a[2] and b[3] <= a[3] for b, a in zip(B, ACC[int(t[1])])): raise Bad('Z')
            return ('t', gs, ('z', int(t[1])), B0), i
        if k == 'X': return ('t', gs, ('x', int(t[1]), B), B0), i
        raise Bad('line ' + ' '.join(t)[:80])
    while lines[i].split()[0] != 'ROOT': i += 1
    B = root or readbox(lines[i].split()[1:])
    t, i = node(i + 1, B)
    return B, t, i


# -------------------------------------------------------------------------------------------------------- packing
class Bits:
    """Little-endian bit string."""
    def __init__(self): self.v, self.n = 0, 0

    def add(self, x, w):
        if not 0 <= x < (1 << w): raise Fail('field %d bits: %d' % (w, x))
        self.v |= x << self.n; self.n += w
        return self

    def app(self, b): self.v |= b.v << self.n; self.n += b.n; return self


def enc_tt(t):
    b = Bits()
    if t[0] == 'x': return b.add(0, 3)
    if t[0] == 'l': return b.add(1, 3).add(t[1], 22).add(t[2], 22)
    if t[0] == 'e': return b.add(2, 3).add(t[1], 22).add(t[2], 22).app(enc_tt(t[3]))
    l = enc_tt(t[2])
    return b.add(3 + t[1], 3).add(l.n, 18).app(l).app(enc_tt(t[3]))


def enc_q(b, q):
    for x in q: b.add(x, 24)


def enc_step(b, s):
    if s[0] == 'fix': b.add(1, 3).add(s[1], 24).add(s[2], 24).add(s[3], 4)
    elif s[0] == 'mid': b.add(2, 3).add(s[1], 4).add(s[2], 4)
    elif s[0] == 'side':
        _, T, k, cm, qf, x0, x1, ps = s
        b.add(3, 3)
        for x in T: b.add(int(x), 1)
        b.add(k, 4).add(cm, 4).add(qf, 7).add(x0, 24).add(x1, 24).add(len(ps), 4)
        for p in ps: b.add(p[0], 43).add(p[1], 24).add(p[2], 24)
    else:
        _, i, j, qm, al, R, t = s
        b.add(4, 3).add(i, 4).add(j, 4).add(qm, 7).add(len(al), 4)
        for x in al: b.add(x, 4)
        b.add(0, 4 * (14 - len(al))); enc_q(b, R); e = enc_tt(t); b.add(e.n, 18).app(e)


def enc_cert(steps, t):
    b = Bits()
    for s in steps: enc_step(b, s)
    if t[0] == 'dual':
        b.add(0, 3).add(len(t[1]), 7)
        for ws in t[1]:
            b.add(len(ws), 4)
            for m, x, y in ws: b.add(m, 20).add(x + 2 ** 18, 19).add(y + 2 ** 18, 19)
    else:
        l = enc_cert([], t[2]); b.add(5, 3).add(t[1], 7).add(l.n, 18).app(l).app(enc_cert([], t[3]))
    return b


def enc_node(tag, gs, payload):
    g = Bits()
    for (an, f, px, py), cs in gs:
        g.add(an, 1).add(f, 4).add(len(cs), 3)
        if not an: g.add(px, 24).add(py, 24)
        for j, v in cs: g.add(j, 2).add(v, 24)
    return Bits().add(tag, 3).add(len(gs), 8).add(g.n, 15).app(g).app(payload)


def enc_box(B):
    b = Bits()
    for q in B: enc_q(b, q)
    return b.v


TAG = dict(m=0, w=1, p=2, e=3, n=4, y=5, z=6, x=7)


def enc_tree(t, stats=None):
    """Lean source of the packed tree."""
    if t[0] == 's':
        _, gs, q, m, l, r = t[:6]
        c = enc_node(0, gs, Bits().add(q & 1, 1).add(q >> 1, 4).add(m, 24))
        return '(.s %s %s %s)' % (hex(c.v), enc_tree(l, stats), enc_tree(r, stats))
    _, gs, u = t[:3]
    p = Bits()
    if u[0] == 'm':
        L = parse(u[2])[0]
        _, steps, tr, st = export_leaf(L, u[1]); p = enc_cert(steps, tr)
        if stats is not None:
            for k, v in st.items(): stats[k] = stats.get(k, 0) + v
            stats['M'] = stats.get('M', 0) + 1; stats['mbits'] = stats.get('mbits', 0) + p.n
    elif u[0] in 'wp':
        for x in u[1:]: p.add(x, 24)
    elif u[0] in 'enzx': p.add(u[1], 24)
    c = enc_node(TAG[u[0]], gs, p)
    if stats is not None: stats['bits'] = stats.get('bits', 0) + c.n
    return '(.t %s)' % hex(c.v)


def count(t): return 1 + count(t[4]) + count(t[5]) if t[0] == 's' else 1
