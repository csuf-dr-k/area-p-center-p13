"""p = 13 candidate system (handoff docs/02), built independently from the handoff JSON *data*.

Adapted from Research/ExactOptimalityP16/generators/sysdef.py (itself from p = 12; own earlier code), 2026-12-24:
no symmetry (thirteen independent centers), 106 variables.  The handoff scripts are not executed.  This module reads
only `handoff/data/candidate.json` (incidence: witnesses, free axes, contacts) and constructs the 106 equations as
exact sparse polynomials of degree <= 2 over Fractions.

Variable order (docs/02):
  z0..z25    coordinates of the centers F0..F12 (x then y)
  z26        t = R^2
  z27..z54   free witness coordinates, witness order, x before y
  z55..z105  contact weights, contact array order
Equations, in this order:
  0..50    sqd(F_i, W_k) - t                                  (contact (k, i))
  51..76   center i = 0..12, coordinate j = 0,1:  sum over contacts (k, i) of w_e (F_i[j] - W_k[j])
  77..104  witness k, free coordinate j: sum over contacts (k, i) of w_e (W_k[j] - F_i[j])
  105      sum w - 1
"""
import json, os
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
HANDOFF = os.path.join(HERE, '..', 'handoff', 'data')
N = 106
P, NW, NE, NF = 13, 23, 51, 28     # centers, witnesses, contacts, free witness coordinates
T0, U0, W0 = 26, 27, 55            # index of t, first free witness coordinate, first weight


def load(name):
    with open(os.path.join(HANDOFF, name)) as f:
        return json.load(f)


# --- polynomials: dict monomial(tuple of sorted var indices, len <= 2) -> Fraction ---
def pconst(c):
    return {(): Fr(c)} if c != 0 else {}


def pvar(i):
    return {(i,): Fr(1)}


def padd(p, q):
    r = dict(p)
    for m, c in q.items():
        r[m] = r.get(m, Fr(0)) + c
        if r[m] == 0:
            del r[m]
    return r


def pscale(p, a):
    return {m: c * a for m, c in p.items() if c * a != 0}


def psub(p, q):
    return padd(p, pscale(q, -1))


def pmul(p, q):
    r = {}
    for m1, c1 in p.items():
        for m2, c2 in q.items():
            m = tuple(sorted(m1 + m2))
            assert len(m) <= 2, 'degree > 2'
            r[m] = r.get(m, Fr(0)) + c1 * c2
            if r[m] == 0:
                del r[m]
    return r


def build():
    D = load('candidate.json')
    reps = D['representatives']
    E = [(c['witness'], c['center']) for c in D['contacts']]
    assert len(reps) == NW and len(E) == NE
    F = [[pvar(2 * i), pvar(2 * i + 1)] for i in range(P)]
    t = pvar(T0)
    off = U0
    W = []
    for v in reps:
        q = []
        for j in range(2):
            if j in v['free_axes']:
                q.append(pvar(off)); off += 1
            else:
                val = Fr(v['point'][j])
                assert val in (0, 1), 'fixed witness coordinate must be 0 or 1'
                q.append(pconst(val))
        W.append(q)
    assert off == W0
    w = [pvar(W0 + e) for e in range(NE)]
    eqs = []
    for (k, i) in E:
        dx = psub(F[i][0], W[k][0]); dy = psub(F[i][1], W[k][1])
        eqs.append(psub(padd(pmul(dx, dx), pmul(dy, dy)), t))
    for i in range(P):
        for j in range(2):
            s = {}
            for e, (k, l) in enumerate(E):
                if l == i:
                    s = padd(s, pmul(w[e], psub(F[l][j], W[k][j])))
            eqs.append(s)
    for k, v in enumerate(reps):
        for j in v['free_axes']:
            s = {}
            for e, (kk, i) in enumerate(E):
                if kk == k:
                    s = padd(s, pmul(w[e], psub(W[k][j], F[i][j])))
            eqs.append(s)
    s = pconst(-1)
    for e in range(NE):
        s = padd(s, w[e])
    eqs.append(s)
    assert len(eqs) == N
    return dict(D=D, reps=reps, E=E, eqs=eqs)


def peval(p, x):
    s = Fr(0)
    for m, c in p.items():
        v = c
        for i in m:
            v *= x[i]
        s += v
    return s


def pgrad(p, x):
    """Gradient at x (exact)."""
    g = [Fr(0)] * N
    for m, c in p.items():
        if len(m) == 1:
            g[m[0]] += c
        elif len(m) == 2:
            i, j = m
            g[i] += c * x[j]
            g[j] += c * x[i]
    return g
