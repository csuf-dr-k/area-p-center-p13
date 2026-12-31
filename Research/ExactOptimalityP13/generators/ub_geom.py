# Ported from Research/ExactOptimalityP16/generators/ub_geom.py by generators/port_geom.py, 2026-12-24. No inversion.
"""Shared geometry of the p = 13 candidate (split out of gen_ub.py, own code, 2026-12-11).
Reads only handoff *data* (candidate.json, vertices.json)."""
import sys, os, json, itertools, re
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import mpmath as mp
from pex import V as Var, C, orient, sqd, circ, vars_of

mp.mp.dps = 60
HD = os.path.join(HERE, '..', 'handoff', 'data')
cand = json.load(open(os.path.join(HD, 'candidate.json')))
VJ = json.load(open(os.path.join(HD, 'vertices.json')))['vertices']
ROOT = [mp.mpf(s) for s in cand['root_vector']]
assert len(ROOT) == 106
env = {i: ROOT[i] for i in range(106)}
R = [Var(i) for i in range(106)]
C0, C1 = C(0), C(1)
P = 13
FA = [(R[2 * i], R[2 * i + 1]) for i in range(P)]
FL = ['(rv %d, rv %d)' % (2 * i, 2 * i + 1) for i in range(P)]
tA = R[26]
CONT = [(c['witness'], c['center']) for c in cand['contacts']]
assert len(CONT) == 51

def pt(sx, sy):
    """vertex from coordinate specs: int constant, ('v', k) or ('1-v', k)."""
    def one(s):
        if isinstance(s, int): return C(s), '%d' % s
        if s[0] == 'v': return R[s[1]], 'rv %d' % s[1]
        return 1 - R[s[1]], '1 - rv %d' % s[1]
    (ax, lx), (ay, ly) = one(sx), one(sy)
    return (ax, ay), '(%s, %s)' % (lx, ly)

# vertex id -> (coordinate specs, sides, (witness, inverted)), derived by matching vertices.json with the witnesses
def _specs():
    off, out = 27, []
    for v in cand['representatives']:
        q = []
        for j in range(2):
            if j in v['free_axes']: q.append(('v', off)); off += 1
            else:
                assert float(v['point'][j]) in (0.0, 1.0); q.append(int(float(v['point'][j])))
        out.append(tuple(q))
    assert off == 55 and len(out) == 23
    return out
def _inv(s): return 1 - s if isinstance(s, int) else ('1-v', s[1])
def _sides(sp):
    return {'%s%d' % ('xy'[n], sp[n]) for n in range(2) if isinstance(sp[n], int)}
TAB = {}
for _k, _sp in enumerate(_specs()):
    for _b in (False,):
        _s = tuple(map(_inv, _sp)) if _b else _sp
        _p, _ = pt(*_s)
        _m = [j for j, vj in enumerate(VJ) if all(abs(_p[n].ev(env) - mp.mpf(vj['point'][n])) < mp.mpf(10) ** -12 for n in range(2))]
        assert len(_m) == 1 and _m[0] not in TAB, (_k, _b, _m)
        TAB[_m[0]] = (_s, _sides(_s), (_k, _b))
assert len(TAB) == 23
NV = len(VJ)
assert NV == 28
INC = [VJ[j]['owners'] for j in range(NV)]
VA, VL, SIDES, CIRC = [None] * NV, [None] * NV, [set() for _ in range(NV)], {}
for j in range(NV):
    if j in TAB:
        (sx, sy), sd, _ = TAB[j]
        VA[j], VL[j] = pt(sx, sy)
        SIDES[j] = sd
        assert VJ[j]['tight'], j
    else:
        assert not VJ[j]['tight'] and len(INC[j]) == 3, j
        for perm in itertools.permutations(INC[j]):
            if perm[0] != min(INC[j]): continue
            if orient(FA[perm[0]], FA[perm[1]], FA[perm[2]]).ev(env) > 0:
                CIRC[j] = list(perm); break
        VA[j] = circ(*[FA[k] for k in CIRC[j]])
        VL[j] = 'circ F%d F%d F%d' % tuple(CIRC[j])
for j in range(NV):
    for n in range(2):
        assert abs(VA[j][n].ev(env) - mp.mpf(VJ[j]['point'][n])) < mp.mpf(10) ** -14, (j, n)
    for i in INC[j]:
        d = sqd(VA[j], FA[i]).ev(env) - tA.ev(env)
        assert (abs(d) < mp.mpf(10) ** -50) if j in TAB else d < -mp.mpf(10) ** -5, (j, i, d)
# every center's nearest-other check: owners of a vertex are exactly the nearest centers
for j in range(NV):
    ds = sorted((sqd(VA[j], FA[i]).ev(env), i) for i in range(P))
    near = sorted(i for dd, i in ds if dd - ds[0][0] < mp.mpf(10) ** -40)
    assert near == sorted(INC[j]), (j, near, INC[j])

# cells of F0..F12: owned vertices in counter-clockwise order
CELLS = []
for i in range(P):
    J = [j for j in range(NV) if i in INC[j]]
    cx = sum(VA[j][0].ev(env) for j in J) / len(J)
    cy = sum(VA[j][1].ev(env) for j in J) / len(J)
    J.sort(key=lambda j: mp.atan2(VA[j][1].ev(env) - cy, VA[j][0].ev(env) - cx))
    # start at a tight vertex
    k0 = min(k for k in range(len(J)) if J[k] in TAB)
    CELLS.append(J[k0:] + J[:k0])

