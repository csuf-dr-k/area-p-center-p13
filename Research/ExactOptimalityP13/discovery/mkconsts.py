#!/usr/bin/env python3
"""Constants file of the p = 13 engine (discovery).  Every labelled image of the candidate at the threshold THq is
enumerated from the candidate centers and the anchors alone (all injective anchor -> center maps within sqrt(THq)).
usage: mkconsts.py THNUM THDEN OUT"""
import json, os, sys
from fractions import Fraction as Fr
import mpmath as mp
mp.mp.dps = 50
HERE = os.path.dirname(os.path.abspath(__file__)); D = os.path.join(HERE, '..', 'handoff', 'data')
TH = Fr(int(sys.argv[1]), int(sys.argv[2])); c = json.load(open(D + '/candidate.json')); R = [mp.mpf(s) for s in c['root_vector']]
sys.path.insert(0, os.path.join(HERE, '..', 'generators')); from anchors13 import AF as A, SEP, D as AD
F = [(R[2*i], R[2*i+1]) for i in range(13)]; ts = R[26]; T = mp.mpf(TH.numerator) / TH.denominator
assert T > ts and 4 * TH < Fr(SEP, AD**2), (T - ts)
def g(m, p):
    x, y = p
    if m & 1: x, y = y, x
    if m & 2: x = 1 - x
    if m & 4: y = 1 - y
    return x, y
out = []; near = []
for m in range(8):
    G = [g(m, p) for p in F]
    d = lambda k, i: (G[i][0] - mp.mpf(A[k][0].numerator) / A[k][0].denominator) ** 2 + (G[i][1] - mp.mpf(A[k][1].numerator) / A[k][1].denominator) ** 2
    ok = [[i for i in range(13) if d(k, i) <= T] for k in range(12)]
    near += [float(d(k, i) - T) for k in range(12) for i in range(13) if abs(d(k, i) - T) < 1e-3]
    def rec(k, used, asg):
        if k == 12: out.append((m, asg + [i for i in range(13) if i not in used])); return
        for i in ok[k]:
            if i not in used: rec(k + 1, used | {i}, asg + [i])
    rec(0, frozenset(), [])
print('separation', SEP, 'threshold - t* =', mp.nstr(T - ts, 6), ' 4*THq =', float(4 * TH), ' images', len(out), ' tight anchor distances', near)
LI = json.load(open(D + '/label_images.json')); print('handoff label_images keys', list(LI)[:8], 'count', LI.get('count') or len(LI.get('images', [])))
im = []
for m, pi in out:
    G = [g(m, F[i]) for i in pi]; im.append(G); print('  image g=%d free center (%s, %s) pi %s' % (m, mp.nstr(G[12][0], 6), mp.nstr(G[12][1], 6), pi))
s = lambda v: mp.nstr(v, 25)
with open(sys.argv[3], 'w') as f:
    f.write('T 1 %s\nTSTAR 1 %s\n' % (mp.nstr(T, 20), mp.nstr(ts, 30)))
    f.write('ANCH 24 ' + ' '.join(repr(float(v)) for a in A for v in a) + '\n')
    f.write('CAND 26 ' + ' '.join(s(v) for p in im[0] for v in p) + '\n')
    f.write('NIMG 1 %d\nIMG %d ' % (len(im), 26 * len(im)) + ' '.join(s(v) for G in im for p in G for v in p) + '\n')
    f.write('IMGG %d ' % len(im) + ' '.join(str(m) for m, _ in out) + '\n')
