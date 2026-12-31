"""Independent fidelity check (exact and 60-digit arithmetic; NOT part of any proof): reads the candidate system from the text
of parts/A_defs.lean and the root box from the Lean parts, and compares them with the handoff data files.  It does not use
the generators that wrote those parts.  usage: ./run.sh discovery/fidelity13.py"""
import re, json, glob
from fractions import Fraction as Fr
import mpmath as mp
mp.mp.dps = 80
A = open('parts/A_defs.lean').read(); C = json.load(open('handoff/data/candidate.json')); RC = json.load(open('handoff/data/root_certificate.json'))
def body(name): i = A.index('def %s ' % name); return A[A.index('![', i) + 2: A.index(']', A.index('![', i))]
def pairs(s): return re.findall(r'\(([^(),]+), ([^(),]+)\)', s)
var = lambda t: ('v', int(t.split()[1])) if t.startswith('z ') else ('c', int(t))
cz = [tuple(map(var, p)) for p in pairs(body('cz'))]; wz = [tuple(map(var, p)) for p in pairs(body('wz'))]
ctc = [tuple(map(int, p)) for p in pairs(body('ctc'))]; fwc = [tuple(map(int, p)) for p in pairs(body('fwc'))]
assert (len(cz), len(wz), len(ctc), len(fwc)) == (13, 23, 51, 28)
assert cz == [(('v', 2 * i), ('v', 2 * i + 1)) for i in range(13)]
assert ctc == [(c['witness'], c['center']) for c in C['contacts']]
assert ctc == [(k, i) for k, r in enumerate(C['representatives']) for i in sorted(r['owners'])], 'contacts = owners of every witness'
assert fwc == [(k, a) for k, r in enumerate(C['representatives']) for a in r['free_axes']]
n = 27
for k, r in enumerate(C['representatives']):
    for a in range(2):
        if a in r['free_axes']: assert wz[k][a] == ('v', n); n += 1
        else: assert wz[k][a] == ('c', int(float(r['point'][a]))) and float(r['point'][a]) in (0.0, 1.0)
assert n == 55
z = [mp.mpf(v) for v in C['root_vector']]; ev = lambda t: z[t[1]] if t[0] == 'v' else mp.mpf(t[1])
F = [tuple(map(ev, p)) for p in cz]; W = [tuple(map(ev, p)) for p in wz]; w = z[55:]
res = [(F[i][0] - W[k][0]) ** 2 + (F[i][1] - W[k][1]) ** 2 - z[26] for k, i in ctc]
res += [mp.fsum(w[e] * (F[i][j] - W[k][j]) for e, (k, i) in enumerate(ctc) if i == c) for c in range(13) for j in range(2)]
res += [mp.fsum(w[e] * (W[k][j] - F[i][j]) for e, (k, i) in enumerate(ctc) if k == q) for q, j in fwc] + [mp.fsum(w) - 1]
assert len(res) == 106; print('106 equations, max residual at the handoff root %s' % mp.nstr(max(abs(x) for x in res), 5))
R = mp.sqrt(z[26]); lo, hi = Fr(19431237143171902878, 10 ** 20), Fr(19431237143171902879, 10 ** 20)
assert mp.mpf(lo.numerator) / lo.denominator < R < mp.mpf(hi.numerator) / hi.denominator; print('R13 =', mp.nstr(R, 40), 'inside the bracket; handoff radius', C['radius'][:42])
txt = ''.join(open(f).read() for f in sorted(glob.glob('parts/C_*.lean')))
m = re.search(r'def mL[^\n]*:=\s*\[([^\]]*)\]', txt)
c = [Fr(v) for v in RC['center']]; mL = [int(v) for v in m.group(1).replace('\n', ' ').split(',')]
print('box centre: Lean entries', len(mL), 'max |Lean - handoff|', max(abs(float(Fr(a, 10 ** 40) - b)) for a, b in zip(mL, c)), 'handoff half-width', float(Fr(RC['halfwidth'])))
print('handoff root inside the Lean box:', all(abs(mp.mpf(a) / mp.mpf(10) ** 40 - v) <= mp.mpf(10) ** -35 for a, v in zip(mL, z)))
