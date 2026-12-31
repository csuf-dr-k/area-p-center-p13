#!/usr/bin/env python3
"""Write parts/A_defs.lean (statement-critical definitions; reviewed line by line against handoff docs/01, docs/02 and
data/candidate.json).  The generic definitions are the text of generators/defs_generic.lean.in; the incidence tables are
printed from data/candidate.json.  Adapted for this repository (2026-12-31): the original read the same text from an
earlier file of the authors, whose hash is kept in the header below."""
import json, os, re, hashlib
import sysdef as S
HERE = os.path.dirname(os.path.abspath(__file__)); R = os.path.join(HERE, '..', '..')
D = S.load('candidate.json'); reps = D['representatives']; E = [(c['witness'], c['center']) for c in D['contacts']]
def wrap(items, ind='    '):
    out, line = [], ''
    for k, s in enumerate(items):
        s += ',' if k + 1 < len(items) else ''
        if len(line) + len(s) + 1 > 104: out.append(line); line = ''
        line += (' ' if line else '') + s
    return ('\n' + ind).join(out + [line])
off = S.U0; wz, fwc = [], []
for k, v in enumerate(reps):
    q = []
    for j in range(2):
        if j in v['free_axes']: q.append('z %d' % off); off += 1; fwc.append('(%d, %d)' % (k, j))
        else: q.append('%d' % int(float(v['point'][j])))
    wz.append('(%s)' % ', '.join(q))
cz = ['(z %d, z %d)' % (2 * i, 2 * i + 1) for i in range(13)]
gen = open(os.path.join(HERE, 'defs_generic.lean.in')).read()
assert '16' not in gen
gen = gen.replace('/-- Coordinate `j` of a point', '/-- Coordinate `j` of a point')
s = '''/-!
# p = 13: exact optimality of the thirteen-disk covering of the unit square — definitions

`Pt`, `sqd`, `Q`, `Cover`, `Feas`, `rho`, `sqd_nonneg`, `crd` are verbatim copies from
`Research/ExactOptimalityP16/parts/A_defs.lean` (sha256 %s…; the conventions of p = 9 … 12).

The candidate system `sysR` is the 106-variable system of the handoff (`docs/02`), written directly from its
description (journal entry SPEC_READY): unknowns `z 0 … z 25` (centers `F0 … F12`, x then y), `z 26 = t = R²`,
`z 27 … z 54` (free witness coordinates), `z 55 … z 105` (contact weights).  No symmetry is imposed.
The incidence data `ctc` (contacts) and `fwc` (free witness coordinates) are copied from the handoff file
`data/candidate.json`.  Written by `generators/gen_defs.py`.

No `sorry`, no `admit`, no `axiom`, no `native_decide`.
-/

namespace P13

''' % 'c09728cb16c637fe' + gen + '''/-- The thirteen centers of `z`: `F i = (z (2i), z (2i+1))`. -/
def cz (z : Fin 106 → ℝ) : Fin 13 → Pt :=
  ![''' + wrap(cz) + ''']

/-- The 23 witnesses `W0 … W22`: fixed coordinates `0`/`1`, free coordinates `z 27 … z 54` in witness order,
first coordinate before second. -/
def wz (z : Fin 106 → ℝ) : Fin 23 → Pt :=
  ![''' + wrap(wz) + ''']

/-- The 51 contacts `(witness, center)`, in the handoff contact order. -/
def ctc : Fin 51 → Fin 23 × Fin 13 :=
  ![''' + wrap(['(%d, %d)' % e for e in E]) + ''']

/-- The 28 free witness coordinates `(witness, axis)`, in the order of the unknowns `z 27 … z 54`. -/
def fwc : Fin 28 → Fin 23 × Fin 2 :=
  ![''' + wrap(fwc) + ''']

/-- The weight of contact `e` is the unknown `z (55 + e)`. -/
def wgt (z : Fin 106 → ℝ) (e : Fin 51) : ℝ := z ⟨55 + e.val, by omega⟩

/-- Contact equation `‖F_i - W_k‖² - t` for contact `e = (k, i)`. -/
def eqC (z : Fin 106 → ℝ) (e : Fin 51) : ℝ := sqd (cz z (ctc e).2) (wz z (ctc e).1) - z 26

/-- Force balance at center `i`, coordinate `j`: the sum over contacts `(k, i)` of `w (F_i[j] - W_k[j])`. -/
def eqF (z : Fin 106 → ℝ) (i : Fin 13) (j : Fin 2) : ℝ :=
  ∑ e : Fin 51, if (ctc e).2 = i then
    wgt z e * (crd (cz z (ctc e).2) j - crd (wz z (ctc e).1) j) else 0

/-- Force balance at the free coordinate `f = (k, j)` of witness `k`: the sum over contacts `(k, i)`
of `w (W_k[j] - F_i[j])`. -/
def eqW (z : Fin 106 → ℝ) (f : Fin 28) : ℝ :=
  ∑ e : Fin 51, if (ctc e).1 = (fwc f).1 then
    wgt z e * (crd (wz z (fwc f).1) (fwc f).2 - crd (cz z (ctc e).2) (fwc f).2) else 0

/-- Normalization `∑ w = 1`. -/
def eqN (z : Fin 106 → ℝ) : ℝ := (∑ e : Fin 51, wgt z e) - 1

/-- The 106 equations, in the handoff order: 51 contact equations, 26 center equations (center `i`, coordinate `j` at
index `51 + 2 i + j`), 28 witness equations, normalization. -/
def sysR (z : Fin 106 → ℝ) (n : Fin 106) : ℝ :=
  if h : n.val < 51 then eqC z ⟨n.val, h⟩
  else if h2 : n.val < 77 then eqF z ⟨(n.val - 51) / 2, by omega⟩ ⟨(n.val - 51) % 2, by omega⟩
  else if h3 : n.val < 105 then eqW z ⟨n.val - 77, by omega⟩
  else eqN z

end P13
'''
open(os.path.join(HERE, '..', 'parts', 'A_defs.lean'), 'w').write(s); print('wrote parts/A_defs.lean', len(s))
