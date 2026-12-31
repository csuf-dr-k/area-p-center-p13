/-!
# p = 13: exact optimality of the thirteen-disk covering of the unit square — definitions

`Pt`, `sqd`, `Q`, `Cover`, `Feas`, `rho`, `sqd_nonneg`, `crd` are verbatim copies from
`Research/ExactOptimalityP16/parts/A_defs.lean` (sha256 c09728cb16c637fe…; the conventions of p = 9 … 12).

The candidate system `sysR` is the 106-variable system of the handoff (`docs/02`), written directly from its
description (journal entry SPEC_READY): unknowns `z 0 … z 25` (centers `F0 … F12`, x then y), `z 26 = t = R²`,
`z 27 … z 54` (free witness coordinates), `z 55 … z 105` (contact weights).  No symmetry is imposed.
The incidence data `ctc` (contacts) and `fwc` (free witness coordinates) are copied from the handoff file
`data/candidate.json`.  Written by `generators/gen_defs.py`.

No `sorry`, no `admit`, no `axiom`, no `native_decide`.
-/

namespace P13

open Set Filter Topology

/-- Points of the plane. -/
abbrev Pt := ℝ × ℝ

/-- Squared Euclidean distance. -/
def sqd (u v : Pt) : ℝ := (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2

/-- The closed unit square `[0,1]²`. -/
def Q : Set Pt := {x | 0 ≤ x.1 ∧ x.1 ≤ 1 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1}

/-- `F` covers `S` with closed disks of radius `r`. -/
def Cover {p : ℕ} (S : Set Pt) (F : Fin p → Pt) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ v ∈ S, ∃ i, sqd v (F i) ≤ r ^ 2

/-- Feasible radii, centers constrained to `Q`. -/
def Feas (p : ℕ) (S : Set Pt) : Set ℝ :=
  {r | ∃ F : Fin p → Pt, (∀ i, F i ∈ Q) ∧ Cover S F r}

/-- The p-center radius of `S` (centers in `Q`). -/
noncomputable def rho (p : ℕ) (S : Set Pt) : ℝ := sInf (Feas p S)

lemma sqd_nonneg (u v : Pt) : 0 ≤ sqd u v := by unfold sqd; positivity

/-! ## The candidate system (handoff `docs/02`) -/

/-- Coordinate `j` of a point (`j = 0`: first coordinate, `j = 1`: second). -/
def crd (p : Pt) (j : Fin 2) : ℝ := if j = 0 then p.1 else p.2

/-- The thirteen centers of `z`: `F i = (z (2i), z (2i+1))`. -/
def cz (z : Fin 106 → ℝ) : Fin 13 → Pt :=
  ![(z 0, z 1), (z 2, z 3), (z 4, z 5), (z 6, z 7), (z 8, z 9), (z 10, z 11), (z 12, z 13), (z 14, z 15),
    (z 16, z 17), (z 18, z 19), (z 20, z 21), (z 22, z 23), (z 24, z 25)]

/-- The 23 witnesses `W0 … W22`: fixed coordinates `0`/`1`, free coordinates `z 27 … z 54` in witness order,
first coordinate before second. -/
def wz (z : Fin 106 → ℝ) : Fin 23 → Pt :=
  ![(0, 0), (0, z 27), (0, z 28), (0, z 29), (0, 1), (z 30, z 31), (z 32, 1), (z 33, 0), (z 34, z 35),
    (z 36, z 37), (z 38, z 39), (z 40, z 41), (z 42, 0), (z 43, z 44), (z 45, 1), (z 46, z 47),
    (z 48, z 49), (z 50, z 51), (1, 0), (1, z 52), (1, z 53), (1, z 54), (1, 1)]

/-- The 51 contacts `(witness, center)`, in the handoff contact order. -/
def ctc : Fin 51 → Fin 23 × Fin 13 :=
  ![(0, 10), (1, 6), (1, 10), (2, 3), (2, 6), (3, 0), (3, 3), (4, 0), (5, 6), (5, 7), (5, 10), (6, 0),
    (6, 1), (7, 10), (7, 11), (8, 7), (8, 10), (8, 11), (9, 3), (9, 4), (9, 7), (10, 1), (10, 3), (10, 4),
    (11, 7), (11, 8), (11, 11), (12, 11), (12, 12), (13, 1), (13, 2), (13, 4), (14, 1), (14, 2), (15, 8),
    (15, 11), (15, 12), (16, 4), (16, 5), (16, 8), (17, 5), (17, 8), (17, 9), (18, 12), (19, 9), (19, 12),
    (20, 5), (20, 9), (21, 2), (21, 5), (22, 2)]

/-- The 28 free witness coordinates `(witness, axis)`, in the order of the unknowns `z 27 … z 54`. -/
def fwc : Fin 28 → Fin 23 × Fin 2 :=
  ![(1, 1), (2, 1), (3, 1), (5, 0), (5, 1), (6, 0), (7, 0), (8, 0), (8, 1), (9, 0), (9, 1), (10, 0),
    (10, 1), (11, 0), (11, 1), (12, 0), (13, 0), (13, 1), (14, 0), (15, 0), (15, 1), (16, 0), (16, 1),
    (17, 0), (17, 1), (19, 1), (20, 1), (21, 1)]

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
