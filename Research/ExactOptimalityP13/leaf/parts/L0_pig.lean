-- Ported from Research/ExactOptimalityP16/leaf/parts/L0_pig.lean by leaf/port_leaf.py, 2026-12-24.
/-!
# Far-field checker (p = 13): pigeonhole radius bound

Fourteen points of `Q`, pairwise at squared distance at least `12173121 / 10^8`, so a covering of `Q` by thirteen closed
disks of radius `r` has two of them in one disk and `r² ≥ 12173121 / (4 · 10^8)` (`r ≥ 0.17445`).  The points were found
numerically (`discovery/pig14.py`) and rounded to multiples of `1/10000`; the Lean statement does not depend on how.

Adapted from `Research/ExactOptimalityP12/leaf/parts/L0_pig.lean` (own code, p = 12: thirteen points, twelve disks); the
separation is checked over `ℕ` here.

No `sorry`, no `admit`, no `axiom`, no `native_decide`.
-/

namespace P13

/-- The fourteen test points, times `10000`. -/
def pigN : Fin 14 → ℕ × ℕ :=
  ![(10000, 6511), (8256, 0), (3022, 3022), (4766, 0), (6511, 6511), (6511, 3022), (0, 8256), (10000, 3022), (10000, 10000), (0, 4767), (6511, 10000), (1199, 35), (3022, 6511), (3022, 10000)]

noncomputable def pigP (k : Fin 14) : Pt := (((pigN k).1 : ℝ) / 10000, ((pigN k).2 : ℝ) / 10000)

theorem pigN_le : ∀ k, (pigN k).1 ≤ 10000 ∧ (pigN k).2 ≤ 10000 := by decide

theorem pigN_sep : ∀ a b : Fin 14, a ≠ b →
    (12173121 : ℤ) ≤ ((pigN a).1 - (pigN b).1 : ℤ) ^ 2 + ((pigN a).2 - (pigN b).2 : ℤ) ^ 2 := by decide +kernel

lemma pigP_mem (k : Fin 14) : pigP k ∈ Q := by
  obtain ⟨h1, h2⟩ := pigN_le k
  have h1' : ((pigN k).1 : ℝ) ≤ 10000 := by exact_mod_cast h1
  have h2' : ((pigN k).2 : ℝ) ≤ 10000 := by exact_mod_cast h2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [pigP]
  · positivity
  · rw [div_le_one (by norm_num)]; exact h1'
  · positivity
  · rw [div_le_one (by norm_num)]; exact h2'

lemma pigP_sep (a b : Fin 14) (h : a ≠ b) : (12173121 : ℝ) / 100000000 ≤ sqd (pigP a) (pigP b) := by
  have e := pigN_sep a b h
  have e' : (12173121 : ℝ) ≤ (((pigN a).1 : ℝ) - (pigN b).1) ^ 2 + (((pigN a).2 : ℝ) - (pigN b).2) ^ 2 := by
    exact_mod_cast e
  have : sqd (pigP a) (pigP b) =
      ((((pigN a).1 : ℝ) - (pigN b).1) ^ 2 + (((pigN a).2 : ℝ) - (pigN b).2) ^ 2) / 100000000 := by
    unfold sqd pigP; ring
  rw [this]
  exact div_le_div_of_nonneg_right e' (by norm_num)

/-- **Pigeonhole radius bound.** -/
theorem pigeon_r (F : Fin 13 → Pt) (r : ℝ) (h : Cover Q F r) : (12173121 : ℝ) / 400000000 ≤ r ^ 2 := by
  choose f hf using fun k : Fin 14 => h.2 (pigP k) (pigP_mem k)
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have h1 := hf a
  have h2 := hf b
  rw [he] at h1
  have h3 := same_disk (pigP a) (pigP b) (F (f b)) (r ^ 2) h1 h2
  have h4 := pigP_sep a b hab
  linarith

end P13
