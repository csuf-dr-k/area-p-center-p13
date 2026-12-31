-- Ported from Research/ExactOptimalityP16/parts/C_cand.lean by generators/port_local.py, 2026-12-24. Digits of the p = 13 root (handoff data/root_certificate.json).
/-!
# Claim C0 for the handoff system, the candidate root and the radius `R13`
-/

namespace P13

/-- **Claim C0.** The handoff system (`sysR`, 106 equations) has exactly one solution in the box `Bx`. -/
theorem C0 : ∃! z : Fin 106 → ℝ, z ∈ Bx ∧ sysR z = 0 := by
  simp only [sysR_eq]
  exact C0sys

/-- The candidate root, its squared radius `t*` and the radius `R13 = √t*`. -/
noncomputable def zs : Fin 106 → ℝ := Classical.choose C0.exists
noncomputable def tStar : ℝ := zs 26
noncomputable def R13 : ℝ := Real.sqrt tStar

lemma zs_spec : zs ∈ Bx ∧ sysR zs = 0 := Classical.choose_spec C0.exists

lemma zs_bounds (i : Fin 106) : mR i - 1 / 10 ^ 35 ≤ zs i ∧ zs i ≤ mR i + 1 / 10 ^ 35 :=
  (mem_Bx_iff zs).1 zs_spec.1 i

lemma mR_val (i : Fin 106) : mR i = (mL.getD i 0 : ℝ) / 10 ^ 40 := rfl

lemma tStar_bounds : (377572976914183373629341400496619544996 / 10 ^ 40 : ℝ) - 1 / 10 ^ 35 ≤ tStar ∧
    tStar ≤ (377572976914183373629341400496619544996 / 10 ^ 40 : ℝ) + 1 / 10 ^ 35 := by
  have h := zs_bounds 26
  have hg : mL.getD 26 0 = 377572976914183373629341400496619544996 := rfl
  have hm : mR 26 = (377572976914183373629341400496619544996 / 10 ^ 40 : ℝ) := by
    show ((mL.getD 26 0 : ℤ) : ℝ) / 10 ^ 40 = _
    rw [hg]; norm_num
  rw [hm] at h
  exact h

lemma tStar_pos : 0 < tStar := by
  have h := tStar_bounds.1
  have : (0 : ℝ) < (377572976914183373629341400496619544996 / 10 ^ 40 : ℝ) - 1 / 10 ^ 35 := by
    norm_num
  linarith

/-- The radius is positive. -/
lemma R13_pos : 0 < R13 := Real.sqrt_pos.2 tStar_pos

lemma R13_sq : R13 ^ 2 = tStar := Real.sq_sqrt tStar_pos.le

/-- Rational bracket of the radius (20 decimals). -/
theorem R13_bracket : (19431237143171902878 / 10 ^ 20 : ℝ) < R13 ∧ R13 < 19431237143171902879 / 10 ^ 20 := by
  have ht := tStar_bounds
  have hlo : ((19431237143171902878 / 10 ^ 20 : ℝ)) ^ 2 < tStar := by
    refine lt_of_lt_of_le ?_ ht.1; norm_num
  have hhi : tStar < ((19431237143171902879 / 10 ^ 20 : ℝ)) ^ 2 := by
    refine lt_of_le_of_lt ht.2 ?_; norm_num
  constructor
  · rw [show (19431237143171902878 / 10 ^ 20 : ℝ) = Real.sqrt ((19431237143171902878 / 10 ^ 20 : ℝ) ^ 2) by
      rw [Real.sqrt_sq]; positivity]
    exact Real.sqrt_lt_sqrt (by positivity) hlo
  · rw [show (19431237143171902879 / 10 ^ 20 : ℝ) = Real.sqrt ((19431237143171902879 / 10 ^ 20 : ℝ) ^ 2) by
      rw [Real.sqrt_sq]; positivity]
    exact Real.sqrt_lt_sqrt tStar_pos.le hhi

end P13
