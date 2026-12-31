-- Ported from Research/ExactOptimalityP16/leaf/parts/L4_tip.lean by leaf/port_leaf.py, 2026-12-24.
/-!
# Far-field checker (p = 13): soundness of the lens-tip step

One induction over the bisection tree (`runT_sound`) proves for every pair of centers in the cell that they are distinct,
that the tip lies in the region `R`, and that no disk of the list reaches it.

No `sorry`, no `admit`, no `axiom`, no `native_decide`.
-/

namespace P13.FF

/-- `m (d - b)` from below. -/
lemma prod_lo {m u : ℝ} {ml mh p n : ℕ} (hm0 : 0 ≤ m) (h1 : (ml : ℝ) ≤ m) (h2 : m ≤ mh) (hu : (p : ℝ) - n ≤ u) :
    (ml : ℝ) * ((p - n : ℕ) : ℝ) - mh * ((n - p : ℕ) : ℝ) ≤ m * u := by
  rcases le_total n p with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, mul_zero, sub_zero, Nat.cast_sub h]
    have h' : (0 : ℝ) ≤ (p : ℝ) - n := sub_nonneg.mpr (by exact_mod_cast h)
    calc (ml : ℝ) * ((p : ℝ) - n) ≤ m * ((p : ℝ) - n) := mul_le_mul_of_nonneg_right h1 h'
      _ ≤ m * u := mul_le_mul_of_nonneg_left hu hm0
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, mul_zero, zero_sub, Nat.cast_sub h]
    have h' : (0 : ℝ) ≤ (n : ℝ) - p := sub_nonneg.mpr (by exact_mod_cast h)
    have e1 : m * ((n : ℝ) - p) ≤ mh * ((n : ℝ) - p) := mul_le_mul_of_nonneg_right h2 h'
    have e2 : m * ((p : ℝ) - n) ≤ m * u := mul_le_mul_of_nonneg_left hu hm0
    linarith

lemma shr_le {X s : ℕ} {x : ℝ} (h : s = 0 ∨ (s : ℝ) ≤ 131072 * x) (e : X = Nat.shiftRight s 17) :
    X = 0 ∨ (X : ℝ) ≤ x := by
  have hX : X = s / 131072 := by rw [e]; exact Nat.shiftRight_eq_div_pow s 17
  rcases h with rfl | h
  · left; rw [hX]
  · right
    have h1 : X * 131072 ≤ s := by rw [hX]; exact Nat.div_mul_le_self s 131072
    have h2 : (X : ℝ) * 131072 ≤ s := by exact_mod_cast h1
    linarith

lemma le_shr {X s : ℕ} {x : ℝ} (h : 131072 * x ≤ s) (e : X = Nat.succ (Nat.shiftRight s 17)) : x ≤ (X : ℝ) := by
  have hX : X = s / 131072 + 1 := by rw [e]; congr 1; exact Nat.shiftRight_eq_div_pow s 17
  have h1 : s < X * 131072 := by rw [hX]; omega
  have h2 : (s : ℝ) < (X : ℝ) * 131072 := by exact_mod_cast h1
  linarith

lemma sub_or {a b : ℕ} {x : ℝ} (h : (a : ℝ) - b ≤ x) : a - b = 0 ∨ ((a - b : ℕ) : ℝ) ≤ x := by
  rcases le_total b a with h' | h'
  · right; rw [Nat.cast_sub h']; exact h
  · left; exact Nat.sub_eq_zero_of_le h'

/-- The cell of a tip step. -/
structure Cell (a0 a1 b0 b1 c0 c1 d0 d1 : ℕ) (p q : Pt) : Prop where
  a0 : (a0 : ℝ) ≤ p.1
  a1 : p.1 ≤ a1
  b0 : (b0 : ℝ) ≤ p.2
  b1 : p.2 ≤ b1
  c0 : (c0 : ℝ) ≤ q.1
  c1 : q.1 ≤ c1
  d0 : (d0 : ℝ) ≤ q.2
  d1 : q.2 ≤ d1

section
variable {a0 a1 b0 b1 c0 c1 d0 d1 : ℕ} {p q : Pt}

/-- Enclosure of the tip. -/
lemma tip_box (h : Cell a0 a1 b0 b1 c0 c1 d0 d1 p q) {ml mh : ℕ} {μ : ℝ} (h0 : 0 ≤ μ) (h1 : (ml : ℝ) ≤ 65536 * μ)
    (h2 : 65536 * μ ≤ mh) :
    InW (tX0 a0 b1 c0 d0 ml mh) (tX1 a1 b0 c1 d1 ml mh) (tY0 a0 b0 c1 d0 ml mh) (tY1 a1 b1 c0 d1 ml mh)
      (tipL μ p q) := by
  obtain ⟨ha0, ha1, hb0, hb1, hc0, hc1, hd0, hd1⟩ := h
  have hm : 0 ≤ 65536 * μ := by positivity
  refine ⟨shr_le ?_ rfl, le_shr ?_ rfl, shr_le ?_ rfl, le_shr ?_ rfl⟩
  · apply sub_or
    have := prod_lo hm h1 h2 (show (d0 : ℝ) - b1 ≤ q.2 - p.2 by linarith)
    simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, tipL]
    push_cast at this ⊢
    linarith
  · have := prod_lo hm h1 h2 (show (b0 : ℝ) - d1 ≤ p.2 - q.2 by linarith)
    refine le_trans ?_ (sub_cast_ge _ _)
    simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, tipL]
    push_cast at this ⊢
    linarith
  · apply sub_or
    have := prod_lo hm h1 h2 (show (a0 : ℝ) - c1 ≤ p.1 - q.1 by linarith)
    simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, tipL]
    push_cast at this ⊢
    linarith
  · have := prod_lo hm h1 h2 (show (c0 : ℝ) - a1 ≤ q.1 - p.1 by linarith)
    refine le_trans ?_ (sub_cast_ge _ _)
    simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, tipL]
    push_cast at this ⊢
    linarith

lemma l2lo_le (h : Cell a0 a1 b0 b1 c0 c1 d0 d1 p q) : ((l2lo a0 a1 b0 b1 c0 c1 d0 d1 : ℕ) : ℝ) ≤ ell p q := by
  obtain ⟨ha0, ha1, hb0, hb1, hc0, hc1, hd0, hd1⟩ := h
  have g1 := gap_sq c0 c1 a0 a1 q.1 p.1 (Or.inr hc0) hc1 ha0 ha1
  have g2 := gap_sq d0 d1 b0 b1 q.2 p.2 (Or.inr hd0) hd1 hb0 hb1
  have e : ((l2lo a0 a1 b0 b1 c0 c1 d0 d1 : ℕ) : ℝ) =
      (((c0 - a1) + (a0 - c1) : ℕ) : ℝ) ^ 2 + (((d0 - b1) + (b0 - d1) : ℕ) : ℝ) ^ 2 := by
    simp only [l2lo, Nat.add_eq, Nat.pow_eq, Nat.sub_eq]
    push_cast; ring
  rw [e]; unfold ell; linarith

lemma sq_two (u v : ℝ) (m n : ℕ) (h1 : u - v ≤ m) (h2 : v - u ≤ n) : (u - v) ^ 2 ≤ (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  rcases le_total v u with h | h
  · nlinarith
  · nlinarith

lemma le_l2hi (h : Cell a0 a1 b0 b1 c0 c1 d0 d1 p q) : ell p q ≤ ((l2hi a0 a1 b0 b1 c0 c1 d0 d1 : ℕ) : ℝ) := by
  obtain ⟨ha0, ha1, hb0, hb1, hc0, hc1, hd0, hd1⟩ := h
  have g1 := sq_two q.1 p.1 (c1 - a0) (a1 - c0) (le_trans (by linarith) (sub_cast_ge _ _))
    (le_trans (by linarith) (sub_cast_ge _ _))
  have g2 := sq_two q.2 p.2 (d1 - b0) (b1 - d0) (le_trans (by linarith) (sub_cast_ge _ _))
    (le_trans (by linarith) (sub_cast_ge _ _))
  have e : ((l2hi a0 a1 b0 b1 c0 c1 d0 d1 : ℕ) : ℝ) = (((c1 - a0 : ℕ) : ℝ) ^ 2 + ((a1 - c0 : ℕ) : ℝ) ^ 2) +
      (((d1 - b0 : ℕ) : ℝ) ^ 2 + ((b1 - d0 : ℕ) : ℝ) ^ 2) := by
    simp only [l2hi, Nat.add_eq, Nat.pow_eq, Nat.sub_eq]
    push_cast; ring
  rw [e]; unfold ell; linarith

lemma muOK_sound (h : Cell a0 a1 b0 b1 c0 c1 d0 d1 p q) {ρa ρb ml mh : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (hra : (ρa : ℝ) ≤ ρ)
    (hrb : ρ ≤ ρb) (hu : muOK a0 a1 b0 b1 c0 c1 d0 d1 ρa ρb ml mh = true) :
    0 < ell p q ∧ ∀ μ : ℝ, 0 ≤ μ → μ ^ 2 * ell p q = ρ - ell p q / 4 →
      (ml : ℝ) ≤ 65536 * μ ∧ 65536 * μ ≤ mh := by
  rw [muOK, bif_and, bif_or] at hu
  obtain ⟨u1, u2⟩ := hu
  have u1 : 17179869184 * ρb ≤ l2lo a0 a1 b0 b1 c0 c1 d0 d1 * (4294967296 + 4 * mh ^ 2) := Nat.le_of_ble_eq_true u1
  have u1' : (17179869184 : ℝ) * ρb ≤ (l2lo a0 a1 b0 b1 c0 c1 d0 d1 : ℝ) * (4294967296 + 4 * (mh : ℝ) ^ 2) := by
    exact_mod_cast u1
  have k1 := l2lo_le h
  have k2 := le_l2hi h
  have hpos : (0 : ℝ) < 4294967296 + 4 * (mh : ℝ) ^ 2 := by positivity
  have k3 : (17179869184 : ℝ) * ρ ≤ ell p q * (4294967296 + 4 * (mh : ℝ) ^ 2) := by
    have := mul_le_mul_of_nonneg_right k1 hpos.le
    linarith
  have hl : 0 < ell p q := by
    by_contra hn
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hn) hpos.le
    linarith
  refine ⟨hl, fun μ h0 hμ => ?_⟩
  have key : ell p q * (4294967296 + 4 * (65536 * μ) ^ 2) = 17179869184 * ρ := by linear_combination 17179869184 * hμ
  constructor
  · rcases u2 with u2 | u2
    · have : ml = 0 := Nat.eq_of_beq_eq_true u2
      rw [this, Nat.cast_zero]; positivity
    · have u2 : l2hi a0 a1 b0 b1 c0 c1 d0 d1 * (4294967296 + 4 * ml ^ 2) ≤ 17179869184 * ρa := Nat.le_of_ble_eq_true u2
      have u2' : (l2hi a0 a1 b0 b1 c0 c1 d0 d1 : ℝ) * (4294967296 + 4 * (ml : ℝ) ^ 2) ≤ 17179869184 * ρa := by
        exact_mod_cast u2
      have hpl : (0 : ℝ) < 4294967296 + 4 * (ml : ℝ) ^ 2 := by positivity
      have k4 : ell p q * (4294967296 + 4 * (ml : ℝ) ^ 2) ≤ ell p q * (4294967296 + 4 * (65536 * μ) ^ 2) := by
        have := mul_le_mul_of_nonneg_right k2 hpl.le
        linarith
      have k5 := le_of_mul_le_mul_left k4 hl
      exact le_of_sq_le_sq (by linarith) (by positivity)
  · have k4 : ell p q * (4294967296 + 4 * (65536 * μ) ^ 2) ≤ ell p q * (4294967296 + 4 * (mh : ℝ) ^ 2) := by linarith
    have k5 := le_of_mul_le_mul_left k4 hl
    exact le_of_sq_le_sq (by linarith) (Nat.cast_nonneg _)

end

/-- What a tip step proves for a pair of centers. -/
def TipC (R : Q4) (ρ : ℝ) (ms : List Q4) (p q : Pt) : Prop :=
  0 < ell p q ∧ ∀ μ : ℝ, 0 ≤ μ → μ ^ 2 * ell p q = ρ - ell p q / 4 →
    InQ R (tipL μ p q) ∧ ∀ m ∈ ms, ∀ c, InQ m c → ρ < sqd (tipL μ p q) c

theorem runT_sound {R : Q4} (hR1 : 1 ≤ R.x0) (hR2 : 1 ≤ R.y0) {ρ : ℝ} (hρ : 0 < ρ) {p q : Pt} (hl : ell p q ≤ 4 * ρ) :
    ∀ (t : TT) (a0 a1 b0 b1 c0 c1 d0 d1 ρa ρb : ℕ) (ms : List Q4), runT R t a0 a1 b0 b1 c0 c1 d0 d1 ρa ρb ms = true →
      Cell a0 a1 b0 b1 c0 c1 d0 d1 p q → (ρa : ℝ) ≤ ρ → ρ ≤ ρb → TipC R ρ ms p q := by
  intro t
  induction t with
  | xx =>
    intro a0 a1 b0 b1 c0 c1 d0 d1 ρa ρb ms h hc hra hrb
    exfalso
    have h : 4 * ρb < l2lo a0 a1 b0 b1 c0 c1 d0 d1 := Nat.blt_eq.mp h
    have h' : (4 : ℝ) * ρb < (l2lo a0 a1 b0 b1 c0 c1 d0 d1 : ℝ) := by exact_mod_cast h
    linarith [l2lo_le hc]
  | lf ml mh =>
    intro a0 a1 b0 b1 c0 c1 d0 d1 ρa ρb ms h hc hra hrb
    rw [runT, bif_and, bif_and, bif_and, bif_and, bif_and] at h
    obtain ⟨hu, h1, h2, h3, h4, hf⟩ := h
    obtain ⟨hl0, hμ⟩ := muOK_sound hc hρ hra hrb hu
    refine ⟨hl0, fun μ m0 m1 => ?_⟩
    obtain ⟨g1, g2⟩ := hμ μ m0 m1
    have hb := tip_box hc m0 g1 g2
    have h1 := Nat.le_of_ble_eq_true h1
    have h2 := Nat.le_of_ble_eq_true h2
    have h3 := Nat.le_of_ble_eq_true h3
    have h4 := Nat.le_of_ble_eq_true h4
    refine ⟨⟨?_, le_trans hb.2.1 (by exact_mod_cast h2), ?_, le_trans hb.2.2.2 (by exact_mod_cast h4)⟩, ?_⟩
    · rcases hb.1 with e | e
      · omega
      · exact le_trans (by exact_mod_cast h1) e
    · rcases hb.2.2.1 with e | e
      · omega
      · exact le_trans (by exact_mod_cast h3) e
    · intro m hm c hmc
      exact lt_of_le_of_lt hrb (far4_soundW (allFar_sound hf m hm) hb hmc)
  | ev ml mh t ih =>
    intro a0 a1 b0 b1 c0 c1 d0 d1 ρa ρb ms h hc hra hrb
    rw [runT, bif_and] at h
    obtain ⟨hu, h⟩ := h
    obtain ⟨hl0, hμ⟩ := muOK_sound hc hρ hra hrb hu
    obtain ⟨-, ih'⟩ := ih _ _ _ _ _ _ _ _ _ _ _ h hc hra hrb
    refine ⟨hl0, fun μ m0 m1 => ?_⟩
    obtain ⟨g1, g2⟩ := hμ μ m0 m1
    have hb := tip_box hc m0 g1 g2
    obtain ⟨i1, i2⟩ := ih' μ m0 m1
    refine ⟨i1, fun m hm c hmc => ?_⟩
    rcases sift_sound (X0 := tX0 a0 b1 c0 d0 ml mh) (X1 := tX1 a1 b0 c1 d1 ml mh) (Y0 := tY0 a0 b0 c1 d0 ml mh)
        (Y1 := tY1 a1 b1 c0 d1 ml mh) (ρ := ρb) m hm with e | e
    · exact lt_of_le_of_lt hrb (far4_soundW e hb hmc)
    · exact i2 m e c hmc
  | sp k l r ihl ihr =>
    intro a0 a1 b0 b1 c0 c1 d0 d1 ρa ρb ms h hc hra hrb
    obtain ⟨ha0, ha1, hb0, hb1, hc0, hc1, hd0, hd1⟩ := hc
    match k, h with
    | 0, h =>
      rw [runT, bif_and] at h
      rcases le_total p.1 ((mdN a0 a1 : ℕ) : ℝ) with e | e
      · exact ihl _ _ _ _ _ _ _ _ _ _ _ h.1 ⟨ha0, e, hb0, hb1, hc0, hc1, hd0, hd1⟩ hra hrb
      · exact ihr _ _ _ _ _ _ _ _ _ _ _ h.2 ⟨e, ha1, hb0, hb1, hc0, hc1, hd0, hd1⟩ hra hrb
    | 1, h =>
      rw [runT, bif_and] at h
      rcases le_total p.2 ((mdN b0 b1 : ℕ) : ℝ) with e | e
      · exact ihl _ _ _ _ _ _ _ _ _ _ _ h.1 ⟨ha0, ha1, hb0, e, hc0, hc1, hd0, hd1⟩ hra hrb
      · exact ihr _ _ _ _ _ _ _ _ _ _ _ h.2 ⟨ha0, ha1, e, hb1, hc0, hc1, hd0, hd1⟩ hra hrb
    | 2, h =>
      rw [runT, bif_and] at h
      rcases le_total q.1 ((mdN c0 c1 : ℕ) : ℝ) with e | e
      · exact ihl _ _ _ _ _ _ _ _ _ _ _ h.1 ⟨ha0, ha1, hb0, hb1, hc0, e, hd0, hd1⟩ hra hrb
      · exact ihr _ _ _ _ _ _ _ _ _ _ _ h.2 ⟨ha0, ha1, hb0, hb1, e, hc1, hd0, hd1⟩ hra hrb
    | 3, h =>
      rw [runT, bif_and] at h
      rcases le_total q.2 ((mdN d0 d1 : ℕ) : ℝ) with e | e
      · exact ihl _ _ _ _ _ _ _ _ _ _ _ h.1 ⟨ha0, ha1, hb0, hb1, hc0, hc1, hd0, e⟩ hra hrb
      · exact ihr _ _ _ _ _ _ _ _ _ _ _ h.2 ⟨ha0, ha1, hb0, hb1, hc0, hc1, e, hd1⟩ hra hrb
    | n + 4, h =>
      rw [runT] at h
      · rw [bif_and] at h
        rcases le_total ρ ((mdN ρa ρb : ℕ) : ℝ) with e | e
        · exact ihl _ _ _ _ _ _ _ _ _ _ _ h.1 ⟨ha0, ha1, hb0, hb1, hc0, hc1, hd0, hd1⟩ hra e
        · exact ihr _ _ _ _ _ _ _ _ _ _ _ h.2 ⟨ha0, ha1, hb0, hb1, hc0, hc1, hd0, hd1⟩ e hrb
      all_goals omega

theorem tip_sound {B : List Q4} {C : ℕ → Pt} {ρ : ℝ} (hC : Cfg C ρ) (hB : BoxOK B C) {F : List Fc}
    (hF : ∀ f ∈ F, FcOK C ρ f) {d : TipD} (h : tipOK B F d = true) : FcOK C ρ (tipF d) := by
  rw [tipOK, bif_and, bif_and, bif_and, bif_and, bif_and, bif_and] at h
  obtain ⟨hi, hj, r1, r2, r3, r4, h⟩ := h
  obtain ⟨P0, -, -, hcs, -⟩ := getF_ok hF d.qm
  obtain ⟨hi16, hdi⟩ := hcs d.i (elemN_sound.mp hi)
  obtain ⟨hj16, hdj⟩ := hcs d.j (elemN_sound.mp hj)
  have r1 : 1 ≤ d.R.x0 := Nat.le_of_ble_eq_true r1
  have r2 : d.R.x1 < SC := Nat.blt_eq.mp r2
  have r3 : 1 ≤ d.R.y0 := Nat.le_of_ble_eq_true r3
  have r4 : d.R.y1 < SC := Nat.blt_eq.mp r4
  have hρ : 0 < ρ := lt_of_lt_of_le (by norm_num [RLN]) hC.lo
  have hl : ell (C d.i) (C d.j) ≤ 4 * ρ := by
    have := same_disk (C d.i) (C d.j) P0 ρ (by rw [show sqd (C d.i) P0 = sqd P0 (C d.i) by unfold sqd; ring]; exact hdi)
      (by rw [show sqd (C d.j) P0 = sqd P0 (C d.j) by unfold sqd; ring]; exact hdj)
    rw [show ell (C d.i) (C d.j) = sqd (C d.i) (C d.j) by unfold sqd ell; ring]
    exact this
  obtain ⟨i1, i2, i3, i4⟩ := hB.2 d.i hi16
  obtain ⟨j1, j2, j3, j4⟩ := hB.2 d.j hj16
  obtain ⟨hl0, hT⟩ := runT_sound r1 r3 hρ hl d.t _ _ _ _ _ _ _ _ _ _ _ h ⟨i1, i2, i3, i4, j1, j2, j3, j4⟩ hC.lo hC.hi
  obtain ⟨μ, m0, m1, on1, on2, ex1, ex2⟩ := lensS ρ (C d.i) (C d.j) hl0 hl
  obtain ⟨hR, hfar⟩ := hT μ m0 m1
  have r1' : (1 : ℝ) ≤ d.R.x0 := by exact_mod_cast r1
  have r2' : (d.R.x1 : ℝ) < SC := by exact_mod_cast r2
  have r3' : (1 : ℝ) ≤ d.R.y0 := by exact_mod_cast r3
  have r4' : (d.R.y1 : ℝ) < SC := by exact_mod_cast r4
  have hin : 0 < (tipL μ (C d.i) (C d.j)).1 ∧ (tipL μ (C d.i) (C d.j)).1 < SC ∧
      0 < (tipL μ (C d.i) (C d.j)).2 ∧ (tipL μ (C d.i) (C d.j)).2 < SC :=
    ⟨by linarith [hR.1], by linarith [hR.2.1], by linarith [hR.2.2.1], by linarith [hR.2.2.2]⟩
  obtain ⟨a, ha16, ha, hda⟩ := tipS hC.cov d.i d.j d.al _ _ hin ex1 ex2 (by
    intro m hm hmi hmj hmA
    obtain ⟨q, hq, hqm⟩ := rest_box hB (sk := fun m => bif Nat.beq m d.i then true else
      bif Nat.beq m d.j then true else elemN m d.al) hm (by
        rw [bif_false, bif_false]
        refine ⟨beq_ne hmi, beq_ne hmj, ?_⟩
        cases e : elemN m d.al
        · rfl
        · exact absurd (elemN_sound.mp e) hmA)
    exact hfar q hq _ hqm)
  refine mkF_ok (tipL μ (C d.i) (C d.j)) ⟨hin.1.le, hin.2.1.le, hin.2.2.1.le, hin.2.2.2.le⟩ hR ?_ ⟨a, ha, ha16, hda⟩
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl
  · exact ⟨hi16, on1.le⟩
  · exact ⟨hj16, on2.le⟩

end P13.FF
