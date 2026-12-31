-- Ported from Research/ExactOptimalityP16/leaf/parts/L3_step.lean by leaf/port_leaf.py, 2026-12-24.
/-!
# Far-field checker (p = 13): soundness of fixed points, midpoints and side witnesses

Adapted from `Research/ExactOptimalityP12/leaf/parts/L3_step.lean`, `L4_side.lean` (own code) to the natural-number
checker.  No `sorry`, no `admit`, no `axiom`, no `native_decide`.
-/

namespace P13.FF

/-- A fact holds: some point of the square lies in its box, in all its contact disks and in one of its alternatives. -/
def FcOK (C : ℕ → Pt) (ρ : ℝ) (f : Fc) : Prop :=
  ∃ P, P ∈ SQ ∧ InQ f.b P ∧ (∀ k ∈ f.cs, k < 13 ∧ sqd P (C k) ≤ ρ) ∧
    (f.al = [] ∨ ∃ k ∈ f.al, k < 13 ∧ sqd P (C k) ≤ ρ)

lemma default_ok (C : ℕ → Pt) (ρ : ℝ) : FcOK C ρ default := by
  refine ⟨(0, 0), ?_, ?_, ?_, Or.inl rfl⟩
  · exact ⟨le_rfl, SC_pos.le, le_rfl, SC_pos.le⟩
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [default, instInhabitedFc.default, instInhabitedQ4.default]
  · intro k hk
    exact absurd hk (by simp [default, instInhabitedFc.default])

lemma getF_ok {C : ℕ → Pt} {ρ : ℝ} {F : List Fc} (hF : ∀ f ∈ F, FcOK C ρ f) (q : ℕ) : FcOK C ρ (F.getD q default) := by
  by_cases h : q < F.length
  · rw [List.getD_eq_getElem _ _ h]
    exact hF _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ (not_lt.mp h)]
    exact default_ok C ρ

lemma mkF_ok {C : ℕ → Pt} {ρ : ℝ} {b : Q4} {cs al : List ℕ} (P : Pt) (hP : P ∈ SQ) (hb : InQ b P)
    (hc : ∀ k ∈ cs, k < 13 ∧ sqd P (C k) ≤ ρ) (ha : ∃ k ∈ al, k < 13 ∧ sqd P (C k) ≤ ρ) : FcOK C ρ (mkF b cs al) := by
  match al, ha with
  | [], ha => simp at ha
  | [a], ha =>
    refine ⟨P, hP, hb, ?_, Or.inl rfl⟩
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · simpa using ha
    · exact hc k hk
  | a :: a' :: l, ha => exact ⟨P, hP, hb, hc, Or.inr ha⟩

section
variable {B : List Q4} {C : ℕ → Pt} {ρ : ℝ}

/-- All boxes but those skipped by `sk` are listed by `rest`. -/
lemma rest_box (hB : BoxOK B C) {sk : ℕ → Bool} {m : ℕ} (hm : m < 13) (hs : sk m = false) :
    ∃ q ∈ rest sk 0 B, InQ q (C m) := by
  refine ⟨gB B m, ?_, hB.2 m hm⟩
  exact rest_sound (by rw [hB.1]; exact hm) (by rw [zero_add]; exact hs)

/-! ## Fixed points -/

theorem fix_own (hC : Cfg C ρ) (hB : BoxOK B C) {px py f : ℕ} (h : fixOK B px py f = true) :
    ((px : ℝ), (py : ℝ)) ∈ SQ ∧ f < 13 ∧ sqd ((px : ℝ), (py : ℝ)) (C f) ≤ ρ := by
  rw [fixOK, bif_and, bif_and] at h
  obtain ⟨h1, h2, h3⟩ := h
  have h1' : (px : ℝ) ≤ SC := by exact_mod_cast Nat.le_of_ble_eq_true h1
  have h2' : (py : ℝ) ≤ SC := by exact_mod_cast Nat.le_of_ble_eq_true h2
  have hP : ((px : ℝ), (py : ℝ)) ∈ SQ := ⟨Nat.cast_nonneg _, h1', Nat.cast_nonneg _, h2'⟩
  obtain ⟨k, hk, hd⟩ := hC.cov _ hP
  by_cases e : k = f
  · subst e; exact ⟨hP, hk, hd⟩
  · exfalso
    have hf := farBut_sound h3 k e (by rw [hB.1]; exact hk)
    have := far4_sound hf (P := ((px : ℝ), (py : ℝ))) ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩ (hB.2 k hk)
    linarith [hC.hi]

theorem fix_sound (hC : Cfg C ρ) (hB : BoxOK B C) {px py f : ℕ} (h : fixOK B px py f = true) :
    FcOK C ρ (fixF px py f) := by
  obtain ⟨h1, h2, h3⟩ := fix_own hC hB h
  refine ⟨_, h1, ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, ?_, Or.inl rfl⟩
  intro k hk
  rw [fixF, List.mem_singleton] at hk
  subst hk; exact ⟨h2, h3⟩

/-! ## Midpoints -/

lemma mid_cast (a b : ℕ) (x y : ℝ) (h1 : (a : ℝ) ≤ x) (h2 : (b : ℝ) ≤ y) : (((a + b) / 2 : ℕ) : ℝ) ≤ (x + y) / 2 := by
  have : (((a + b) / 2 : ℕ) : ℝ) ≤ ((a + b : ℕ) : ℝ) / 2 := by exact_mod_cast Nat.cast_div_le (α := ℝ) (m := a + b) (n := 2)
  push_cast at this
  linarith

lemma mid_cast' (a b : ℕ) (x y : ℝ) (h1 : x ≤ a) (h2 : y ≤ b) : (x + y) / 2 ≤ (((a + b) / 2 + 1 : ℕ) : ℝ) := by
  have h : a + b ≤ 2 * ((a + b) / 2 + 1) := by omega
  have h' : ((a + b : ℕ) : ℝ) ≤ ((2 * ((a + b) / 2 + 1) : ℕ) : ℝ) := by exact_mod_cast h
  rw [Nat.cast_mul, Nat.cast_add] at h'
  push_cast at h' ⊢
  linarith

lemma midB_sound (p q : Q4) (u v : Pt) (h1 : InQ p u) (h2 : InQ q v) :
    InQ (midB p q) ((u.1 + v.1) / 2, (u.2 + v.2) / 2) :=
  ⟨mid_cast _ _ _ _ h1.1 h2.1, mid_cast' _ _ _ _ h1.2.1 h2.2.1, mid_cast _ _ _ _ h1.2.2.1 h2.2.2.1,
    mid_cast' _ _ _ _ h1.2.2.2 h2.2.2.2⟩

theorem mid_sound (hC : Cfg C ρ) (hB : BoxOK B C) {i j : ℕ} (h : midOK B i j = true) : FcOK C ρ (midF B i j) := by
  rw [midOK, bif_and, bif_and] at h
  obtain ⟨hi, hj, h⟩ := h
  have hi : i < 13 := Nat.blt_eq.mp hi
  have hj : j < 13 := Nat.blt_eq.mp hj
  obtain ⟨a1, a2, a3, a4⟩ := hC.mem i hi
  obtain ⟨b1, b2, b3, b4⟩ := hC.mem j hj
  have hbox := midB_sound _ _ _ _ (hB.2 i hi) (hB.2 j hj)
  set M : Pt := (((C i).1 + (C j).1) / 2, ((C i).2 + (C j).2) / 2) with hM
  have hMQ : M ∈ SQ := ⟨by simp only [hM]; linarith, by simp only [hM]; linarith, by simp only [hM]; linarith,
    by simp only [hM]; linarith⟩
  have e1 : sqd M (C i) = ell (C i) (C j) / 4 := by simp only [hM, sqd, ell]; ring
  have e2 : sqd M (C j) = ell (C i) (C j) / 4 := by simp only [hM, sqd, ell]; ring
  have key : ell (C i) (C j) / 4 ≤ ρ := by
    obtain ⟨m, hm, hd⟩ := hC.cov M hMQ
    by_cases h1 : m = i
    · subst h1; rw [← e1]; exact hd
    · by_cases h2 : m = j
      · subst h2; rw [← e2]; exact hd
      · exfalso
        obtain ⟨q, hq, hqm⟩ := rest_box hB (sk := fun m => bif Nat.beq m i then true else Nat.beq m j) hm
          (by rw [bif_false]; exact ⟨beq_ne h1, beq_ne h2⟩)
        have := far4_sound (allFar_sound h q hq) hbox hqm
        linarith [hC.hi]
  refine ⟨M, hMQ, hbox, ?_, Or.inl rfl⟩
  intro k hk
  simp only [midF, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl
  · exact ⟨hi, by rw [e1]; exact key⟩
  · exact ⟨hj, by rw [e2]; exact key⟩

/-! ## Side witnesses -/

lemma near0_sound (T : Tr) : ∀ {l : List Q4}, ∀ q ∈ l, RRN ≤ (T.box q).y0 ∨ T.box q ∈ near0 T l
  | [], q, hq => absurd hq (by simp)
  | a :: l, q, hq => by
    rcases List.mem_cons.mp hq with rfl | hq'
    · cases e : Nat.ble RRN (T.box q).y0
      · right; simp [near0, e]
      · left; exact Nat.le_of_ble_eq_true e
    · rcases near0_sound T q hq' with h | h
      · exact Or.inl h
      · right
        rw [near0]
        cases Nat.ble RRN (T.box a).y0
        · exact List.mem_cons_of_mem _ h
        · exact h

lemma mxN_eq (a b : ℕ) : mxN a b = max a b := by
  unfold mxN
  cases e : Nat.ble a b
  · have : ¬ a ≤ b := fun h => by rw [Nat.ble_eq_true_of_le h] at e; exact absurd e (by simp)
    simp [max_eq_left (not_le.mp this).le]
  · simp [max_eq_right (Nat.le_of_ble_eq_true e)]

/-- Conclusion of the side run: the chord end lies in the output range and out of reach of `P m`. -/
lemma sidePc_sound {d : SideD} {K : Q4} {klo ρa ρb wmin wmax : ℕ} {l : List Q4}
    (h : sidePc d K klo ρa ρb wmin wmax l = true) {c : Pt} (hK : InQ K c) (hc0 : 0 ≤ c.2) {E t : ℝ}
    (htE : t ≤ E) (hkt : (klo : ℝ) ≤ t) (hcE : c.1 ≤ E) (hE : (E - c.1) ^ 2 = ρ - c.2 ^ 2)
    (hra : (ρa : ℝ) ≤ ρ) (hrb : ρ ≤ (ρb : ℝ)) :
    0 ≤ E ∧ E < SC ∧ (d.x0 : ℝ) ≤ E ∧ E ≤ (d.x1 : ℝ) ∧ ∀ q ∈ l, ∀ c', InQ q c' → ρ < sqd (E, 0) c' := by
  rw [sidePc, bif_and, bif_and, bif_or] at h
  obtain ⟨hw1, hw3, hrest⟩ := h
  obtain ⟨hx1, hx2, hy1, hy2⟩ := hK
  have hlo : c.1 + (wmin : ℝ) ≤ E := by
    rcases hw1 with h | h
    · have : wmin = 0 := Nat.eq_of_beq_eq_true h
      rw [this]; simpa using hcE
    · have h' : wmin ^ 2 + K.y1 ^ 2 ≤ ρa := Nat.le_of_ble_eq_true h
      have h' : (wmin : ℝ) ^ 2 + (K.y1 : ℝ) ^ 2 ≤ ρa := by exact_mod_cast h'
      have hcy2 : c.2 ^ 2 ≤ (K.y1 : ℝ) ^ 2 := pow_le_pow_left₀ hc0 hy2 2
      have : (wmin : ℝ) ^ 2 ≤ (E - c.1) ^ 2 := by rw [hE]; linarith
      have := abs_le_of_sq_le_sq' this (by linarith)
      linarith [this.2]
  have hhi : E ≤ c.1 + (wmax : ℝ) := by
    have h' : ρb ≤ wmax ^ 2 + K.y0 ^ 2 := Nat.le_of_ble_eq_true hw3
    have h' : (ρb : ℝ) ≤ (wmax : ℝ) ^ 2 + (K.y0 : ℝ) ^ 2 := by exact_mod_cast h'
    have hcy2 : (K.y0 : ℝ) ^ 2 ≤ c.2 ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hy1 2
    have : (E - c.1) ^ 2 ≤ (wmax : ℝ) ^ 2 := by rw [hE]; linarith
    have := abs_le_of_sq_le_sq' this (Nat.cast_nonneg _)
    linarith [this.2]
  have ha0 : ((mxN klo (K.x0 + wmin) : ℕ) : ℝ) ≤ E := by
    rw [mxN_eq]; push_cast
    exact max_le (by linarith) (by linarith)
  have ha1 : E ≤ ((K.x1 + wmax : ℕ) : ℝ) := by push_cast; linarith
  rw [bif_or] at hrest
  rcases hrest with hx | hrest
  · exfalso
    have hx : K.x1 + wmax < mxN klo (K.x0 + wmin) := Nat.blt_eq.mp hx
    have : ((K.x1 + wmax : ℕ) : ℝ) < ((mxN klo (K.x0 + wmin) : ℕ) : ℝ) := by exact_mod_cast hx
    linarith
  · rw [bif_and, bif_and, bif_and] at hrest
    obtain ⟨h1, h2, h3, h4⟩ := hrest
    have h1 : K.x1 + wmax < SC := Nat.blt_eq.mp h1
    have h1' : ((K.x1 + wmax : ℕ) : ℝ) < (SC : ℝ) := by exact_mod_cast h1
    have h2 : d.x0 ≤ mxN klo (K.x0 + wmin) := Nat.le_of_ble_eq_true h2
    have h2' : (d.x0 : ℝ) ≤ ((mxN klo (K.x0 + wmin) : ℕ) : ℝ) := by exact_mod_cast h2
    have h3 : K.x1 + wmax ≤ d.x1 := Nat.le_of_ble_eq_true h3
    have h3' : ((K.x1 + wmax : ℕ) : ℝ) ≤ (d.x1 : ℝ) := by exact_mod_cast h3
    refine ⟨le_trans (Nat.cast_nonneg _) ha0, by linarith, by linarith, by linarith, ?_⟩
    intro q hq c' hc'
    have := far4_sound (allFar_sound h4 q hq) (P := (E, 0)) ⟨ha0, ha1, by simp, by simp⟩ hc'
    linarith

lemma sideRun_sound {d : SideD} {K : Q4} {klo : ℕ} {l : List Q4} {c : Pt} (hK : InQ K c) (hc0 : 0 ≤ c.2) {E t : ℝ}
    (htE : t ≤ E) (hkt : (klo : ℝ) ≤ t) (hcE : c.1 ≤ E) (hE : (E - c.1) ^ 2 = ρ - c.2 ^ 2) (hT : ρ ≤ (T2N : ℝ)) :
    ∀ (ps : List (ℕ × ℕ × ℕ)) (ρa : ℕ), sideRun d K klo l ρa ps = true →
      ((ρa : ℝ) < ρ ∨ ((ρa : ℝ) ≤ ρ ∧ ρa < T2N)) →
      0 ≤ E ∧ E < SC ∧ (d.x0 : ℝ) ≤ E ∧ E ≤ (d.x1 : ℝ) ∧ ∀ q ∈ l, ∀ c', InQ q c' → ρ < sqd (E, 0) c'
  | [], ρa, h, ha => by
    exfalso
    have h : T2N ≤ ρa := Nat.le_of_ble_eq_true h
    have h' : (T2N : ℝ) ≤ ρa := by exact_mod_cast h
    rcases ha with ha | ⟨_, ha⟩
    · linarith
    · omega
  | p :: ps, ρa, h, ha => by
    rw [sideRun, bif_and] at h
    rcases le_or_gt ρ (p.1 : ℝ) with hp | hp
    · exact sidePc_sound h.1 hK hc0 htE hkt hcE hE (ha.elim (fun h => h.le) fun h => h.1) hp
    · exact sideRun_sound hK hc0 htE hkt hcE hE hT ps p.1 h.2 (Or.inl hp)

theorem side_sound (hC : Cfg C ρ) (hB : BoxOK B C) {F : List Fc} (hF : ∀ f ∈ F, FcOK C ρ f) {d : SideD}
    (h : sideOK B F d = true) : FcOK C ρ (sideF d) := by
  rw [sideOK, bif_and, bif_and] at h
  obtain ⟨hk, hy, h⟩ := h
  have hk := elemN_sound.mp hk
  have hy : (d.tr.box (F.getD d.qf default).b).y1 = 0 := Nat.eq_of_beq_eq_true hy
  obtain ⟨P0, hP0, hb0, hcs, -⟩ := getF_ok hF d.qf
  obtain ⟨hk16, hd0⟩ := hcs d.k hk
  set T := d.tr with hT
  have hb1 := T.box_sound _ _ hb0 hP0
  have hm1 := T.ap_mem P0 hP0
  have hs0 : (T.ap P0).2 = 0 := by
    have := hb1.2.2.2
    rw [hy, Nat.cast_zero] at this
    exact le_antisymm this hm1.2.2.1
  have hmk := T.ap_mem _ (hC.mem d.k hk16)
  have hboxk := T.box_sound _ _ (hB.2 d.k hk16) (hC.mem d.k hk16)
  have hd1 : sqd ((T.ap P0).1, 0) (T.ap (C d.k)) ≤ ρ := by
    rw [← hs0, Prod.mk.eta, T.sqd_ap]; exact hd0
  obtain ⟨E, htE, hcE, hE, hon, hex⟩ := chordS ρ (T.ap P0).1 (T.ap (C d.k)) hd1
  have hlo : ((RLN : ℝ) < ρ ∨ ((RLN : ℝ) ≤ ρ ∧ RLN < T2N)) := Or.inr ⟨hC.lo, by decide⟩
  obtain ⟨e0, e1, e2, e3, hfar⟩ := sideRun_sound hboxk hmk.2.2.1 htE hb1.1 hcE hE hC.hi d.ps RLN h hlo
  have hES : ((E, 0) : Pt) ∈ SQ := ⟨e0, e1.le, le_rfl, SC_pos.le⟩
  have hcm : ∃ m, m < 13 ∧ m = d.cm ∧ sqd (E, 0) (T.ap (C m)) ≤ ρ := by
    refine forcedS (C := fun m => T.ap (C m)) (T.cov hC.cov) (E, 0) (1, 0) (fun m => m = d.cm) ?_ ?_
    · filter_upwards [ev_unitS E 1 SC (e0.lt_or_eq.elim Or.inl fun h => Or.inr ⟨h.symm, zero_le_one⟩) e1] with ε a
      refine ⟨a.1, a.2, ?_, ?_⟩
      · simp [mv]
      · simp [mv]
    · intro m hm hne
      by_cases hmk : m = d.k
      · subst hmk; exact hex
      · apply far_of_lt
        obtain ⟨q, hq, hqm⟩ := rest_box hB (sk := fun m => bif Nat.beq m d.k then true else Nat.beq m d.cm) hm
          (by rw [bif_false]; exact ⟨beq_ne hmk, beq_ne hne⟩)
        have hqb := T.box_sound q (C m) hqm (hC.mem m hm)
        rcases near0_sound T q hq with hr | hr
        · have hr' : (RRN : ℝ) ≤ (T.ap (C m)).2 := le_trans (by exact_mod_cast hr) hqb.2.2.1
          have h1 : (T2N : ℝ) < (RRN : ℝ) ^ 2 := by norm_num [T2N, RRN]
          have h2 : (RRN : ℝ) ^ 2 ≤ (T.ap (C m)).2 ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hr' 2
          have h3 : (T.ap (C m)).2 ^ 2 ≤ sqd (E, 0) (T.ap (C m)) := by
            unfold sqd; simp only; nlinarith [sq_nonneg (E - (T.ap (C m)).1)]
          linarith [hC.hi]
        · exact hfar _ hr _ hqb
  obtain ⟨m, hm16, rfl, hdm⟩ := hcm
  have back : ∀ m, sqd (T.inv (E, 0)) (C m) = sqd (E, 0) (T.ap (C m)) := by
    intro m
    rw [← T.sqd_ap, T.ap_inv]
  refine ⟨T.inv (E, 0), T.inv_mem _ hES, ?_, ?_, Or.inl rfl⟩
  · exact T.ibox_sound ⟨d.x0, d.x1, 0, 0⟩ (E, 0) ⟨e2, e3, by simp, by simp⟩ hES
  · intro k hk'
    simp only [sideF, List.mem_cons, List.not_mem_nil, or_false] at hk'
    rcases hk' with rfl | rfl
    · exact ⟨hk16, by rw [back]; exact hon.le⟩
    · exact ⟨hm16, by rw [back]; exact hdm⟩

end

end P13.FF
