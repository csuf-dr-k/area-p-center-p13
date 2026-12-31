-- Ported from Research/ExactOptimalityP16/leaf/parts/L5_dual.lean by leaf/port_leaf.py, 2026-12-24.
/-!
# Far-field checker (p = 13): soundness of the dual certificate

For a witness `P` in the disk of `C k` and a reference difference `a`,
`ρ ≥ |P - C k|² ≥ 2 a·(P - C k) - |a|²`.  The weighted sum over all contacts is linear in the witnesses and centers and is
bounded below on their boxes; `dualRun` checks that this bound exceeds `ρ Σ μ`.

No `sorry`, no `admit`, no `axiom`, no `native_decide`.
-/

namespace P13.FF

/-- The linear form of a weight sum. -/
def frm (v : D3) (p : Pt) : ℝ := ((v.x : ℝ) - 262144 * v.m) * p.1 + ((v.y : ℝ) - 262144 * v.m) * p.2

lemma frm_add (w : Wt) (v : D3) (p : Pt) :
    frm (v.add w) p = frm v p + w.μ * (((w.x : ℝ) - 262144) * p.1 + ((w.y : ℝ) - 262144) * p.2) := by
  simp only [frm, D3.add, Nat.add_eq, Nat.mul_eq]; push_cast; ring

/-- One contact. -/
lemma contact (w : Wt) (P c : Pt) {ρ : ℝ} (h : sqd P c ≤ ρ) (hT : ρ ≤ (T2N : ℝ)) :
    32 * (w.μ * (((w.x : ℝ) - 262144) * P.1 + ((w.y : ℝ) - 262144) * P.2)) -
        32 * (w.μ * (((w.x : ℝ) - 262144) * c.1 + ((w.y : ℝ) - 262144) * c.2)) +
        134217728 * (w.μ * w.x + w.μ * w.y) ≤
      41370527744000 * w.μ + 256 * (w.μ * ((w.x : ℝ) ^ 2 + (w.y : ℝ) ^ 2)) := by
  have hμ : (0 : ℝ) ≤ w.μ := Nat.cast_nonneg _
  have h1 : sqd P c ≤ 6186155655168 := by
    have : (T2N : ℝ) = 6186155655168 := by norm_num [T2N]
    linarith
  have h2 : 32 * (((w.x : ℝ) - 262144) * (P.1 - c.1) + ((w.y : ℝ) - 262144) * (P.2 - c.2)) -
      256 * (((w.x : ℝ) - 262144) ^ 2 + ((w.y : ℝ) - 262144) ^ 2) ≤ 6186155655168 := by
    unfold sqd at h1
    nlinarith [sq_nonneg (P.1 - c.1 - 16 * ((w.x : ℝ) - 262144)), sq_nonneg (P.2 - c.2 - 16 * ((w.y : ℝ) - 262144))]
  have h3 := mul_le_mul_of_nonneg_left h2 hμ
  nlinarith [h3]

/-- The disk sums, evaluated at the centers from index `j` on. -/
def dl (C : ℕ → Pt) : List D3 → ℕ → ℝ
  | [], _ => 0
  | a :: l, j => frm a (C j) + dl C l (j + 1)

lemma addAt_len (w : Wt) : ∀ (k : ℕ) (l : List D3), (addAt w k l).length = l.length
  | _, [] => by cases ‹ℕ› <;> rfl
  | 0, _ :: _ => rfl
  | k + 1, _ :: l => by simp [addAt, addAt_len w k l]

lemma dl_addAt (C : ℕ → Pt) (w : Wt) : ∀ (k : ℕ) (l : List D3) (j : ℕ), k < l.length →
    dl C (addAt w k l) j = dl C l j + w.μ * (((w.x : ℝ) - 262144) * (C (j + k)).1 + ((w.y : ℝ) - 262144) * (C (j + k)).2)
  | _, [], _, h => absurd h (by simp)
  | 0, a :: l, j, _ => by simp only [addAt, dl, frm_add, Nat.add_zero]; ring
  | k + 1, a :: l, j, h => by
    simp only [addAt, dl]
    rw [dl_addAt C w k l (j + 1) (by simpa using h), show j + 1 + k = j + (k + 1) by ring]
    ring

/-- Entries with zero weight are zero. -/
def Z0 (l : List D3) : Prop := ∀ a ∈ l, a.m = 0 → a.x = 0 ∧ a.y = 0

lemma Z0_addAt (w : Wt) : ∀ (k : ℕ) (l : List D3), Z0 l → Z0 (addAt w k l)
  | _, [], h => by cases ‹ℕ› <;> exact h
  | 0, a :: l, h => by
    intro b hb hm
    rcases List.mem_cons.mp hb with rfl | hb
    · have hm : w.μ + a.m = 0 := hm
      obtain ⟨h1, h2⟩ := h a List.mem_cons_self (by omega)
      have h3 : w.μ = 0 := by omega
      simp [D3.add, h1, h2, h3]
    · exact h b (List.mem_cons_of_mem _ hb) hm
  | k + 1, a :: l, h => by
    intro b hb hm
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h _ List.mem_cons_self hm
    · exact Z0_addAt w k l (fun c hc => h c (List.mem_cons_of_mem _ hc)) b hb hm

/-- One witness: the sums over its contacts. -/
lemma wit_sum {C : ℕ → Pt} {ρ : ℝ} (hT : ρ ≤ (T2N : ℝ)) (P : Pt) : ∀ (cs : List ℕ) (ws : List Wt) (a : List D3) (v : D3)
    (s : ℕ), (∀ k ∈ cs, k < 13 ∧ sqd P (C k) ≤ ρ) → a.length = 13 → Z0 a →
      (addAll cs ws a).length = 13 ∧ Z0 (addAll cs ws a) ∧
      32 * (frm (sumV cs ws v) P - frm v P) - 32 * (dl C (addAll cs ws a) 0 - dl C a 0) +
        134217728 * ((((sumV cs ws v).x : ℝ) + (sumV cs ws v).y) - (v.x + v.y)) ≤
      41370527744000 * (((sumV cs ws v).m : ℝ) - v.m) + 256 * ((sumS cs ws s : ℝ) - s)
  | [], ws, a, v, s, _, ha, hz => by
    refine ⟨ha, hz, ?_⟩
    simp only [addAll, sumV, sumS]; linarith
  | k :: cs, [], a, v, s, _, ha, hz => by
    refine ⟨ha, hz, ?_⟩
    simp only [addAll, sumV, sumS]; linarith
  | k :: cs, w :: ws, a, v, s, hc, ha, hz => by
    obtain ⟨hk, hd⟩ := hc k List.mem_cons_self
    obtain ⟨i1, i2, i3⟩ := wit_sum hT P cs ws (addAt w k a) (v.add w)
      (Nat.add (Nat.mul w.μ (Nat.add (Nat.pow w.x 2) (Nat.pow w.y 2))) s)
      (fun m hm => hc m (List.mem_cons_of_mem _ hm)) (by rw [addAt_len]; exact ha) (Z0_addAt w k a hz)
    refine ⟨i1, i2, ?_⟩
    have c1 := contact w P (C k) hd hT
    rw [dl_addAt C w k a 0 (by rw [ha]; exact hk), frm_add, zero_add] at i3
    simp only [addAll, sumV, sumS]
    have e1 : (((v.add w).x : ℕ) : ℝ) = w.μ * w.x + v.x := by simp [D3.add]
    have e2 : (((v.add w).y : ℕ) : ℝ) = w.μ * w.y + v.y := by simp [D3.add]
    have e3 : (((v.add w).m : ℕ) : ℝ) = w.μ + v.m := by simp [D3.add]
    have e4 : ((Nat.add (Nat.mul w.μ (Nat.add (Nat.pow w.x 2) (Nat.pow w.y 2))) s : ℕ) : ℝ) =
        w.μ * ((w.x : ℝ) ^ 2 + (w.y : ℝ) ^ 2) + s := by
      simp only [Nat.add_eq, Nat.mul_eq, Nat.pow_eq]; push_cast; ring
    rw [e1, e2, e3, e4] at i3
    linarith

/-- `(X - c)⁺ x0 - (c - X)⁺ x1 ≤ (X - c) x`. -/
lemma lin1 (X c x0 x1 : ℕ) (x : ℝ) (h0 : (x0 : ℝ) ≤ x) (h1 : x ≤ x1) :
    ((X - c : ℕ) : ℝ) * x0 - ((c - X : ℕ) : ℝ) * x1 ≤ ((X : ℝ) - c) * x := by
  rcases le_total c X with h | h
  · have h' : (0 : ℝ) ≤ (X : ℝ) - c := sub_nonneg.mpr (by exact_mod_cast h)
    rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_mul, sub_zero, Nat.cast_sub h]
    exact mul_le_mul_of_nonneg_left h0 h'
  · have h' : (0 : ℝ) ≤ (c : ℝ) - X := sub_nonneg.mpr (by exact_mod_cast h)
    rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_mul, zero_sub, Nat.cast_sub h]
    have := mul_le_mul_of_nonneg_left h1 h'
    linarith

lemma lin_sound (v : D3) (b : Q4) (p : Pt) (h : InQ b p) : ((linP v b : ℕ) : ℝ) - (linN v b : ℕ) ≤ frm v p := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e1 := lin1 v.x (262144 * v.m) b.x0 b.x1 p.1 h1 h2
  have e2 := lin1 v.y (262144 * v.m) b.y0 b.y1 p.2 h3 h4
  simp only [linP, linN, frm, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  push_cast at e1 e2 ⊢
  linarith

lemma lin_sound' (v : D3) (b : Q4) (p : Pt) (h : InQ b p) : ((linP' v b : ℕ) : ℝ) - (linN' v b : ℕ) ≤ -frm v p := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e1 := lin1 (262144 * v.m) v.x b.x0 b.x1 p.1 h1 h2
  have e2 := lin1 (262144 * v.m) v.y b.y0 b.y1 p.2 h3 h4
  simp only [linP', linN', frm, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  push_cast at e1 e2 ⊢
  linarith

lemma dsk_sound (C : ℕ → Pt) : ∀ (a : List D3) (B : List Q4) (j : ℕ), a.length = B.length → Z0 a →
    (∀ k, k < B.length → InQ (B.getD k default) (C (j + k))) →
    ((dskP a B : ℕ) : ℝ) - (dskN a B : ℕ) ≤ -dl C a j
  | [], [], _, _, _, _ => by simp [dskP, dskN, dl]
  | [], _ :: _, _, h, _, _ => absurd h (by simp)
  | _ :: _, [], _, h, _, _ => absurd h (by simp)
  | a :: l, b :: B, j, h, hz, hB => by
    have ih := dsk_sound C l B (j + 1) (by simpa using h) (fun c hc => hz c (List.mem_cons_of_mem _ hc)) (by
      intro k hk
      have := hB (k + 1) (by simpa using hk)
      rw [show j + 1 + k = j + (k + 1) by ring]
      simpa using this)
    have h0 : InQ b (C j) := by simpa using hB 0 (by simp)
    rw [dskP, dskN, dl]
    cases e : Nat.beq a.m 0
    · have := lin_sound' a b (C j) h0
      simp only [Bool.cond_false, Nat.add_eq]
      push_cast
      linarith
    · have hm : a.m = 0 := Nat.eq_of_beq_eq_true e
      obtain ⟨h1, h2⟩ := hz a List.mem_cons_self hm
      have : frm a (C j) = 0 := by simp [frm, h1, h2, hm]
      simp only [Bool.cond_true]
      rw [this]; linarith

theorem dualRun_sound {B : List Q4} {C : ℕ → Pt} {ρ : ℝ} (hC : Cfg C ρ) (hB : BoxOK B C) :
    ∀ (F : List Fc) (W : List (List Wt)) (a : List D3) (P N M V S : ℕ), (∀ f ∈ F, FcOK C ρ f) → a.length = 13 → Z0 a →
      32 * ((P : ℝ) - N) - 32 * dl C a 0 + 134217728 * V ≤ 41370527744000 * M + 256 * S →
      dualRun B F W a P N M V S = true → False := by
  have fin : ∀ (a : List D3) (P N M V S : ℕ), a.length = 13 → Z0 a →
      32 * ((P : ℝ) - N) - 32 * dl C a 0 + 134217728 * V ≤ 41370527744000 * M + 256 * S →
      Nat.blt (Nat.add (Nat.add (Nat.mul 41370527744000 M) (Nat.mul 256 S)) (Nat.mul 32 (Nat.add N (dskN a B))))
      (Nat.add (Nat.mul 32 (Nat.add P (dskP a B))) (Nat.mul 134217728 V)) = true → False := by
    intro a P N M V S ha hz hI h
    have h : 41370527744000 * M + 256 * S + 32 * (N + dskN a B) < 32 * (P + dskP a B) + 134217728 * V := Nat.blt_eq.mp h
    have h' : (41370527744000 : ℝ) * M + 256 * S + 32 * (N + dskN a B) < 32 * (P + dskP a B) + 134217728 * V := by
      exact_mod_cast h
    have := dsk_sound C a B 0 (by rw [ha, hB.1]) hz (by
      intro k hk
      rw [zero_add]
      exact hB.2 k (by rw [← hB.1]; exact hk))
    linarith
  intro F
  induction F with
  | nil =>
    intro W a P N M V S _ ha hz hI h
    rw [dualRun] at h
    · exact fin a P N M V S ha hz hI h
    · intros; simp_all
  | cons f F ih =>
    intro W a P N M V S hF ha hz hI h
    have hF' : ∀ g ∈ F, FcOK C ρ g := fun g hg => hF g (List.mem_cons_of_mem _ hg)
    cases W with
    | nil =>
      rw [dualRun] at h
      · exact fin a P N M V S ha hz hI h
      · intros; simp_all
    | cons w W =>
      cases w with
      | nil =>
        rw [dualRun] at h
        exact ih W a P N M V S hF' ha hz hI h
      | cons w0 w =>
        rw [dualRun] at h
        obtain ⟨p, -, hb, hc, -⟩ := hF f List.mem_cons_self
        obtain ⟨i1, i2, i3⟩ := wit_sum (C := C) hC.hi p f.cs (w0 :: w) a ⟨0, 0, 0⟩ S hc ha hz
        have hl := lin_sound (sumV f.cs (w0 :: w) ⟨0, 0, 0⟩) f.b p hb
        refine ih W _ _ _ _ _ _ hF' i1 i2 ?_ h
        have e0 : frm ⟨0, 0, 0⟩ p = 0 := by simp [frm]
        rw [e0] at i3
        simp only [Nat.add_eq]
        push_cast at i3 ⊢
        linarith

theorem dual_sound {B : List Q4} {C : ℕ → Pt} {ρ : ℝ} (hC : Cfg C ρ) (hB : BoxOK B C) {F : List Fc}
    (hF : ∀ f ∈ F, FcOK C ρ f) {W : List (List Wt)} (h : dualRun B F W zero13 0 0 0 0 0 = true) : False := by
  refine dualRun_sound hC hB F W zero13 0 0 0 0 0 hF rfl ?_ ?_ h
  · intro a ha _
    simp only [zero13, List.mem_cons, List.not_mem_nil, or_false, or_self] at ha
    subst ha; exact ⟨rfl, rfl⟩
  · simp [zero13, dl, frm]

end P13.FF
