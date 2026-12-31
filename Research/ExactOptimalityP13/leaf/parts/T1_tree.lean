-- Ported from Research/ExactOptimalityP16/leaf/parts/T1_tree.lean by leaf/port_leaf.py, 2026-12-24.
/-!
# Far-field tree (p = 13): soundness of contractions, terminal tests and the tree checker

`runN_sound`: if every box of `L` is excluded up to acceptance boxes and `runN A L t B = true`, then so is `B`.

No `sorry`, no `admit`, no `axiom`, no `native_decide`.
-/

namespace P13.FF

/-! ## Contractions -/

lemma conOK_sound {q : Q4} {px py j v : ℕ} (h : conOK q px py j v = true) {c : Pt} (hq : InQ q c)
    (hd : sqd ((px : ℝ), (py : ℝ)) c ≤ (T2N : ℝ)) : InQ (setS q j v) c := by
  obtain ⟨h1, h2, h3, h4⟩ := hq
  have gx := gap_sq px px q.x0 q.x1 px c.1 (Or.inr le_rfl) le_rfl h1 h2
  have gy := gap_sq py py q.y0 q.y1 py c.2 (Or.inr le_rfl) le_rfl h3 h4
  unfold sqd at hd
  simp only at hd
  match j, h with
  | 0, h =>
    rw [conOK, bif_and] at h
    obtain ⟨e1, e2⟩ := h
    have e1 : v ≤ px := Nat.le_of_ble_eq_true e1
    have e2 : T2N ≤ (px - v) ^ 2 + ((py - q.y1) + (q.y0 - py)) ^ 2 := Nat.le_of_ble_eq_true e2
    have e2' : (T2N : ℝ) ≤ ((px - v : ℕ) : ℝ) ^ 2 + (((py - q.y1) + (q.y0 - py) : ℕ) : ℝ) ^ 2 := by exact_mod_cast e2
    rw [Nat.cast_sub e1] at e2'
    have e1' : (v : ℝ) ≤ px := by exact_mod_cast e1
    refine ⟨?_, h2, h3, h4⟩
    show (v : ℝ) ≤ c.1
    by_contra hn
    have hn := not_le.mp hn
    have : ((px : ℝ) - v) ^ 2 < ((px : ℝ) - c.1) ^ 2 := pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
    linarith
  | 1, h =>
    rw [conOK, bif_and] at h
    obtain ⟨e1, e2⟩ := h
    have e1 : px ≤ v := Nat.le_of_ble_eq_true e1
    have e2 : T2N ≤ (v - px) ^ 2 + ((py - q.y1) + (q.y0 - py)) ^ 2 := Nat.le_of_ble_eq_true e2
    have e2' : (T2N : ℝ) ≤ ((v - px : ℕ) : ℝ) ^ 2 + (((py - q.y1) + (q.y0 - py) : ℕ) : ℝ) ^ 2 := by exact_mod_cast e2
    rw [Nat.cast_sub e1] at e2'
    have e1' : (px : ℝ) ≤ v := by exact_mod_cast e1
    refine ⟨h1, ?_, h3, h4⟩
    show c.1 ≤ (v : ℝ)
    by_contra hn
    have hn := not_le.mp hn
    have : ((v : ℝ) - px) ^ 2 < (c.1 - (px : ℝ)) ^ 2 := pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
    have e : (c.1 - (px : ℝ)) ^ 2 = ((px : ℝ) - c.1) ^ 2 := by ring
    linarith
  | 2, h =>
    rw [conOK, bif_and] at h
    obtain ⟨e1, e2⟩ := h
    have e1 : v ≤ py := Nat.le_of_ble_eq_true e1
    have e2 : T2N ≤ (py - v) ^ 2 + ((px - q.x1) + (q.x0 - px)) ^ 2 := Nat.le_of_ble_eq_true e2
    have e2' : (T2N : ℝ) ≤ ((py - v : ℕ) : ℝ) ^ 2 + (((px - q.x1) + (q.x0 - px) : ℕ) : ℝ) ^ 2 := by exact_mod_cast e2
    rw [Nat.cast_sub e1] at e2'
    have e1' : (v : ℝ) ≤ py := by exact_mod_cast e1
    refine ⟨h1, h2, ?_, h4⟩
    show (v : ℝ) ≤ c.2
    by_contra hn
    have hn := not_le.mp hn
    have : ((py : ℝ) - v) ^ 2 < ((py : ℝ) - c.2) ^ 2 := pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
    linarith
  | n + 3, h =>
    rw [conOK] at h
    · rw [bif_and] at h
      obtain ⟨e1, e2⟩ := h
      have e1 : py ≤ v := Nat.le_of_ble_eq_true e1
      have e2 : T2N ≤ (v - py) ^ 2 + ((px - q.x1) + (q.x0 - px)) ^ 2 := Nat.le_of_ble_eq_true e2
      have e2' : (T2N : ℝ) ≤ ((v - py : ℕ) : ℝ) ^ 2 + (((px - q.x1) + (q.x0 - px) : ℕ) : ℝ) ^ 2 := by exact_mod_cast e2
      rw [Nat.cast_sub e1] at e2'
      have e1' : (py : ℝ) ≤ v := by exact_mod_cast e1
      refine ⟨h1, h2, h3, ?_⟩
      show c.2 ≤ (v : ℝ)
      by_contra hn
      have hn := not_le.mp hn
      have : ((v : ℝ) - py) ^ 2 < (c.2 - (py : ℝ)) ^ 2 := pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
      have e : (c.2 - (py : ℝ)) ^ 2 = ((py : ℝ) - c.2) ^ 2 := by ring
      linarith
    all_goals omega

lemma setB_len (q : Q4) : ∀ (k : ℕ) (l : List Q4), (setB q k l).length = l.length
  | _, [] => by cases ‹ℕ› <;> rfl
  | 0, _ :: _ => rfl
  | k + 1, _ :: l => by simp [setB, setB_len q k l]

lemma gB_setB (q : Q4) : ∀ (k : ℕ) (l : List Q4) (m : ℕ), m < l.length →
    gB (setB q k l) m = if m = k then q else gB l m
  | _, [], _, h => absurd h (by simp)
  | 0, a :: l, 0, _ => by simp [setB, gB]
  | 0, a :: l, m + 1, _ => by simp [setB, gB]
  | k + 1, a :: l, 0, _ => by simp [setB, gB]
  | k + 1, a :: l, m + 1, h => by
    have := gB_setB q k l m (by simpa using h)
    simpa [setB, gB] using this

lemma setB_ok {B : List Q4} {C : ℕ → Pt} (hB : BoxOK B C) {q : Q4} {k : ℕ} (h : k < 13 → InQ q (C k)) :
    BoxOK (setB q k B) C := by
  refine ⟨by rw [setB_len]; exact hB.1, fun m hm => ?_⟩
  rw [gB_setB q k B m (by rw [hB.1]; exact hm)]
  split_ifs with e
  · subst e; exact h hm
  · exact hB.2 m hm

lemma runC_sound {px py : ℕ} {k : Q4 → Bool} {c : Pt} (hd : sqd ((px : ℝ), (py : ℝ)) c ≤ (T2N : ℝ)) :
    ∀ (cs : List (ℕ × ℕ)) (q : Q4), runC px py k cs q = true → InQ q c → ∃ q', k q' = true ∧ InQ q' c
  | [], q, h, hq => ⟨q, h, hq⟩
  | a :: cs, q, h, hq => by
    rw [runC, bif_and] at h
    exact runC_sound hd cs _ h.2 (conOK_sound h.1 hq hd)

lemma Gp_sound {g : Gp} {k : List Q4 → Bool} {B : List Q4} {C : ℕ → Pt} {ρ : ℝ} (hC : Cfg C ρ) (hB : BoxOK B C)
    (h : g.run k B = true) : ∃ B', k B' = true ∧ BoxOK B' C := by
  obtain ⟨an, f, px, py, cs⟩ := g
  cases an
  · simp only [Gp.run] at h
    rw [bif_and] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨-, hf, hd⟩ := fix_own hC hB h1
    obtain ⟨q', e1, e2⟩ := runC_sound (hd.trans hC.hi) cs _ h2 (hB.2 f hf)
    exact ⟨_, e1, setB_ok hB fun _ => e2⟩
  · simp only [Gp.run] at h
    rw [bif_and] at h
    obtain ⟨h1, h2⟩ := h
    have hf : f < 12 := Nat.blt_eq.mp h1
    obtain ⟨q', e1, e2⟩ := runC_sound ((hC.anc f hf).trans hC.hi) cs _ h2 (hB.2 f (by omega))
    exact ⟨_, e1, setB_ok hB fun _ => e2⟩

lemma runG_sound {k : List Q4 → Bool} {C : ℕ → Pt} {ρ : ℝ} (hC : Cfg C ρ) : ∀ (gs : List Gp) (B : List Q4),
    runG k gs B = true → BoxOK B C → ∃ B', k B' = true ∧ BoxOK B' C
  | [], B, h, hB => ⟨B, h, hB⟩
  | g :: gs, B, h, hB => by
    rw [runG] at h
    obtain ⟨B1, h1, hB1⟩ := Gp_sound hC hB h
    exact runG_sound hC gs B1 h1 hB1

/-! ## Terminal tests -/

/-- Every covering in the box lies in one of the acceptance boxes `A`. -/
def Good (A : List (List Q4)) (B : List Q4) : Prop :=
  ∀ (C : ℕ → Pt) (ρ : ℝ), Cfg C ρ → BoxOK B C → ∃ Z ∈ A, BoxOK Z C

lemma leQ_sound {a b : Q4} (h : leQ a b = true) {c : Pt} (hc : InQ a c) : InQ b c := by
  rw [leQ, bif_and, bif_and, bif_and] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h1 := Nat.le_of_ble_eq_true h1
  have h2 := Nat.le_of_ble_eq_true h2
  have h3 := Nat.le_of_ble_eq_true h3
  have h4 := Nat.le_of_ble_eq_true h4
  exact ⟨le_trans (by exact_mod_cast h1) hc.1, le_trans hc.2.1 (by exact_mod_cast h2),
    le_trans (by exact_mod_cast h3) hc.2.2.1, le_trans hc.2.2.2 (by exact_mod_cast h4)⟩

lemma leB_sound : ∀ {A B : List Q4}, leB A B = true → A.length = B.length ∧
    ∀ k, k < A.length → leQ (gB A k) (gB B k) = true
  | [], [], _ => ⟨rfl, fun k hk => absurd hk (by simp)⟩
  | [], _ :: _, h => absurd h (by simp [leB])
  | _ :: _, [], h => absurd h (by simp [leB])
  | a :: A, b :: B, h => by
    rw [leB, bif_and] at h
    obtain ⟨i1, i2⟩ := leB_sound h.2
    refine ⟨by simp [i1], fun k hk => ?_⟩
    cases k with
    | zero => simpa [gB] using h.1
    | succ n => simpa [gB] using i2 n (by simpa using hk)

lemma leB_ok {A B : List Q4} (h : leB A B = true) {C : ℕ → Pt} (hA : BoxOK A C) : BoxOK B C := by
  obtain ⟨h1, h2⟩ := leB_sound h
  exact ⟨by rw [← h1]; exact hA.1, fun k hk => leQ_sound (h2 k (by rw [hA.1]; exact hk)) (hA.2 k hk)⟩

lemma getD_mem {L : List (List Q4)} {j : ℕ} (h : (L.getD j []).length = 13) : L.getD j [] ∈ L := by
  by_cases hj : j < L.length
  · rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
  · rw [List.getD_eq_default _ _ (not_lt.mp hj)] at h
    exact absurd h (by simp)

theorem Tm_sound {A L : List (List Q4)} (hL : ∀ B ∈ L, Good A B) {B : List Q4} (t : Tm) (h : t.ok A L B = true) :
    Good A B := by
  intro C ρ hC hB
  cases t with
  | m c => exact (chkL_sound hC hB c ancF (ancF_ok hC) h).elim
  | w px py =>
    exfalso
    simp only [Tm.ok] at h
    rw [uncOK, bif_and, bif_and] at h
    obtain ⟨h1, h2, h3⟩ := h
    have h1' : (px : ℝ) ≤ SC := by exact_mod_cast Nat.le_of_ble_eq_true h1
    have h2' : (py : ℝ) ≤ SC := by exact_mod_cast Nat.le_of_ble_eq_true h2
    obtain ⟨k, hk, hd⟩ := hC.cov ((px : ℝ), (py : ℝ)) ⟨Nat.cast_nonneg _, h1', Nat.cast_nonneg _, h2'⟩
    have hm : gB B k ∈ B := by
      unfold gB
      rw [List.getD_eq_getElem _ _ (by rw [hB.1]; exact hk)]; exact List.getElem_mem _
    have := far4_sound (allFar_sound h3 _ hm) (P := ((px : ℝ), (py : ℝ))) ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩ (hB.2 k hk)
    linarith [hC.hi]
  | p x1 y1 x2 y2 =>
    exfalso
    simp only [Tm.ok] at h
    rw [pigOK, bif_and, bif_and] at h
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨-, -, d1⟩ := fix_own hC hB h1
    obtain ⟨-, -, d2⟩ := fix_own hC hB h2
    have hs := same_disk _ _ _ _ d1 d2
    have h3 : 4 * T2N < ((x1 - x2) + (x2 - x1)) ^ 2 + ((y1 - y2) + (y2 - y1)) ^ 2 := Nat.blt_eq.mp h3
    have h3' : (4 : ℝ) * T2N < (((x1 - x2) + (x2 - x1) : ℕ) : ℝ) ^ 2 + (((y1 - y2) + (y2 - y1) : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast h3
    have gx := gap_sq x1 x1 x2 x2 x1 x2 (Or.inr le_rfl) le_rfl le_rfl le_rfl
    have gy := gap_sq y1 y1 y2 y2 y1 y2 (Or.inr le_rfl) le_rfl le_rfl le_rfl
    unfold sqd at hs
    simp only at hs
    linarith [hC.hi]
  | e f =>
    exfalso
    simp only [Tm.ok] at h
    rw [bif_and] at h
    have hf : f < 13 := Nat.blt_eq.mp h.1
    obtain ⟨b1, b2, b3, b4⟩ := hB.2 f hf
    have h2 := h.2
    rw [empOK, bif_or] at h2
    rcases h2 with e | e
    · have e : (gB B f).x1 < (gB B f).x0 := Nat.blt_eq.mp e
      have : ((gB B f).x1 : ℝ) < (gB B f).x0 := by exact_mod_cast e
      linarith
    · have e : (gB B f).y1 < (gB B f).y0 := Nat.blt_eq.mp e
      have : ((gB B f).y1 : ℝ) < (gB B f).y0 := by exact_mod_cast e
      linarith
  | n k =>
    exfalso
    simp only [Tm.ok] at h
    rw [ancFar, bif_and] at h
    have hk : k < 12 := Nat.blt_eq.mp h.1
    have := far4_sound h.2 (P := ancP k) ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩ (hB.2 k (by omega))
    linarith [hC.hi, hC.anc k hk]
  | y =>
    exfalso
    have h : SC < 2 * (gB B 12).x0 := Nat.blt_eq.mp h
    have h' : (SC : ℝ) < 2 * ((gB B 12).x0 : ℝ) := by exact_mod_cast h
    obtain ⟨b1, b2, b3, b4⟩ := hB.2 12 (by norm_num)
    linarith [hC.tri]
  | z j =>
    have hz := leB_ok h hB
    exact ⟨_, getD_mem hz.1, hz⟩
  | x j =>
    have hz := leB_ok h hB
    exact hL _ (getD_mem hz.1) C ρ hC hz

/-! ## The tree -/

lemma split_ok {B : List Q4} {C : ℕ → Pt} (hB : BoxOK B C) (k d m : ℕ) :
    BoxOK (splL B k d m) C ∨ BoxOK (splR B k d m) C := by
  match d with
  | 0 =>
    rcases le_total (C k).1 (m : ℝ) with e | e
    · left; exact setB_ok hB fun hk => ⟨(hB.2 k hk).1, e, (hB.2 k hk).2.2.1, (hB.2 k hk).2.2.2⟩
    · right; exact setB_ok hB fun hk => ⟨e, (hB.2 k hk).2.1, (hB.2 k hk).2.2.1, (hB.2 k hk).2.2.2⟩
  | d + 1 =>
    rcases le_total (C k).2 (m : ℝ) with e | e
    · left; exact setB_ok hB fun hk => ⟨(hB.2 k hk).1, (hB.2 k hk).2.1, (hB.2 k hk).2.2.1, e⟩
    · right; exact setB_ok hB fun hk => ⟨(hB.2 k hk).1, (hB.2 k hk).2.1, e, (hB.2 k hk).2.2.2⟩

theorem runN_sound {A L : List (List Q4)} (hL : ∀ B ∈ L, Good A B) :
    ∀ (t : FT) (B : List Q4), runN A L t B = true → Good A B := by
  intro t
  induction t with
  | s c l r ihl ihr =>
    intro B h C ρ hC hB
    rw [runN] at h
    obtain ⟨B', h', hB'⟩ := runG_sound hC _ B h hB
    rw [bif_and] at h'
    rcases split_ok hB' (fd (payl c) 1 16) (fd (payl c) 0 2) (Nat.shiftRight (payl c) 5) with e | e
    · exact ihl _ h'.1 C ρ hC e
    · exact ihr _ h'.2 C ρ hC e
  | t c =>
    intro B h C ρ hC hB
    rw [runN] at h
    obtain ⟨B', h', hB'⟩ := runG_sound hC _ B h hB
    exact Tm_sound hL _ h' C ρ hC hB'

lemma good_nil {A : List (List Q4)} : ∀ B ∈ ([] : List (List Q4)), Good A B := fun _ hB => absurd hB (by simp)

lemma good_cons {A L : List (List Q4)} {b : List Q4} (h : Good A b) (hL : ∀ B ∈ L, Good A B) :
    ∀ B ∈ b :: L, Good A B := by
  intro B hB
  rcases List.mem_cons.mp hB with rfl | hB
  · exact h
  · exact hL B hB

/-- A tree without references to other boxes. -/
theorem runN_nil {A : List (List Q4)} {t : FT} {B : List Q4} (h : runN A [] t B = true) : Good A B :=
  runN_sound (fun _ hB => absurd hB (by simp)) t B h

end P13.FF
