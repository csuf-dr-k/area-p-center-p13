-- Ported from Research/ExactOptimalityP16/generators/T2_head.lean.in by leaf/port_leaf.py, 2026-12-24.
/-!
# Far-field tree (p = 13): root box and acceptance boxes

`FF_of_good`: if every covering in the root box lies in an acceptance box (`Good ACC rootB`, proved by the certificate
library), then the far-field statement `FarField` holds.  The data are written by `generators/gen_root.py`.

No `sorry`, no `admit`, no `axiom`, no `native_decide`.
-/

namespace P13.FF

/-! ## The scaled configuration of a labeled covering -/

/-- The centers times `SC`. -/
noncomputable def scC (G : Fin 13 → Pt) (k : ℕ) : Pt :=
  if h : k < 13 then ((SC : ℝ) * (G ⟨k, h⟩).1, (SC : ℝ) * (G ⟨k, h⟩).2) else (0, 0)

lemma scC_of (G : Fin 13 → Pt) (k : Fin 13) : scC G k.val = ((SC : ℝ) * (G k).1, (SC : ℝ) * (G k).2) := by
  simp [scC]

lemma sqd_scale (s : ℝ) (p q : Pt) : sqd (s * p.1, s * p.2) (s * q.1, s * q.2) = s ^ 2 * sqd p q := by
  unfold sqd; ring

lemma ancN_eq : ∀ k : Fin 13, k.val < 12 →
    ((ancN.getD k.val (0, 0)).1 : ℚ) = (SC : ℚ) * (anchorQ k).1 ∧
      ((ancN.getD k.val (0, 0)).2 : ℚ) = (SC : ℚ) * (anchorQ k).2 := by decide +kernel

lemma ancP_eq (k : Fin 13) (hk : k.val < 12) : ancP k.val = ((SC : ℝ) * (anchor k).1, (SC : ℝ) * (anchor k).2) := by
  obtain ⟨h1, h2⟩ := ancN_eq k hk
  have h1' : ((ancN.getD k.val (0, 0)).1 : ℝ) = (SC : ℝ) * ((anchorQ k).1 : ℝ) := by exact_mod_cast h1
  have h2' : ((ancN.getD k.val (0, 0)).2 : ℝ) = (SC : ℝ) * ((anchorQ k).2 : ℝ) := by exact_mod_cast h2
  exact Prod.ext h1' h2'

lemma r_sq_lt {r : ℝ} (h0 : 0 ≤ r) (hr : r < R13) : (SC : ℝ) ^ 2 * r ^ 2 ≤ (T2N : ℝ) := by
  have hR := R13_bracket.2
  have h1 : r ^ 2 ≤ (19431237143171902879 / 10 ^ 20 : ℝ) ^ 2 := pow_le_pow_left₀ h0 (by linarith) 2
  have h2 : (SC : ℝ) ^ 2 * (19431237143171902879 / 10 ^ 20 : ℝ) ^ 2 ≤ (T2N : ℝ) := by norm_num [SC, T2N]
  have h3 : (0 : ℝ) ≤ (SC : ℝ) ^ 2 := by positivity
  nlinarith

theorem cfg_of {r : ℝ} {G : Fin 13 → Pt} (hG : LCover r G) (hr : r < R13) (ht : (G 12).1 ≤ 1 / 2) :
    Cfg (scC G) ((SC : ℝ) ^ 2 * r ^ 2) := by
  have hS := SC_pos
  have hS2 : (0 : ℝ) ≤ (SC : ℝ) ^ 2 := by positivity
  refine ⟨?_, ?_, ?_, r_sq_lt hG.nonneg hr, ?_, ?_⟩
  · rintro P ⟨h1, h2, h3, h4⟩
    have hQ : ((P.1 / SC, P.2 / SC) : Pt) ∈ Q :=
      ⟨div_nonneg h1 hS.le, (div_le_one hS).mpr h2, div_nonneg h3 hS.le, (div_le_one hS).mpr h4⟩
    obtain ⟨i, hi⟩ := hG.cov _ hQ
    refine ⟨i.val, i.isLt, ?_⟩
    have e : P = ((SC : ℝ) * (P.1 / SC), (SC : ℝ) * (P.2 / SC)) := by
      refine Prod.ext ?_ ?_ <;> simp only <;> field_simp
    rw [e, scC_of, sqd_scale (SC : ℝ) (P.1 / SC, P.2 / SC) (G i)]
    exact mul_le_mul_of_nonneg_left hi hS2
  · intro k hk
    obtain ⟨h1, h2, h3, h4⟩ := hG.memQ ⟨k, hk⟩
    rw [show scC G k = _ from scC_of G ⟨k, hk⟩]
    refine ⟨by positivity, ?_, by positivity, ?_⟩ <;> simp only <;> nlinarith
  · have h := pigeon_r G r hG.cover
    have e : (RLN : ℝ) = (SC : ℝ) ^ 2 * (12173121 / 400000000) := by norm_num [RLN, SC]
    rw [e]
    exact mul_le_mul_of_nonneg_left h hS2
  · intro k hk
    have h := hG.anc ⟨k, by omega⟩ hk
    rw [show ancP k = _ from ancP_eq ⟨k, by omega⟩ hk, show scC G k = _ from scC_of G ⟨k, by omega⟩, sqd_scale]
    exact mul_le_mul_of_nonneg_left h hS2
  · rw [show scC G 12 = _ from scC_of G 12]
    simp only
    nlinarith

/-! ## Root box -/

/-- The root box. -/
def rootB : List Q4 :=
  [⟨10312801, 12800000, 6046177, 11020575⟩, ⟨2632801, 7607199, 10312801, 12800000⟩,
   ⟨2632801, 7607199, 1779425, 6753823⟩, ⟨7752801, 12727199, 1779425, 6753823⟩, ⟨0, 2487199, 1779425, 6753823⟩,
   ⟨5192801, 10167199, 6046177, 11020575⟩, ⟨72801, 5047199, 6046177, 11020575⟩, ⟨10312801, 12800000, 0, 2487199⟩,
   ⟨5192801, 10167199, 0, 2487199⟩, ⟨72801, 5047199, 0, 2487199⟩, ⟨7752801, 12727199, 10312801, 12800000⟩,
   ⟨0, 2487199, 10312801, 12800000⟩, ⟨0, 6400000, 0, 12800000⟩]

/-- Side bounds `lo`, `hi` of a coordinate within `√T2N` of `a`. -/
def rcOK (a lo hi : ℕ) : Bool :=
  (decide (lo = 0) || (decide (lo ≤ a) && decide (T2N ≤ (a - lo) ^ 2))) &&
    (decide (SC ≤ hi) || (decide (a ≤ hi) && decide (T2N ≤ (hi - a) ^ 2)))

lemma rcOK_sound {a lo hi : ℕ} (h : rcOK a lo hi = true) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ SC)
    (hd : ((a : ℝ) - u) ^ 2 ≤ (T2N : ℝ)) : (lo : ℝ) ≤ u ∧ u ≤ (hi : ℝ) := by
  simp only [rcOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨hl, hh⟩ := h
  constructor
  · rcases hl with rfl | ⟨e1, e2⟩
    · simpa using h0
    · have e1' : (lo : ℝ) ≤ a := by exact_mod_cast e1
      have e2' : (T2N : ℝ) ≤ ((a - lo : ℕ) : ℝ) ^ 2 := by exact_mod_cast e2
      rw [Nat.cast_sub e1] at e2'
      have := (abs_le_of_sq_le_sq' (hd.trans e2') (by linarith)).2
      linarith
  · rcases hh with e | ⟨e1, e2⟩
    · exact h1.trans (by exact_mod_cast e)
    · have e1' : (a : ℝ) ≤ hi := by exact_mod_cast e1
      have e2' : (T2N : ℝ) ≤ ((hi - a : ℕ) : ℝ) ^ 2 := by exact_mod_cast e2
      rw [Nat.cast_sub e1] at e2'
      have := (abs_le_of_sq_le_sq' (hd.trans e2') (by linarith)).1
      linarith

theorem rootB_ok : rootB.length = 13 ∧ (∀ k < 12, rcOK (ancN.getD k (0, 0)).1 (gB rootB k).x0 (gB rootB k).x1 = true ∧
    rcOK (ancN.getD k (0, 0)).2 (gB rootB k).y0 (gB rootB k).y1 = true) ∧ (gB rootB 12).x0 = 0 ∧
      SC ≤ 2 * (gB rootB 12).x1 ∧ (gB rootB 12).y0 = 0 ∧ SC ≤ (gB rootB 12).y1 := by decide +kernel

theorem root_ok {r : ℝ} {G : Fin 13 → Pt} (hG : LCover r G) (hr : r < R13) (ht : (G 12).1 ≤ 1 / 2) : BoxOK rootB (scC G) := by
  obtain ⟨hl, ha, h1, h2, h3, h4⟩ := rootB_ok
  refine ⟨hl, fun k hk => ?_⟩
  have hS := SC_pos
  have hS2 : (0 : ℝ) ≤ (SC : ℝ) ^ 2 := by positivity
  obtain ⟨q1, q2, q3, q4⟩ := hG.memQ ⟨k, hk⟩
  rw [show scC G k = _ from scC_of G ⟨k, hk⟩]
  have u0 : 0 ≤ (SC : ℝ) * (G ⟨k, hk⟩).1 := by positivity
  have v0 : 0 ≤ (SC : ℝ) * (G ⟨k, hk⟩).2 := by positivity
  have u1 : (SC : ℝ) * (G ⟨k, hk⟩).1 ≤ SC := by nlinarith
  have v1 : (SC : ℝ) * (G ⟨k, hk⟩).2 ≤ SC := by nlinarith
  by_cases hk12 : k < 12
  · have hd : sqd (ancP k) ((SC : ℝ) * (G ⟨k, hk⟩).1, (SC : ℝ) * (G ⟨k, hk⟩).2) ≤ (T2N : ℝ) := by
      rw [show ancP k = _ from ancP_eq ⟨k, hk⟩ hk12, sqd_scale]
      exact (mul_le_mul_of_nonneg_left (hG.anc ⟨k, hk⟩ hk12) hS2).trans (r_sq_lt hG.nonneg hr)
    unfold sqd ancP at hd
    simp only at hd
    obtain ⟨e1, e2⟩ := ha k hk12
    have s1 := rcOK_sound e1 u0 u1 (by nlinarith [sq_nonneg (((ancN.getD k (0, 0)).2 : ℝ) - SC * (G ⟨k, hk⟩).2)])
    have s2 := rcOK_sound e2 v0 v1 (by nlinarith [sq_nonneg (((ancN.getD k (0, 0)).1 : ℝ) - SC * (G ⟨k, hk⟩).1)])
    exact ⟨s1.1, s1.2, s2.1, s2.2⟩
  · obtain rfl : k = 12 := by omega
    have h2' : (SC : ℝ) ≤ 2 * ((gB rootB 12).x1 : ℝ) := by exact_mod_cast h2
    have ht' : (SC : ℝ) * (G ⟨12, hk⟩).1 ≤ SC * (1 / 2) := mul_le_mul_of_nonneg_left ht hS.le
    refine ⟨?_, by simp only; linarith, ?_, v1.trans (by exact_mod_cast h4)⟩
    · rw [h1]; simpa using u0
    · rw [h3]; simpa using v0

/-! ## Acceptance boxes -/

/-- The point lies in the interval. -/
def InI (I : ℚ × ℚ) (x : ℝ) : Prop := (I.1 : ℝ) ≤ x ∧ x ≤ (I.2 : ℝ)

/-- Unscaled coordinate intervals of a box. -/
def ivX (q : Q4) : ℚ × ℚ := ((q.x0 : ℚ) / SC, (q.x1 : ℚ) / SC)
def ivY (q : Q4) : ℚ × ℚ := ((q.y0 : ℚ) / SC, (q.y1 : ℚ) / SC)
/-- `1 - I`. -/
def rfI (I : ℚ × ℚ) : ℚ × ℚ := (1 - I.2, 1 - I.1)

/-- Intervals of `symm t p`. -/
def symI (t : Fin 8) (I J : ℚ × ℚ) : (ℚ × ℚ) × (ℚ × ℚ) :=
  ![(I, J), (rfI I, J), (I, rfI J), (rfI I, rfI J), (J, I), (rfI J, I), (J, rfI I), (rfI J, rfI I)] t

lemma rfI_sound {I : ℚ × ℚ} {x : ℝ} (h : InI I x) : InI (rfI I) (1 - x) := by
  obtain ⟨h1, h2⟩ := h
  constructor <;> simp only [rfI] <;> push_cast <;> linarith

lemma symI_sound (t : Fin 8) (I J : ℚ × ℚ) (p : Pt) (h1 : InI I p.1) (h2 : InI J p.2) :
    InI (symI t I J).1 (symm t p).1 ∧ InI (symI t I J).2 (symm t p).2 := by
  have r1 := rfI_sound h1
  have r2 := rfI_sound h2
  fin_cases t
  · exact ⟨h1, h2⟩
  · exact ⟨r1, h2⟩
  · exact ⟨h1, r2⟩
  · exact ⟨r1, r2⟩
  · exact ⟨h2, h1⟩
  · exact ⟨r2, h1⟩
  · exact ⟨h2, r1⟩
  · exact ⟨r2, r1⟩

def subQ (I J : ℚ × ℚ) : Bool := decide (J.1 ≤ I.1) && decide (I.2 ≤ J.2)

lemma subQ_sound {I J : ℚ × ℚ} (h : subQ I J = true) {x : ℝ} (hx : InI I x) : InI J x := by
  simp only [subQ, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  exact ⟨le_trans (by exact_mod_cast h1) hx.1, le_trans hx.2 (by exact_mod_cast h2)⟩

/-- The box `A`, relabeled by `π` and moved by the symmetry `t`, lies in the near-field box. -/
def accOK (t : Fin 8) (π : Fin 13 → Fin 13) (A : List Q4) : Bool :=
  decide (BBN.length = 26 ∧ ∀ i : Fin 13,
    subQ (symI t (ivX (gB A (π i))) (ivY (gB A (π i)))).1 (BBN.getD (2 * i.val) (0, 0)) = true ∧
      subQ (symI t (ivX (gB A (π i))) (ivY (gB A (π i)))).2 (BBN.getD (2 * i.val + 1) (0, 0)) = true)

lemma envG_fst (G : Fin 13 → Pt) (k : Fin 13) : envG G (2 * k.val) = (G k).1 := by
  fin_cases k <;> rfl

lemma envG_snd (G : Fin 13 → Pt) (k : Fin 13) : envG G (2 * k.val + 1) = (G k).2 := by
  fin_cases k <;> rfl

lemma envG_ge (G : Fin 13 → Pt) (v : ℕ) (hv : 26 ≤ v) : envG G v = 0 := by
  unfold envG
  rw [List.getD_eq_default]
  simp only [List.length_cons, List.length_nil]
  omega

lemma inB_of_pts (B : List (ℚ × ℚ)) (hlen : B.length = 26) (G : Fin 13 → Pt)
    (h : ∀ k : Fin 13, InI (B.getD (2 * k.val) (0, 0)) (G k).1 ∧ InI (B.getD (2 * k.val + 1) (0, 0)) (G k).2) :
    InB B (envG G) := by
  intro n
  rcases lt_or_ge n 26 with hn | hn
  · obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩
    · have hm : m < 13 := by omega
      have e := envG_fst G ⟨m, hm⟩
      simp only at e
      rw [e]; exact (h ⟨m, hm⟩).1
    · have hm : m < 13 := by omega
      have e := envG_snd G ⟨m, hm⟩
      simp only at e
      rw [e]; exact (h ⟨m, hm⟩).2
  · rw [envG_ge G n hn, List.getD_eq_default _ _ (by omega)]
    simp

theorem accOK_sound (t : Fin 8) (π : Fin 13 → Fin 13) (A : List Q4) (h : accOK t π A = true)
    (hπ : Function.Surjective π) (G : Fin 13 → Pt) (hA : BoxOK A (scC G)) :
    ∃ (t : Fin 8) (π : Fin 13 → Fin 13), Function.Surjective π ∧ (fun i => symm t (G (π i))) ∈ NB := by
  have h := of_decide_eq_true h
  refine ⟨t, π, hπ, ?_⟩
  show InB BBN (envG (fun i => symm t (G (π i))))
  apply inB_of_pts BBN h.1
  intro k
  have hb := hA.2 (π k).val (π k).isLt
  rw [scC_of] at hb
  obtain ⟨b1, b2, b3, b4⟩ := hb
  have hS := SC_pos
  have hx : InI (ivX (gB A (π k))) (G (π k)).1 := by
    constructor <;> simp only [ivX] <;> push_cast
    · rw [div_le_iff₀ hS]; simp only at b1; linarith
    · rw [le_div_iff₀ hS]; simp only at b2; linarith
  have hy : InI (ivY (gB A (π k))) (G (π k)).2 := by
    constructor <;> simp only [ivY] <;> push_cast
    · rw [div_le_iff₀ hS]; simp only at b3; linarith
    · rw [le_div_iff₀ hS]; simp only at b4; linarith
  have s := symI_sound t _ _ (G (π k)) hx hy
  exact ⟨subQ_sound (h.2 k).1 s.1, subQ_sound (h.2 k).2 s.2⟩

/-- Acceptance box 0: image 6 of the candidate, symmetry 6. -/
def acc0 : List Q4 :=
  [⟨11620240, 11780239, 10489152, 10649151⟩, ⟨3952423, 4112422, 10836017, 10996016⟩,
   ⟨7525198, 7685197, 4223159, 4383158⟩, ⟨11410495, 11570494, 6143747, 6303746⟩,
   ⟨1137837, 1297836, 6198974, 6358973⟩, ⟨7827149, 7987148, 8508602, 8668601⟩,
   ⟨4112038, 4272037, 6627701, 6787700⟩, ⟨11318289, 11478288, 1974595, 2134594⟩, ⟨7432992, 7592991, 54007, 214006⟩,
   ⟨1320879, 1480878, 1975164, 2135163⟩, ⟨8048357, 8208356, 12446572, 12606571⟩,
   ⟨1124306, 1284305, 10543811, 10703810⟩, ⟨3835582, 3995581, 2143860, 2303859⟩]

def accPi0 : Fin 13 → Fin 13 := ![9, 4, 11, 12, 6, 1, 8, 2, 5, 10, 7, 3, 0]

theorem accPi0_surj : Function.Surjective accPi0 := by decide

theorem acc0_ok : accOK 6 accPi0 acc0 = true := by decide +kernel

/-- Acceptance box 1: image 7 of the candidate, symmetry 2. -/
def acc1 : List Q4 :=
  [⟨12446572, 12606571, 8048357, 8208356⟩, ⟨6143747, 6303746, 11410495, 11570494⟩,
   ⟨6627701, 6787700, 4112038, 4272037⟩, ⟨10836017, 10996016, 3952423, 4112422⟩,
   ⟨2143860, 2303859, 3835582, 3995581⟩, ⟨8508602, 8668601, 7827149, 7987148⟩,
   ⟨4223159, 4383158, 7525198, 7685197⟩, ⟨10543811, 10703810, 1124306, 1284305⟩,
   ⟨6198974, 6358973, 1137837, 1297836⟩, ⟨1975164, 2135163, 1320879, 1480878⟩,
   ⟨10489152, 10649151, 11620240, 11780239⟩, ⟨1974595, 2134594, 11318289, 11478288⟩,
   ⟨54007, 214006, 7432992, 7592991⟩]

def accPi1 : Fin 13 → Fin 13 := ![9, 8, 7, 4, 2, 3, 12, 6, 5, 0, 11, 1, 10]

theorem accPi1_surj : Function.Surjective accPi1 := by decide

theorem acc1_ok : accOK 2 accPi1 acc1 = true := by decide +kernel

/-- Acceptance box 2: image 8 of the candidate, symmetry 5. -/
def acc2 : List Q4 :=
  [⟨11502164, 11662163, 6441027, 6601026⟩, ⟨5207009, 5367008, 12585994, 12745993⟩,
   ⟨4812852, 4972851, 4131399, 4291398⟩, ⟨8527963, 8687962, 6012300, 6172299⟩,
   ⟨1019761, 1179760, 2150849, 2310848⟩, ⟨8804419, 8964418, 10496141, 10656140⟩,
   ⟨1229506, 1389505, 6496254, 6656253⟩, ⟨11515695, 11675694, 2096190, 2256189⟩,
   ⟨8687578, 8847577, 1803984, 1963983⟩, ⟨4591644, 4751643, 193429, 353428⟩,
   ⟨11319122, 11479121, 10664837, 10824836⟩, ⟨1321712, 1481711, 10665406, 10825405⟩,
   ⟨5114803, 5274802, 8416842, 8576841⟩]

def accPi2 : Fin 13 → Fin 13 := ![10, 0, 7, 5, 3, 8, 1, 12, 2, 9, 11, 6, 4]

theorem accPi2_surj : Function.Surjective accPi2 := by decide

theorem acc2_ok : accOK 5 accPi2 acc2 = true := by decide +kernel

/-- Acceptance box 3: image 10 of the candidate, symmetry 3. -/
def acc3 : List Q4 :=
  [⟨12585994, 12745993, 7432992, 7592991⟩, ⟨6496254, 6656253, 11410495, 11570494⟩,
   ⟨6012300, 6172299, 4112038, 4272037⟩, ⟨10496141, 10656140, 3835582, 3995581⟩,
   ⟨1803984, 1963983, 3952423, 4112422⟩, ⟨8416842, 8576841, 7525198, 7685197⟩,
   ⟨4131399, 4291398, 7827149, 7987148⟩, ⟨10664837, 10824836, 1320879, 1480878⟩,
   ⟨6441027, 6601026, 1137837, 1297836⟩, ⟨2096190, 2256189, 1124306, 1284305⟩,
   ⟨10665406, 10825405, 11318289, 11478288⟩, ⟨2150849, 2310848, 11620240, 11780239⟩,
   ⟨193429, 353428, 8048357, 8208356⟩]

def accPi3 : Fin 13 → Fin 13 := ![7, 8, 9, 3, 2, 4, 0, 5, 6, 12, 10, 1, 11]

theorem accPi3_surj : Function.Surjective accPi3 := by decide

theorem acc3_ok : accOK 3 accPi3 acc3 = true := by decide +kernel

/-- Acceptance box 4: image 11 of the candidate, symmetry 3. -/
def acc4 : List Q4 :=
  [⟨12585994, 12745993, 7432992, 7592991⟩, ⟨6496254, 6656253, 11410495, 11570494⟩,
   ⟨6012300, 6172299, 4112038, 4272037⟩, ⟨10496141, 10656140, 3835582, 3995581⟩,
   ⟨1803984, 1963983, 3952423, 4112422⟩, ⟨8416842, 8576841, 7525198, 7685197⟩, ⟨193429, 353428, 8048357, 8208356⟩,
   ⟨10664837, 10824836, 1320879, 1480878⟩, ⟨6441027, 6601026, 1137837, 1297836⟩,
   ⟨2096190, 2256189, 1124306, 1284305⟩, ⟨10665406, 10825405, 11318289, 11478288⟩,
   ⟨2150849, 2310848, 11620240, 11780239⟩, ⟨4131399, 4291398, 7827149, 7987148⟩]

def accPi4 : Fin 13 → Fin 13 := ![7, 8, 9, 3, 2, 4, 0, 5, 12, 6, 10, 1, 11]

theorem accPi4_surj : Function.Surjective accPi4 := by decide

theorem acc4_ok : accOK 3 accPi4 acc4 = true := by decide +kernel

/-- Acceptance box 5: image 12 of the candidate, symmetry 7. -/
def acc5 : List Q4 :=
  [⟨11410495, 11570494, 6496254, 6656253⟩, ⟨7432992, 7592991, 12585994, 12745993⟩,
   ⟨4112038, 4272037, 6012300, 6172299⟩, ⟨7827149, 7987148, 4131399, 4291398⟩,
   ⟨1124306, 1284305, 2096190, 2256189⟩, ⟨7525198, 7685197, 8416842, 8576841⟩,
   ⟨1137837, 1297836, 6441027, 6601026⟩, ⟨11620240, 11780239, 2150849, 2310848⟩,
   ⟨8048357, 8208356, 193429, 353428⟩, ⟨3952423, 4112422, 1803984, 1963983⟩,
   ⟨11318289, 11478288, 10665406, 10825405⟩, ⟨1320879, 1480878, 10664837, 10824836⟩,
   ⟨3835582, 3995581, 10496141, 10656140⟩]

def accPi5 : Fin 13 → Fin 13 := ![11, 6, 4, 12, 2, 9, 1, 5, 3, 8, 10, 0, 7]

theorem accPi5_surj : Function.Surjective accPi5 := by decide

theorem acc5_ok : accOK 7 accPi5 acc5 = true := by decide +kernel

/-- Acceptance box 6: image 13 of the candidate, symmetry 7. -/
def acc6 : List Q4 :=
  [⟨11410495, 11570494, 6496254, 6656253⟩, ⟨7432992, 7592991, 12585994, 12745993⟩,
   ⟨4112038, 4272037, 6012300, 6172299⟩, ⟨7827149, 7987148, 4131399, 4291398⟩,
   ⟨1124306, 1284305, 2096190, 2256189⟩, ⟨7525198, 7685197, 8416842, 8576841⟩,
   ⟨3835582, 3995581, 10496141, 10656140⟩, ⟨11620240, 11780239, 2150849, 2310848⟩,
   ⟨8048357, 8208356, 193429, 353428⟩, ⟨3952423, 4112422, 1803984, 1963983⟩,
   ⟨11318289, 11478288, 10665406, 10825405⟩, ⟨1320879, 1480878, 10664837, 10824836⟩,
   ⟨1137837, 1297836, 6441027, 6601026⟩]

def accPi6 : Fin 13 → Fin 13 := ![11, 12, 4, 6, 2, 9, 1, 5, 3, 8, 10, 0, 7]

theorem accPi6_surj : Function.Surjective accPi6 := by decide

theorem acc6_ok : accOK 7 accPi6 acc6 = true := by decide +kernel

/-- The acceptance boxes. -/
def ACC : List (List Q4) := [acc0, acc1, acc2, acc3, acc4, acc5, acc6]

/-- **Far-field statement from the tree.** -/
theorem FF_of_good (h : Good ACC rootB) : FarField := by
  intro r G hG hr ht
  obtain ⟨Z, hZ, hb⟩ := h _ _ (cfg_of hG hr ht) (root_ok hG hr ht)
  simp only [ACC, List.mem_cons, List.not_mem_nil, or_false] at hZ
  rcases hZ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact accOK_sound 6 accPi0 acc0 acc0_ok accPi0_surj G hb
  · exact accOK_sound 2 accPi1 acc1 acc1_ok accPi1_surj G hb
  · exact accOK_sound 5 accPi2 acc2 acc2_ok accPi2_surj G hb
  · exact accOK_sound 3 accPi3 acc3 acc3_ok accPi3_surj G hb
  · exact accOK_sound 3 accPi4 acc4 acc4_ok accPi4_surj G hb
  · exact accOK_sound 7 accPi5 acc5 acc5_ok accPi5_surj G hb
  · exact accOK_sound 7 accPi6 acc6 acc6_ok accPi6_surj G hb

/-- **Main theorem from the tree.** -/
theorem main_of_good (h : Good ACC rootB) :
    rho 13 Q = R13 ∧ IsLeast {r : ℝ | ∃ F : Fin 13 → Pt, Cover Q F r} R13 ∧
      ∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 13 (V : Set Pt) < rho 13 Q :=
  main_of_FF (FF_of_good h)

end P13.FF
