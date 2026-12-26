module

public import P13Cert.Base

/-! # P13Cert.Check

The far-field checker, its soundness, the root box and the acceptance boxes.
No `sorry`, no `admit`, no `axiom`, no `native_decide`. -/

@[expose] public section

/-! ===== part `leaf/parts/L0_pig.lean` (sha256 b2a5b490990db348...) ===== -/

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

/-! ===== part `leaf/parts/L1_defs.lean` (sha256 cafd771a2551290a...) ===== -/

-- Ported from Research/ExactOptimalityP16/leaf/parts/L1_defs.lean by leaf/port_leaf.py, 2026-12-24.
/-!
# Far-field checker (p = 13): definitions

A box of the thirteen centers is excluded by a tree of contractions and splits (`runN`).  Its main terminal test is a
relaxation leaf (`chkL`): witness points, each in a known box and in the disks of known centers, are derived one after
the other, and a dual certificate shows that no choice of centers and witnesses in the boxes keeps every contact
distance at `r² ≤ 0.0377572977`.

All numbers are naturals: a coordinate `x` is stored as an integer bound on `SC · x` with `SC = 3125 · 2^12`, squared
distances in units `SC²`, and truncated subtraction gives one-sided gaps.  Comparisons use `Nat.ble`, `Nat.blt`,
`Nat.beq` and `bif`, which the kernel evaluates with GMP.  Certificates are packed into natural numbers; the decoders
(`dec…`) need no proof, because every decoded certificate is checked.

The witness method is that of `Research/ExactOptimalityP11/leaf/parts/L3_step.lean`, `L4_side.lean`, `L5_tip.lean`,
`L6_leaf.lean`, `T3_ntree.lean` (own code, p = 11, 12).  New here (2026-12-24): natural-number arithmetic throughout;
one bisection tree per lens tip for all other disks, with the bounds of the tip parameter `μ` checked in every cell; the
midpoint test in place of the segment test; a dual certificate that stores contact differences instead of a point; packed
certificates.

No `sorry`, no `admit`, no `axiom`, no `native_decide`.
-/

namespace P13.FF

/-! ## Constants -/

/-- The scale `3125 · 2^12`. -/
def SC : ℕ := 12800000
/-- `0.0377572977 · SC²`. -/
def T2N : ℕ := 6186155655168
/-- `12173121 / 400000000 · SC²`, a lower bound of `r² · SC²` (`pigeon_r`). -/
def RLN : ℕ := 4986110361600
/-- A disk box farther than `RRN / SC > √0.0377572977` from a line cannot reach it. -/
def RRN : ℕ := 2487199

/-! ## Boxes -/

/-- A box `[x0, x1] × [y0, y1]` in scaled units. -/
structure Q4 where
  x0 : ℕ
  x1 : ℕ
  y0 : ℕ
  y1 : ℕ
  deriving Inhabited

/-- Squared gap between `[X0, X1] × [Y0, Y1]` and the box `q` exceeds `ρ`. -/
def far4 (X0 X1 Y0 Y1 ρ : ℕ) (q : Q4) : Bool :=
  Nat.blt ρ (Nat.add (Nat.pow (Nat.add (Nat.sub X0 q.x1) (Nat.sub q.x0 X1)) 2)
    (Nat.pow (Nat.add (Nat.sub Y0 q.y1) (Nat.sub q.y0 Y1)) 2))

def allFar (X0 X1 Y0 Y1 ρ : ℕ) : List Q4 → Bool
  | [] => true
  | q :: l => bif far4 X0 X1 Y0 Y1 ρ q then allFar X0 X1 Y0 Y1 ρ l else false

/-- The same without the box at position `k`. -/
def farBut (X0 X1 Y0 Y1 ρ : ℕ) : ℕ → List Q4 → Bool
  | _, [] => true
  | 0, _ :: l => allFar X0 X1 Y0 Y1 ρ l
  | k + 1, q :: l => bif far4 X0 X1 Y0 Y1 ρ q then farBut X0 X1 Y0 Y1 ρ k l else false

/-- The boxes of `l` that are not far from `[X0, X1] × [Y0, Y1]`. -/
def sift (X0 X1 Y0 Y1 ρ : ℕ) : List Q4 → List Q4
  | [] => []
  | q :: l => bif far4 X0 X1 Y0 Y1 ρ q then sift X0 X1 Y0 Y1 ρ l else q :: sift X0 X1 Y0 Y1 ρ l

/-- The boxes whose index (counted from `k`) is not skipped by `sk`. -/
def rest (sk : ℕ → Bool) : ℕ → List Q4 → List Q4
  | _, [] => []
  | k, q :: l => bif sk k then rest sk (Nat.succ k) l else q :: rest sk (Nat.succ k) l

def elemN (k : ℕ) : List ℕ → Bool
  | [] => false
  | a :: l => bif Nat.beq k a then true else elemN k l

/-! ## Facts -/

/-- A witness point: its box, the disks that contain it, and (if not empty) a list of disks one of which contains it. -/
structure Fc where
  b : Q4
  cs : List ℕ
  al : List ℕ
  deriving Inhabited

/-! ## Fixed points and midpoints -/

def fixOK (B : List Q4) (px py f : ℕ) : Bool :=
  bif Nat.ble px SC then bif Nat.ble py SC then
    farBut px px py py T2N f B
  else false else false

def fixF (px py f : ℕ) : Fc := ⟨⟨px, px, py, py⟩, [f], []⟩

/-- Box of the midpoint of two centers. -/
def midB (p q : Q4) : Q4 :=
  ⟨Nat.div (Nat.add p.x0 q.x0) 2, Nat.succ (Nat.div (Nat.add p.x1 q.x1) 2),
    Nat.div (Nat.add p.y0 q.y0) 2, Nat.succ (Nat.div (Nat.add p.y1 q.y1) 2)⟩

def gB (B : List Q4) (k : ℕ) : Q4 := B.getD k default

def farB (b : Q4) (ρ : ℕ) (l : List Q4) : Bool := allFar b.x0 b.x1 b.y0 b.y1 ρ l

/-- No disk but `i`, `j` reaches the midpoint of the centers `i`, `j`. -/
def midOK (B : List Q4) (i j : ℕ) : Bool :=
  bif Nat.blt i 13 then bif Nat.blt j 13 then
    farB (midB (gB B i) (gB B j)) T2N (rest (fun m => bif Nat.beq m i then true else Nat.beq m j) 0 B)
  else false else false

def midF (B : List Q4) (i j : ℕ) : Fc := ⟨midB (gB B i) (gB B j), [i, j], []⟩

/-! ## Side witnesses -/

/-- A symmetry of the square: swap the coordinates if `sw`, then reflect `x` if `fx` and `y` if `fy`. -/
structure Tr where
  sw : Bool
  fx : Bool
  fy : Bool
  deriving Inhabited

def flX (b : Bool) (q : Q4) : Q4 := bif b then ⟨Nat.sub SC q.x1, Nat.sub SC q.x0, q.y0, q.y1⟩ else q
def flY (b : Bool) (q : Q4) : Q4 := bif b then ⟨q.x0, q.x1, Nat.sub SC q.y1, Nat.sub SC q.y0⟩ else q
def swQ (b : Bool) (q : Q4) : Q4 := bif b then ⟨q.y0, q.y1, q.x0, q.x1⟩ else q

/-- Box of the image under the symmetry. -/
def Tr.box (T : Tr) (q : Q4) : Q4 := flY T.fy (flX T.fx (swQ T.sw q))
/-- Box of the image under the inverse symmetry. -/
def Tr.ibox (T : Tr) (q : Q4) : Q4 := swQ T.sw (flX T.fx (flY T.fy q))

/-- Images of the boxes that come within `RRN` of the bottom side. -/
def near0 (T : Tr) : List Q4 → List Q4
  | [] => []
  | q :: l => bif Nat.ble RRN (T.box q).y0 then near0 T l else T.box q :: near0 T l

/-- Side-step data: symmetry, chain disk `k`, next disk `cm`, index `qf` of the start fact, output range
`[x0, x1]`, radius pieces `(ρb, wmin, wmax)`. -/
structure SideD where
  tr : Tr
  k : ℕ
  cm : ℕ
  qf : ℕ
  x0 : ℕ
  x1 : ℕ
  ps : List (ℕ × ℕ × ℕ)

/-- `max a b`. -/
def mxN (a b : ℕ) : ℕ := bif Nat.ble a b then b else a

/-- One radius piece `ρa ≤ r² ≤ ρb`; `K` is the image box of disk `k`, `klo` the least start coordinate. -/
def sidePc (d : SideD) (K : Q4) (klo ρa ρb wmin wmax : ℕ) (l : List Q4) : Bool :=
  bif (bif Nat.beq wmin 0 then true else Nat.ble (Nat.add (Nat.pow wmin 2) (Nat.pow K.y1 2)) ρa) then
  bif Nat.ble ρb (Nat.add (Nat.pow wmax 2) (Nat.pow K.y0 2)) then
  bif Nat.blt (Nat.add K.x1 wmax) (mxN klo (Nat.add K.x0 wmin)) then true else
  bif Nat.blt (Nat.add K.x1 wmax) SC then
  bif Nat.ble d.x0 (mxN klo (Nat.add K.x0 wmin)) then
  bif Nat.ble (Nat.add K.x1 wmax) d.x1 then
    allFar (mxN klo (Nat.add K.x0 wmin)) (Nat.add K.x1 wmax) 0 0 ρb l
  else false else false else false else false else false

def sideRun (d : SideD) (K : Q4) (klo : ℕ) (l : List Q4) : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | ρa, [] => Nat.ble T2N ρa
  | ρa, p :: ps => bif sidePc d K klo ρa p.1 p.2.1 p.2.2 l then sideRun d K klo l p.1 ps else false

def sideOK (B : List Q4) (F : List Fc) (d : SideD) : Bool :=
  bif elemN d.k (F.getD d.qf default).cs then
  bif Nat.beq (d.tr.box (F.getD d.qf default).b).y1 0 then
    sideRun d (d.tr.box (gB B d.k)) (d.tr.box (F.getD d.qf default).b).x0
      (near0 d.tr (rest (fun m => bif Nat.beq m d.k then true else Nat.beq m d.cm) 0 B)) RLN d.ps
  else false else false

def sideF (d : SideD) : Fc := ⟨d.tr.ibox ⟨d.x0, d.x1, 0, 0⟩, [d.k, d.cm], []⟩

/-! ## Lens tips -/

/-- Bisection tree of a tip step: `xx` the two disks do not meet, `lf ml mh` a cell with `ml ≤ 2^16 μ ≤ mh`, `ev`
an inner cell that removes far disks, `sp q` halves `x_i`, `y_i`, `x_j`, `y_j`, `r²` (`q = 0, …, 4`). -/
inductive TT
  | xx
  | lf (ml mh : ℕ)
  | ev (ml mh : ℕ) (t : TT)
  | sp (q : ℕ) (l r : TT)

/-! The two centers are `(a, b)`, `(c, d)` and the tip is `((a + c)/2 + μ (d - b), (b + d)/2 - μ (c - a))`. -/

def tX0 (a0 b1 c0 d0 ml mh : ℕ) : ℕ :=
  Nat.shiftRight (Nat.sub (Nat.add (Nat.mul 65536 (Nat.add a0 c0)) (Nat.mul 2 (Nat.mul ml (Nat.sub d0 b1))))
    (Nat.mul 2 (Nat.mul mh (Nat.sub b1 d0)))) 17
def tX1 (a1 b0 c1 d1 ml mh : ℕ) : ℕ :=
  Nat.succ (Nat.shiftRight (Nat.sub (Nat.add (Nat.mul 65536 (Nat.add a1 c1)) (Nat.mul 2 (Nat.mul mh (Nat.sub d1 b0))))
    (Nat.mul 2 (Nat.mul ml (Nat.sub b0 d1)))) 17)
def tY0 (a0 b0 c1 d0 ml mh : ℕ) : ℕ :=
  Nat.shiftRight (Nat.sub (Nat.add (Nat.mul 65536 (Nat.add b0 d0)) (Nat.mul 2 (Nat.mul ml (Nat.sub a0 c1))))
    (Nat.mul 2 (Nat.mul mh (Nat.sub c1 a0)))) 17
def tY1 (a1 b1 c0 d1 ml mh : ℕ) : ℕ :=
  Nat.succ (Nat.shiftRight (Nat.sub (Nat.add (Nat.mul 65536 (Nat.add b1 d1)) (Nat.mul 2 (Nat.mul mh (Nat.sub a1 c0))))
    (Nat.mul 2 (Nat.mul ml (Nat.sub c0 a1)))) 17)

def l2lo (a0 a1 b0 b1 c0 c1 d0 d1 : ℕ) : ℕ :=
  Nat.add (Nat.pow (Nat.add (Nat.sub c0 a1) (Nat.sub a0 c1)) 2) (Nat.pow (Nat.add (Nat.sub d0 b1) (Nat.sub b0 d1)) 2)
def l2hi (a0 a1 b0 b1 c0 c1 d0 d1 : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.pow (Nat.sub c1 a0) 2) (Nat.pow (Nat.sub a1 c0) 2))
    (Nat.add (Nat.pow (Nat.sub d1 b0) 2) (Nat.pow (Nat.sub b1 d0) 2))

/-- `ml ≤ 2^16 μ ≤ mh` for `μ² ℓ² = r² - ℓ²/4`, `ρa ≤ r² ≤ ρb`. -/
def muOK (a0 a1 b0 b1 c0 c1 d0 d1 ρa ρb ml mh : ℕ) : Bool :=
  bif Nat.ble (Nat.mul 17179869184 ρb)
      (Nat.mul (l2lo a0 a1 b0 b1 c0 c1 d0 d1) (Nat.add 4294967296 (Nat.mul 4 (Nat.pow mh 2)))) then
    bif Nat.beq ml 0 then true else
      Nat.ble (Nat.mul (l2hi a0 a1 b0 b1 c0 c1 d0 d1) (Nat.add 4294967296 (Nat.mul 4 (Nat.pow ml 2))))
        (Nat.mul 17179869184 ρa)
  else false

def mdN (a b : ℕ) : ℕ := Nat.div (Nat.add a b) 2

/-- The tip lies in the region `R` and is out of reach of the disks `ms`. -/
def runT (R : Q4) : TT → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List Q4 → Bool
  | .xx, a0, a1, b0, b1, c0, c1, d0, d1, _, ρb, _ => Nat.blt (Nat.mul 4 ρb) (l2lo a0 a1 b0 b1 c0 c1 d0 d1)
  | .lf ml mh, a0, a1, b0, b1, c0, c1, d0, d1, ρa, ρb, ms =>
    bif muOK a0 a1 b0 b1 c0 c1 d0 d1 ρa ρb ml mh then
      bif Nat.ble R.x0 (tX0 a0 b1 c0 d0 ml mh) then bif Nat.ble (tX1 a1 b0 c1 d1 ml mh) R.x1 then
      bif Nat.ble R.y0 (tY0 a0 b0 c1 d0 ml mh) then bif Nat.ble (tY1 a1 b1 c0 d1 ml mh) R.y1 then
        allFar (tX0 a0 b1 c0 d0 ml mh) (tX1 a1 b0 c1 d1 ml mh) (tY0 a0 b0 c1 d0 ml mh) (tY1 a1 b1 c0 d1 ml mh) ρb ms
      else false else false else false else false
    else false
  | .ev ml mh t, a0, a1, b0, b1, c0, c1, d0, d1, ρa, ρb, ms =>
    bif muOK a0 a1 b0 b1 c0 c1 d0 d1 ρa ρb ml mh then
      runT R t a0 a1 b0 b1 c0 c1 d0 d1 ρa ρb
        (sift (tX0 a0 b1 c0 d0 ml mh) (tX1 a1 b0 c1 d1 ml mh) (tY0 a0 b0 c1 d0 ml mh) (tY1 a1 b1 c0 d1 ml mh) ρb ms)
    else false
  | .sp q l r, a0, a1, b0, b1, c0, c1, d0, d1, ρa, ρb, ms =>
    match q with
    | 0 => bif runT R l a0 (mdN a0 a1) b0 b1 c0 c1 d0 d1 ρa ρb ms then
        runT R r (mdN a0 a1) a1 b0 b1 c0 c1 d0 d1 ρa ρb ms else false
    | 1 => bif runT R l a0 a1 b0 (mdN b0 b1) c0 c1 d0 d1 ρa ρb ms then
        runT R r a0 a1 (mdN b0 b1) b1 c0 c1 d0 d1 ρa ρb ms else false
    | 2 => bif runT R l a0 a1 b0 b1 c0 (mdN c0 c1) d0 d1 ρa ρb ms then
        runT R r a0 a1 b0 b1 (mdN c0 c1) c1 d0 d1 ρa ρb ms else false
    | 3 => bif runT R l a0 a1 b0 b1 c0 c1 d0 (mdN d0 d1) ρa ρb ms then
        runT R r a0 a1 b0 b1 c0 c1 (mdN d0 d1) d1 ρa ρb ms else false
    | _ => bif runT R l a0 a1 b0 b1 c0 c1 d0 d1 ρa (mdN ρa ρb) ms then
        runT R r a0 a1 b0 b1 c0 c1 d0 d1 (mdN ρa ρb) ρb ms else false

/-- Tip-step data: lens disks `i`, `j` (in the order that puts the tip on the side `μ ≥ 0`), index `qm` of a fact
in both disks, third-disk candidates `al`, region `R`, bisection tree. -/
structure TipD where
  i : ℕ
  j : ℕ
  qm : ℕ
  al : List ℕ
  R : Q4
  t : TT

def tipOK (B : List Q4) (F : List Fc) (d : TipD) : Bool :=
  bif elemN d.i (F.getD d.qm default).cs then bif elemN d.j (F.getD d.qm default).cs then
  bif Nat.ble 1 d.R.x0 then bif Nat.blt d.R.x1 SC then bif Nat.ble 1 d.R.y0 then bif Nat.blt d.R.y1 SC then
    runT d.R d.t (gB B d.i).x0 (gB B d.i).x1 (gB B d.i).y0 (gB B d.i).y1 (gB B d.j).x0 (gB B d.j).x1 (gB B d.j).y0
      (gB B d.j).y1 RLN T2N (rest (fun m => bif Nat.beq m d.i then true else bif Nat.beq m d.j then true else elemN m d.al) 0 B)
  else false else false else false else false else false else false

/-- A fact with one alternative is a plain contact. -/
def mkF (b : Q4) (cs al : List ℕ) : Fc :=
  match al with
  | [a] => ⟨b, a :: cs, []⟩
  | _ => ⟨b, cs, al⟩

def tipF (d : TipD) : Fc := mkF d.R [d.i, d.j] d.al

/-! ## Dual certificates -/

/-- Weight `μ` of a contact and reference difference `(x - 2^18, y - 2^18) · 2^4 / SC` of witness and center. -/
structure Wt where
  μ : ℕ
  x : ℕ
  y : ℕ

/-- Sums of `μ x`, `μ y`, `μ`. -/
structure D3 where
  x : ℕ
  y : ℕ
  m : ℕ

def D3.add (w : Wt) (a : D3) : D3 := ⟨Nat.add (Nat.mul w.μ w.x) a.x, Nat.add (Nat.mul w.μ w.y) a.y, Nat.add w.μ a.m⟩

/-- Add a contact to entry `k`. -/
def addAt (w : Wt) : ℕ → List D3 → List D3
  | _, [] => []
  | 0, a :: l => a.add w :: l
  | k + 1, a :: l => a :: addAt w k l

/-- Add the weights `ws` to the entries `cs`. -/
def addAll : List ℕ → List Wt → List D3 → List D3
  | k :: cs, w :: ws, a => addAll cs ws (addAt w k a)
  | _, _, a => a

/-- Sums over the weights of one witness (as many as there are contacts). -/
def sumV : List ℕ → List Wt → D3 → D3
  | _ :: cs, w :: ws, a => sumV cs ws (a.add w)
  | _, _, a => a
/-- `Σ μ (x² + y²)`. -/
def sumS : List ℕ → List Wt → ℕ → ℕ
  | _ :: cs, w :: ws, s => sumS cs ws (Nat.add (Nat.mul w.μ (Nat.add (Nat.pow w.x 2) (Nat.pow w.y 2))) s)
  | _, _, s => s

/-- `linP v b - linN v b ≤ (v.x - 2^18 v.m) x + (v.y - 2^18 v.m) y` on the box `b`. -/
def linP (v : D3) (b : Q4) : ℕ :=
  Nat.add (Nat.mul (Nat.sub v.x (Nat.mul 262144 v.m)) b.x0) (Nat.mul (Nat.sub v.y (Nat.mul 262144 v.m)) b.y0)
def linN (v : D3) (b : Q4) : ℕ :=
  Nat.add (Nat.mul (Nat.sub (Nat.mul 262144 v.m) v.x) b.x1) (Nat.mul (Nat.sub (Nat.mul 262144 v.m) v.y) b.y1)
/-- The same for the negated form. -/
def linP' (v : D3) (b : Q4) : ℕ :=
  Nat.add (Nat.mul (Nat.sub (Nat.mul 262144 v.m) v.x) b.x0) (Nat.mul (Nat.sub (Nat.mul 262144 v.m) v.y) b.y0)
def linN' (v : D3) (b : Q4) : ℕ :=
  Nat.add (Nat.mul (Nat.sub v.x (Nat.mul 262144 v.m)) b.x1) (Nat.mul (Nat.sub v.y (Nat.mul 262144 v.m)) b.y1)

/-- Disk part of the lower bound (disks without contacts are skipped). -/
def dskP : List D3 → List Q4 → ℕ
  | a :: l, b :: B => bif Nat.beq a.m 0 then dskP l B else Nat.add (linP' a b) (dskP l B)
  | _, _ => 0
def dskN : List D3 → List Q4 → ℕ
  | a :: l, b :: B => bif Nat.beq a.m 0 then dskN l B else Nat.add (linN' a b) (dskN l B)
  | _, _ => 0

def zero13 : List D3 :=
  [⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩,
   ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩]

/-- The dual check: `a` the disk sums so far, `P - N` the witness part of the linear bound, `M` the weights, `V` the sum
of all `μ (x + y)`, `S` the sum of all `μ (x² + y²)`. -/
def dualRun (B : List Q4) : List Fc → List (List Wt) → List D3 → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | f :: F, w :: W, a, P, N, M, V, S =>
    match w with
    | [] => dualRun B F W a P N M V S
    | _ :: _ =>
      dualRun B F W (addAll f.cs w a) (Nat.add P (linP (sumV f.cs w ⟨0, 0, 0⟩) f.b))
        (Nat.add N (linN (sumV f.cs w ⟨0, 0, 0⟩) f.b)) (Nat.add M (sumV f.cs w ⟨0, 0, 0⟩).m)
        (Nat.add V (Nat.add (sumV f.cs w ⟨0, 0, 0⟩).x (sumV f.cs w ⟨0, 0, 0⟩).y)) (sumS f.cs w S)
  | _, _, a, P, N, M, V, S =>
    Nat.blt (Nat.add (Nat.add (Nat.mul 41370527744000 M) (Nat.mul 256 S)) (Nat.mul 32 (Nat.add N (dskN a B))))
      (Nat.add (Nat.mul 32 (Nat.add P (dskP a B))) (Nat.mul 134217728 V))

/-! ## Certificates -/

inductive Stp
  | fix (px py f : ℕ)
  | mid (i j : ℕ)
  | side (d : SideD)
  | tip (d : TipD)

def Stp.ok (B : List Q4) (F : List Fc) : Stp → Bool
  | .fix px py f => fixOK B px py f
  | .mid i j => midOK B i j
  | .side d => sideOK B F d
  | .tip d => tipOK B F d

def Stp.out (B : List Q4) : Stp → Fc
  | .fix px py f => fixF px py f
  | .mid i j => midF B i j
  | .side d => sideF d
  | .tip d => tipF d

/-- Leaf certificate.  Facts are numbered from the last derived one; the anchors come after all derived facts. -/
inductive LC
  | dual (W : List (List Wt))
  | step (s : Stp) (c : LC)
  | split (q : ℕ) (c1 c2 : LC)

def chkL (B : List Q4) : LC → List Fc → Bool
  | .dual W, F => dualRun B F W zero13 0 0 0 0 0
  | .step s c, F => bif s.ok B F then chkL B c (s.out B :: F) else false
  | .split q c1 c2, F =>
    match (F.getD q default).al with
    | a :: l => bif chkL B c1 (⟨(F.getD q default).b, a :: (F.getD q default).cs, []⟩ :: F) then
        chkL B c2 (mkF (F.getD q default).b (F.getD q default).cs l :: F) else false
    | [] => false

/-! ## Contractions -/

/-- A disk of center in `q` that contains `(px, py)`: the bound `v` of side `j` (`0, 1` for `x0, x1`, `2, 3` for
`y0, y1`) is valid. -/
def conOK (q : Q4) (px py j v : ℕ) : Bool :=
  match j with
  | 0 => bif Nat.ble v px then Nat.ble T2N (Nat.add (Nat.pow (Nat.sub px v) 2)
      (Nat.pow (Nat.add (Nat.sub py q.y1) (Nat.sub q.y0 py)) 2)) else false
  | 1 => bif Nat.ble px v then Nat.ble T2N (Nat.add (Nat.pow (Nat.sub v px) 2)
      (Nat.pow (Nat.add (Nat.sub py q.y1) (Nat.sub q.y0 py)) 2)) else false
  | 2 => bif Nat.ble v py then Nat.ble T2N (Nat.add (Nat.pow (Nat.sub py v) 2)
      (Nat.pow (Nat.add (Nat.sub px q.x1) (Nat.sub q.x0 px)) 2)) else false
  | _ => bif Nat.ble py v then Nat.ble T2N (Nat.add (Nat.pow (Nat.sub v py) 2)
      (Nat.pow (Nat.add (Nat.sub px q.x1) (Nat.sub q.x0 px)) 2)) else false

def setS (q : Q4) (j v : ℕ) : Q4 :=
  match j with
  | 0 => ⟨v, q.x1, q.y0, q.y1⟩
  | 1 => ⟨q.x0, v, q.y0, q.y1⟩
  | 2 => ⟨q.x0, q.x1, v, q.y1⟩
  | _ => ⟨q.x0, q.x1, q.y0, v⟩

def setB (q : Q4) : ℕ → List Q4 → List Q4
  | _, [] => []
  | 0, _ :: l => q :: l
  | k + 1, a :: l => a :: setB q k l

/-- The anchors `(a, b) / 100000` in scaled units (`128 a`, `128 b`). -/
def ancN : List (ℕ × ℕ) :=
  [(12800000, 8533376), (5120000, 12800000), (5120000, 4266624), (10240000, 4266624), (0, 4266624),
   (7680000, 8533376), (2560000, 8533376), (12800000, 0), (7680000, 0), (2560000, 0), (10240000, 12800000),
   (0, 12800000)]

/-- Contractions of one disk `f` by one point: an anchor (`an`) or a point that no other disk reaches. -/
structure Gp where
  an : Bool
  f : ℕ
  px : ℕ
  py : ℕ
  cs : List (ℕ × ℕ)

/-- Apply the contractions `cs` of the point `(px, py)` to `q` and continue. -/
def runC (px py : ℕ) (k : Q4 → Bool) : List (ℕ × ℕ) → Q4 → Bool
  | [], q => k q
  | c :: cs, q => bif conOK q px py c.1 c.2 then runC px py k cs (setS q c.1 c.2) else false

def Gp.run (g : Gp) (k : List Q4 → Bool) (B : List Q4) : Bool :=
  match g.an with
  | true => bif Nat.blt g.f 12 then
      runC (ancN.getD g.f (0, 0)).1 (ancN.getD g.f (0, 0)).2 (fun q => k (setB q g.f B)) g.cs (gB B g.f) else false
  | false => bif fixOK B g.px g.py g.f then runC g.px g.py (fun q => k (setB q g.f B)) g.cs (gB B g.f) else false

def runG (k : List Q4 → Bool) : List Gp → List Q4 → Bool
  | [], B => k B
  | g :: gs, B => g.run (runG k gs) B

/-! ## Terminal tests of a tree node -/

/-- No disk reaches `(px, py)`. -/
def uncOK (B : List Q4) (px py : ℕ) : Bool :=
  bif Nat.ble px SC then bif Nat.ble py SC then allFar px px py py T2N B else false else false

/-- Two points at distance more than `2 r` that only the free disk can reach. -/
def pigOK (B : List Q4) (x1 y1 x2 y2 : ℕ) : Bool :=
  bif fixOK B x1 y1 12 then bif fixOK B x2 y2 12 then
    Nat.blt (Nat.mul 4 T2N) (Nat.add (Nat.pow (Nat.add (Nat.sub x1 x2) (Nat.sub x2 x1)) 2)
      (Nat.pow (Nat.add (Nat.sub y1 y2) (Nat.sub y2 y1)) 2))
  else false else false

def empOK (q : Q4) : Bool := bif Nat.blt q.x1 q.x0 then true else Nat.blt q.y1 q.y0

/-- Anchor `k` is out of reach of its disk. -/
def ancFar (B : List Q4) (k : ℕ) : Bool :=
  bif Nat.blt k 12 then
    far4 (ancN.getD k (0, 0)).1 (ancN.getD k (0, 0)).1 (ancN.getD k (0, 0)).2 (ancN.getD k (0, 0)).2 T2N (gB B k)
  else false

def leQ (a b : Q4) : Bool :=
  bif Nat.ble b.x0 a.x0 then bif Nat.ble a.x1 b.x1 then bif Nat.ble b.y0 a.y0 then Nat.ble a.y1 b.y1
  else false else false else false

def leB : List Q4 → List Q4 → Bool
  | [], [] => true
  | a :: A, b :: B => bif leQ a b then leB A B else false
  | _, _ => false

/-- The anchor facts. -/
def ancF : List Fc :=
  [⟨⟨12800000, 12800000, 8533376, 8533376⟩, [0], []⟩,
   ⟨⟨5120000, 5120000, 12800000, 12800000⟩, [1], []⟩,
   ⟨⟨5120000, 5120000, 4266624, 4266624⟩, [2], []⟩,
   ⟨⟨10240000, 10240000, 4266624, 4266624⟩, [3], []⟩,
   ⟨⟨0, 0, 4266624, 4266624⟩, [4], []⟩,
   ⟨⟨7680000, 7680000, 8533376, 8533376⟩, [5], []⟩,
   ⟨⟨2560000, 2560000, 8533376, 8533376⟩, [6], []⟩,
   ⟨⟨12800000, 12800000, 0, 0⟩, [7], []⟩,
   ⟨⟨7680000, 7680000, 0, 0⟩, [8], []⟩,
   ⟨⟨2560000, 2560000, 0, 0⟩, [9], []⟩,
   ⟨⟨10240000, 10240000, 12800000, 12800000⟩, [10], []⟩,
   ⟨⟨0, 0, 12800000, 12800000⟩, [11], []⟩]

inductive Tm
  | m (c : LC)
  | w (px py : ℕ)
  | p (x1 y1 x2 y2 : ℕ)
  | e (f : ℕ)
  | n (k : ℕ)
  | y
  | z (j : ℕ)
  | x (j : ℕ)

/-- Terminal test; `A` the acceptance boxes, `L` the boxes proved elsewhere. -/
def Tm.ok (A L : List (List Q4)) (B : List Q4) : Tm → Bool
  | .m c => chkL B c ancF
  | .w px py => uncOK B px py
  | .p x1 y1 x2 y2 => pigOK B x1 y1 x2 y2
  | .e f => bif Nat.blt f 13 then empOK (gB B f) else false
  | .n k => ancFar B k
  | .y => Nat.blt SC (Nat.mul 2 (gB B 12).x0)
  | .z j => leB B (A.getD j [])
  | .x j => leB B (L.getD j [])

/-! ## Decoders (no proof needed: whatever they return is checked) -/

/-- Field of `w` bits (`W = 2^w`) at bit `s`. -/
def fd (n s W : ℕ) : ℕ := Nat.mod (Nat.shiftRight n s) W

/-- Bisection tree: tag 3 bits (`0` xx, `1` lf, `2` ev, `3 + q` split), `ml`, `mh` 22 bits, length of the left part 18 bits. -/
def decT : ℕ → ℕ → TT
  | 0, _ => .xx
  | k + 1, n =>
    match Nat.mod n 8 with
    | 0 => .xx
    | 1 => .lf (fd n 3 4194304) (Nat.shiftRight n 25)
    | 2 => .ev (fd n 3 4194304) (fd n 25 4194304) (decT k (Nat.shiftRight n 47))
    | q + 3 => .sp q (decT k (Nat.mod (Nat.shiftRight n 21) (Nat.pow 2 (fd n 3 262144))))
        (decT k (Nat.shiftRight n (Nat.add 21 (fd n 3 262144))))

def decAl : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, n => Nat.mod n 16 :: decAl k (Nat.shiftRight n 4)

def decPs : ℕ → ℕ → List (ℕ × ℕ × ℕ)
  | 0, _ => []
  | k + 1, n => (Nat.mod n 8796093022208, fd n 43 16777216, fd n 67 16777216) :: decPs k (Nat.shiftRight n 91)

def decWs : ℕ → ℕ → List Wt
  | 0, _ => []
  | k + 1, n => ⟨Nat.mod n 1048576, fd n 20 524288, fd n 39 524288⟩ :: decWs k (Nat.shiftRight n 58)

def decW : ℕ → ℕ → List (List Wt)
  | 0, _ => []
  | k + 1, n => decWs (Nat.mod n 16) (Nat.shiftRight n 4) ::
      decW k (Nat.shiftRight n (Nat.add 4 (Nat.mul 58 (Nat.mod n 16))))

def b2 (n s : ℕ) : Bool := Nat.beq (fd n s 2) 1

def decQ (n s : ℕ) : Q4 :=
  ⟨fd n s 16777216, fd n (Nat.add s 24) 16777216, fd n (Nat.add s 48) 16777216, fd n (Nat.add s 72) 16777216⟩

/-- Leaf certificate: tag 3 bits, then the fields of the step, then the rest. -/
def decL : ℕ → ℕ → LC
  | 0, _ => .dual []
  | k + 1, n =>
    match Nat.mod n 8 with
    | 0 => .dual (decW (fd n 3 128) (Nat.shiftRight n 10))
    | 1 => .step (.fix (fd n 3 16777216) (fd n 27 16777216) (fd n 51 16)) (decL k (Nat.shiftRight n 55))
    | 2 => .step (.mid (fd n 3 16) (fd n 7 16)) (decL k (Nat.shiftRight n 11))
    | 3 => .step (.side ⟨⟨b2 n 3, b2 n 4, b2 n 5⟩, fd n 6 16, fd n 10 16, fd n 14 128, fd n 21 16777216, fd n 45 16777216,
          decPs (fd n 69 16) (Nat.shiftRight n 73)⟩)
        (decL k (Nat.shiftRight n (Nat.add 73 (Nat.mul 91 (fd n 69 16)))))
    | 4 => .step (.tip ⟨fd n 3 16, fd n 7 16, fd n 11 128, decAl (fd n 18 16) (Nat.shiftRight n 22), decQ n 78,
          decT 100 (Nat.mod (Nat.shiftRight n 192) (Nat.pow 2 (fd n 174 262144)))⟩)
        (decL k (Nat.shiftRight n (Nat.add 192 (fd n 174 262144))))
    | _ => .split (fd n 3 128) (decL k (Nat.mod (Nat.shiftRight n 28) (Nat.pow 2 (fd n 10 262144))))
        (decL k (Nat.shiftRight n (Nat.add 28 (fd n 10 262144))))

def decCs : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | k + 1, n => (Nat.mod n 4, fd n 2 16777216) :: decCs k (Nat.shiftRight n 26)

/-- Contraction groups: anchor flag, disk 4 bits, number of sides 3 bits, point `2 · 24` bits (absent for anchors),
sides `2 + 24` bits. -/
def decG : ℕ → ℕ → List Gp
  | 0, _ => []
  | k + 1, n =>
    match b2 n 0 with
    | true => ⟨true, fd n 1 16, 0, 0, decCs (fd n 5 8) (Nat.shiftRight n 8)⟩ ::
        decG k (Nat.shiftRight n (Nat.add 8 (Nat.mul 26 (fd n 5 8))))
    | false => ⟨false, fd n 1 16, fd n 8 16777216, fd n 32 16777216, decCs (fd n 5 8) (Nat.shiftRight n 56)⟩ ::
        decG k (Nat.shiftRight n (Nat.add 56 (Nat.mul 26 (fd n 5 8))))

/-- Terminal test of a node code: tag 3 bits, number of groups 8 bits, length of the groups 15 bits, groups, payload. -/
def decTm (t n : ℕ) : Tm :=
  match t with
  | 0 => .m (decL 200 n)
  | 1 => .w (fd n 0 16777216) (fd n 24 16777216)
  | 2 => .p (fd n 0 16777216) (fd n 24 16777216) (fd n 48 16777216) (fd n 72 16777216)
  | 3 => .e n
  | 4 => .n n
  | 5 => .y
  | 6 => .z n
  | _ => .x n

def decGs (c : ℕ) : List Gp := decG (fd c 3 256) (Nat.mod (Nat.shiftRight c 26) (Nat.pow 2 (fd c 11 32768)))
def payl (c : ℕ) : ℕ := Nat.shiftRight c (Nat.add 26 (fd c 11 32768))

/-- Box list: `13 · 4` fields of 24 bits. -/
def decB : ℕ → ℕ → List Q4
  | 0, _ => []
  | k + 1, n => decQ n 0 :: decB k (Nat.shiftRight n 96)

/-! ## The tree -/

/-- Node codes: `s c l r` contracts and splits, `t c` contracts and applies a terminal test. -/
inductive FT
  | s (c : ℕ) (l r : FT)
  | t (c : ℕ)

/-- Lower and upper part of a box at side pair `q` (`2 k` for `x`, `2 k + 1` for `y` of disk `k`), value `m`. -/
def splL (B : List Q4) (k d m : ℕ) : List Q4 :=
  match d with
  | 0 => setB (setS (gB B k) 1 m) k B
  | _ => setB (setS (gB B k) 3 m) k B
def splR (B : List Q4) (k d m : ℕ) : List Q4 :=
  match d with
  | 0 => setB (setS (gB B k) 0 m) k B
  | _ => setB (setS (gB B k) 2 m) k B

def runN (A L : List (List Q4)) : FT → List Q4 → Bool
  | .s c l r, B => runG (fun B' =>
      bif runN A L l (splL B' (fd (payl c) 1 16) (fd (payl c) 0 2) (Nat.shiftRight (payl c) 5)) then
        runN A L r (splR B' (fd (payl c) 1 16) (fd (payl c) 0 2) (Nat.shiftRight (payl c) 5)) else false) (decGs c) B
  | .t c, B => runG (fun B' => (decTm (Nat.mod c 8) (payl c)).ok A L B') (decGs c) B

end P13.FF

/-! ===== part `leaf/parts/L2_geo.lean` (sha256 d5ff58c6438b8d88...) ===== -/

-- Ported from Research/ExactOptimalityP16/leaf/parts/L2_geo.lean by leaf/port_leaf.py, 2026-12-24.
/-!
# Far-field checker (p = 13): geometry in scaled coordinates

The centers are given as `C : ℕ → Pt` (indices below `13`) in the square `SQ = [0, SC]²`, and `ρ` is the scaled squared
radius (`Cfg`).  Gap tests of boxes (`far4_sound`, …), limit coverage (`forcedS`), chord ends (`chordS`), lens tips
(`lensS`) and the symmetries of the square.

`forcedS`, `chordS`, `lensS`, `far_of_lt`, `far_of_exit`, `ev_unitS` are adapted from
`Research/ExactOptimalityP12/leaf/parts/N_gen.lean` (`forced`, `chord_end_h`, `lens_tip`, …) and `Tr` from `L2_geo.lean`
there (own code), restated for the square `[0, SC]²` and a squared radius `ρ`.

No `sorry`, no `admit`, no `axiom`, no `native_decide`.
-/

namespace P13.FF

open Set Filter Topology

/-! ## Booleans and casts -/

lemma bif_and {c x : Bool} : (bif c then x else false) = true ↔ c = true ∧ x = true := by cases c <;> simp
lemma bif_or {c x : Bool} : (bif c then true else x) = true ↔ c = true ∨ x = true := by cases c <;> simp

lemma bif_false {c x : Bool} : (bif c then true else x) = false ↔ c = false ∧ x = false := by cases c <;> simp
lemma beq_ne {a b : ℕ} (h : ¬ a = b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h

lemma SC_pos : (0 : ℝ) < (SC : ℝ) := by norm_num [SC]

/-! ## The scaled configuration -/

/-- The square `[0, SC]²`. -/
def SQ : Set Pt := {x | 0 ≤ x.1 ∧ x.1 ≤ (SC : ℝ) ∧ 0 ≤ x.2 ∧ x.2 ≤ (SC : ℝ)}

/-- Scaled anchor `k`. -/
def ancP (k : ℕ) : Pt := (((ancN.getD k (0, 0)).1 : ℝ), ((ancN.getD k (0, 0)).2 : ℝ))

/-- A normalized labeled covering in scaled coordinates, with `ρ = SC² r²` in the range of the far field. -/
structure Cfg (C : ℕ → Pt) (ρ : ℝ) : Prop where
  cov : ∀ P ∈ SQ, ∃ k, k < 13 ∧ sqd P (C k) ≤ ρ
  mem : ∀ k, k < 13 → C k ∈ SQ
  lo : (RLN : ℝ) ≤ ρ
  hi : ρ ≤ (T2N : ℝ)
  anc : ∀ k, k < 12 → sqd (ancP k) (C k) ≤ ρ
  tri : 2 * (C 12).1 ≤ (SC : ℝ)

/-- The point lies in the box. -/
def InQ (q : Q4) (P : Pt) : Prop := (q.x0 : ℝ) ≤ P.1 ∧ P.1 ≤ (q.x1 : ℝ) ∧ (q.y0 : ℝ) ≤ P.2 ∧ P.2 ≤ (q.y1 : ℝ)

/-- The box list contains the centers. -/
def BoxOK (B : List Q4) (C : ℕ → Pt) : Prop := B.length = 13 ∧ ∀ k, k < 13 → InQ (gB B k) (C k)

/-! ## Gap tests -/

lemma sub_cast_le {a b : ℕ} {x : ℝ} (h0 : 0 ≤ x) (h : (a : ℝ) - b ≤ x) : ((a - b : ℕ) : ℝ) ≤ x := by
  rcases le_total b a with h' | h'
  · rw [Nat.cast_sub h']; exact h
  · rw [Nat.sub_eq_zero_of_le h']; simpa using h0

lemma sub_cast_ge (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  rcases le_total b a with h' | h'
  · rw [Nat.cast_sub h']
  · rw [Nat.sub_eq_zero_of_le h']; have : (a : ℝ) ≤ b := by exact_mod_cast h'
    push_cast; linarith

lemma gap_sq (X0 X1 a0 a1 : ℕ) (u v : ℝ) (h1 : X0 = 0 ∨ (X0 : ℝ) ≤ u) (h2 : u ≤ X1) (h3 : (a0 : ℝ) ≤ v)
    (h4 : v ≤ a1) : (((X0 - a1) + (a0 - X1) : ℕ) : ℝ) ^ 2 ≤ (u - v) ^ 2 := by
  have key : (((X0 - a1) + (a0 - X1) : ℕ) : ℝ) ≤ |u - v| := by
    push_cast
    have g2 : ((a0 - X1 : ℕ) : ℝ) ≤ |u - v| := sub_cast_le (abs_nonneg _) (le_trans (by linarith) (neg_le_abs (u - v)))
    rcases le_total X0 a1 with h | h
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_add]
      exact g2
    · rcases h1 with rfl | h1
      · rw [Nat.zero_sub, Nat.cast_zero, zero_add]
        exact g2
      · have h' : (a1 : ℝ) ≤ X0 := by exact_mod_cast h
        have h5 : a0 ≤ X1 := by
          have : (a0 : ℝ) ≤ X1 := by linarith
          exact_mod_cast this
        rw [Nat.sub_eq_zero_of_le h5, Nat.cast_zero, add_zero]
        exact sub_cast_le (abs_nonneg _) (le_trans (by linarith) (le_abs_self (u - v)))
  have h0 : (0 : ℝ) ≤ (((X0 - a1) + (a0 - X1) : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [← sq_abs (u - v)]
  exact pow_le_pow_left₀ h0 key 2

/-- The point lies in the box, where a lower bound `0` says nothing. -/
def InW (X0 X1 Y0 Y1 : ℕ) (P : Pt) : Prop :=
  (X0 = 0 ∨ (X0 : ℝ) ≤ P.1) ∧ P.1 ≤ (X1 : ℝ) ∧ (Y0 = 0 ∨ (Y0 : ℝ) ≤ P.2) ∧ P.2 ≤ (Y1 : ℝ)

lemma far4_soundW {X0 X1 Y0 Y1 ρ : ℕ} {q : Q4} (h : far4 X0 X1 Y0 Y1 ρ q = true) {P c : Pt}
    (hP : InW X0 X1 Y0 Y1 P) (hc : InQ q c) : (ρ : ℝ) < sqd P c := by
  have h1 : ρ < ((X0 - q.x1) + (q.x0 - X1)) ^ 2 + ((Y0 - q.y1) + (q.y0 - Y1)) ^ 2 := by
    simpa [far4] using h
  have h2 : (ρ : ℝ) < (((X0 - q.x1) + (q.x0 - X1) : ℕ) : ℝ) ^ 2 + (((Y0 - q.y1) + (q.y0 - Y1) : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast h1
  obtain ⟨a1, a2, a3, a4⟩ := hP
  obtain ⟨b1, b2, b3, b4⟩ := hc
  have g1 := gap_sq X0 X1 q.x0 q.x1 P.1 c.1 a1 a2 b1 b2
  have g2 := gap_sq Y0 Y1 q.y0 q.y1 P.2 c.2 a3 a4 b3 b4
  unfold sqd
  linarith

lemma far4_sound {X0 X1 Y0 Y1 ρ : ℕ} {q : Q4} (h : far4 X0 X1 Y0 Y1 ρ q = true) {P c : Pt}
    (hP : InQ ⟨X0, X1, Y0, Y1⟩ P) (hc : InQ q c) : (ρ : ℝ) < sqd P c :=
  far4_soundW h ⟨Or.inr hP.1, hP.2.1, Or.inr hP.2.2.1, hP.2.2.2⟩ hc

lemma allFar_sound {X0 X1 Y0 Y1 ρ : ℕ} : ∀ {l : List Q4}, allFar X0 X1 Y0 Y1 ρ l = true →
    ∀ q ∈ l, far4 X0 X1 Y0 Y1 ρ q = true
  | [], _, q, hq => absurd hq (by simp)
  | a :: l, h, q, hq => by
    rw [allFar, bif_and] at h
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h.1
    · exact allFar_sound h.2 q hq

lemma farBut_sound {X0 X1 Y0 Y1 ρ : ℕ} : ∀ {l : List Q4} {f : ℕ}, farBut X0 X1 Y0 Y1 ρ f l = true →
    ∀ m, m ≠ f → m < l.length → far4 X0 X1 Y0 Y1 ρ (l.getD m default) = true
  | [], _, _, m, _, hm => absurd hm (by simp)
  | a :: l, 0, h, m, hf, hm => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hf
    have hn : n < l.length := by simpa using hm
    have : (a :: l).getD (n + 1) default = l[n] := by simp [List.getD, hn]
    rw [Nat.succ_eq_add_one, this]
    exact allFar_sound (by simpa [farBut] using h) _ (List.getElem_mem hn)
  | a :: l, f + 1, h, m, hf, hm => by
    rw [farBut, bif_and] at h
    cases m with
    | zero => simpa using h.1
    | succ n =>
      have := farBut_sound h.2 n (fun e => hf (by rw [e])) (by simpa using hm)
      simpa using this

lemma sift_sound {X0 X1 Y0 Y1 ρ : ℕ} : ∀ {l : List Q4}, ∀ q ∈ l,
    far4 X0 X1 Y0 Y1 ρ q = true ∨ q ∈ sift X0 X1 Y0 Y1 ρ l
  | [], q, hq => absurd hq (by simp)
  | a :: l, q, hq => by
    rcases List.mem_cons.mp hq with rfl | hq'
    · cases e : far4 X0 X1 Y0 Y1 ρ q
      · right; simp [sift, e]
      · left; rfl
    · rcases sift_sound q hq' with h | h
      · exact Or.inl h
      · right
        rw [sift]
        cases far4 X0 X1 Y0 Y1 ρ a
        · exact List.mem_cons_of_mem _ h
        · exact h

lemma rest_sound {sk : ℕ → Bool} : ∀ {l : List Q4} {k m : ℕ}, m < l.length → sk (k + m) = false →
    l.getD m default ∈ rest sk k l
  | [], _, _, h, _ => absurd h (by simp)
  | a :: l, k, 0, _, hs => by
    have hs' : sk k = false := by simpa using hs
    simp [rest, hs']
  | a :: l, k, m + 1, h, hs => by
    have h1 : l.getD m default ∈ rest sk (k + 1) l :=
      rest_sound (by simpa using h) (by rw [show k + 1 + m = k + (m + 1) by ring]; exact hs)
    have h2 : (a :: l).getD (m + 1) default = l.getD m default := by simp
    rw [h2, rest]
    cases sk k
    · exact List.mem_cons_of_mem _ h1
    · exact h1

lemma elemN_sound {k : ℕ} : ∀ {l : List ℕ}, elemN k l = true ↔ k ∈ l
  | [] => by simp [elemN]
  | a :: l => by
    rw [elemN, bif_or, elemN_sound, List.mem_cons]
    simp

/-! ## Small moves (adapted from `N_gen.lean`, p = 12) -/

theorem sqd_mv (z v w : Pt) (t : ℝ) :
    sqd (mv z v t) w = sqd z w + t * (2 * ((z.1 - w.1) * v.1 + (z.2 - w.2) * v.2) +
      t * (v.1 ^ 2 + v.2 ^ 2)) := by
  unfold sqd mv; ring

theorem continuous_sqd_mv (z v w : Pt) : Continuous fun t : ℝ => sqd (mv z v t) w := by
  unfold sqd mv; fun_prop

theorem far_of_lt (P v c : Pt) (s : ℝ) (h : s < sqd P c) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), s < sqd (mv P v ε) c := by
  have hcont := (continuous_sqd_mv P v c).continuousAt (x := 0)
  have h0 : s < sqd (mv P v 0) c := by simpa [mv] using h
  exact (continuousAt_const.eventually_lt hcont h0).filter_mono nhdsWithin_le_nhds

theorem far_of_exit (P v c : Pt) (s : ℝ) (h : s ≤ sqd P c)
    (hd : 0 ≤ (P.1 - c.1) * v.1 + (P.2 - c.2) * v.2) (hv : 0 < v.1 ^ 2 + v.2 ^ 2) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), s < sqd (mv P v ε) c := by
  apply eventually_nhdsWithin_of_forall
  intro ε hε
  have hε' : (0 : ℝ) < ε := hε
  rw [sqd_mv]
  have h2 : 0 < 2 * ((P.1 - c.1) * v.1 + (P.2 - c.2) * v.2) + ε * (v.1 ^ 2 + v.2 ^ 2) := by
    nlinarith [mul_pos hε' hv]
  nlinarith [mul_pos hε' h2]

theorem ev_unitS (c d S : ℝ) (h0 : 0 < c ∨ (c = 0 ∧ 0 ≤ d)) (h1 : c < S) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ c + ε * d ∧ c + ε * d ≤ S := by
  have hc : Continuous fun ε : ℝ => c + ε * d := by fun_prop
  have e0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ c + ε * d := by
    rcases h0 with h | ⟨rfl, hd⟩
    · have h' : (fun _ : ℝ => (0 : ℝ)) 0 < (fun ε : ℝ => c + ε * d) 0 := by simpa using h
      exact ((continuousAt_const.eventually_lt hc.continuousAt h').filter_mono
        nhdsWithin_le_nhds).mono fun ε hε => hε.le
    · exact eventually_nhdsWithin_of_forall fun ε hε => by
        have : (0 : ℝ) < ε := hε
        nlinarith
  have e1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), c + ε * d ≤ S := by
    have h' : (fun ε : ℝ => c + ε * d) 0 < (fun _ : ℝ => S) 0 := by simpa using h1
    exact ((hc.continuousAt.eventually_lt continuousAt_const h').filter_mono
      nhdsWithin_le_nhds).mono fun ε hε => hε.le
  exact e0.and e1

/-- **Limit coverage.**  If the moved points `P + ε v` lie in the square and avoid, for small `ε > 0`, every disk outside
`A`, then a disk of `A` contains `P`. -/
theorem forcedS {C : ℕ → Pt} {ρ : ℝ} (hc : ∀ P ∈ SQ, ∃ k, k < 13 ∧ sqd P (C k) ≤ ρ) (P v : Pt) (A : ℕ → Prop)
    (hQ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), mv P v ε ∈ SQ)
    (hfar : ∀ m, m < 13 → ¬ A m → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ρ < sqd (mv P v ε) (C m)) :
    ∃ m, m < 13 ∧ A m ∧ sqd P (C m) ≤ ρ := by
  by_contra hne
  push Not at hne
  have hall : ∀ m : Fin 13, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ρ < sqd (mv P v ε) (C m) := by
    intro m
    by_cases hm : A m
    · exact far_of_lt P v (C m) _ (hne m m.isLt hm)
    · exact hfar m m.isLt hm
  obtain ⟨ε, hεQ, hεf⟩ := (hQ.and (Filter.eventually_all.2 hall)).exists
  obtain ⟨m, hm16, hm⟩ := hc _ hεQ
  exact absurd hm (not_le.mpr (hεf ⟨m, hm16⟩))

/-! ## Chord ends on the side `y = 0` -/

theorem chordS (ρ t : ℝ) (c : Pt) (ht : sqd (t, 0) c ≤ ρ) :
    ∃ E : ℝ, t ≤ E ∧ c.1 ≤ E ∧ (E - c.1) ^ 2 = ρ - c.2 ^ 2 ∧ sqd (E, 0) c = ρ ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ρ < sqd (mv (E, 0) (1, 0) ε) c := by
  unfold sqd at ht
  simp only at ht
  have harg : (t - c.1) ^ 2 ≤ ρ - c.2 ^ 2 := by nlinarith
  set w := Real.sqrt (ρ - c.2 ^ 2) with hw
  have hw2 : w ^ 2 = ρ - c.2 ^ 2 := Real.sq_sqrt (le_trans (sq_nonneg _) harg)
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have htw : |t - c.1| ≤ w := Real.abs_le_sqrt harg
  have hsq : sqd (c.1 + w, 0) c = ρ := by unfold sqd; simp only; nlinarith
  refine ⟨c.1 + w, by linarith [le_abs_self (t - c.1)], by linarith, by ring_nf; linarith, hsq, ?_⟩
  apply far_of_exit _ _ _ _ hsq.ge
  · simp only; nlinarith
  · norm_num

/-! ## Lens tips -/

/-- Direction of the tip of the disks of `c`, `c'`. -/
def tipN (c c' : Pt) : Pt := (c'.2 - c.2, -(c'.1 - c.1))

/-- The point `M + μ n` (`M` the midpoint of `c c'`, `n = tipN c c'`). -/
noncomputable def tipL (μ : ℝ) (c c' : Pt) : Pt :=
  ((c.1 + c'.1) / 2 + μ * (c'.2 - c.2), (c.2 + c'.2) / 2 - μ * (c'.1 - c.1))

/-- `ℓ²`. -/
def ell (c c' : Pt) : ℝ := (c'.1 - c.1) ^ 2 + (c'.2 - c.2) ^ 2

theorem lensS (ρ : ℝ) (c c' : Pt) (hl0 : 0 < ell c c') (hl : ell c c' ≤ 4 * ρ) :
    ∃ μ : ℝ, 0 ≤ μ ∧ μ ^ 2 * ell c c' = ρ - ell c c' / 4 ∧
      sqd (tipL μ c c') c = ρ ∧ sqd (tipL μ c c') c' = ρ ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ρ < sqd (mv (tipL μ c c') (tipN c c') ε) c) ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ρ < sqd (mv (tipL μ c c') (tipN c c') ε) c') := by
  set l2 := ell c c' with hl2d
  have hl2 : l2 = (c'.1 - c.1) ^ 2 + (c'.2 - c.2) ^ 2 := rfl
  set μ := Real.sqrt (ρ / l2 - 1 / 4) with hμd
  have hμ0 : 0 ≤ μ := Real.sqrt_nonneg _
  have hge : 0 ≤ ρ / l2 - 1 / 4 := by
    rw [sub_nonneg, le_div_iff₀ hl0]; linarith
  have hμ2 : μ ^ 2 = ρ / l2 - 1 / 4 := Real.sq_sqrt hge
  have hμl : μ ^ 2 * l2 = ρ - l2 / 4 := by rw [hμ2]; field_simp
  have hLc : sqd (tipL μ c c') c = ρ := by
    have e : sqd (tipL μ c c') c = l2 / 4 + μ ^ 2 * l2 := by
      unfold sqd tipL; simp only [hl2]; ring
    rw [e]; linarith
  have hLc' : sqd (tipL μ c c') c' = ρ := by
    have e : sqd (tipL μ c c') c' = l2 / 4 + μ ^ 2 * l2 := by
      unfold sqd tipL; simp only [hl2]; ring
    rw [e]; linarith
  have hn : 0 < (tipN c c').1 ^ 2 + (tipN c c').2 ^ 2 := by
    have e : (tipN c c').1 ^ 2 + (tipN c c').2 ^ 2 = l2 := by unfold tipN; simp only [hl2]; ring
    rw [e]; exact hl0
  refine ⟨μ, hμ0, hμl, hLc, hLc', ?_, ?_⟩
  · apply far_of_exit _ _ _ _ hLc.ge _ hn
    have e : ((tipL μ c c').1 - c.1) * (tipN c c').1 + ((tipL μ c c').2 - c.2) * (tipN c c').2 = μ * l2 := by
      unfold tipL tipN; simp only [hl2]; ring
    rw [e]; positivity
  · apply far_of_exit _ _ _ _ hLc'.ge _ hn
    have e : ((tipL μ c c').1 - c'.1) * (tipN c c').1 + ((tipL μ c c').2 - c'.2) * (tipN c c').2 = μ * l2 := by
      unfold tipL tipN; simp only [hl2]; ring
    rw [e]; positivity

/-- **Tip witness.**  An interior lens tip of the disks `i`, `j` that no disk outside `{i, j}` and `A` reaches lies in a
disk of `A`. -/
theorem tipS {C : ℕ → Pt} {ρ : ℝ} (hc : ∀ P ∈ SQ, ∃ k, k < 13 ∧ sqd P (C k) ≤ ρ) (i j : ℕ) (A : List ℕ) (L n : Pt)
    (hL : 0 < L.1 ∧ L.1 < SC ∧ 0 < L.2 ∧ L.2 < SC)
    (hi : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ρ < sqd (mv L n ε) (C i))
    (hj : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ρ < sqd (mv L n ε) (C j))
    (hsep : ∀ m, m < 13 → m ≠ i → m ≠ j → m ∉ A → ρ < sqd L (C m)) :
    ∃ a, a < 13 ∧ a ∈ A ∧ sqd L (C a) ≤ ρ := by
  refine forcedS hc L n (fun a => a ∈ A) ?_ ?_
  · filter_upwards [ev_unitS L.1 n.1 SC (Or.inl hL.1) hL.2.1, ev_unitS L.2 n.2 SC (Or.inl hL.2.2.1) hL.2.2.2]
      with ε a b
    exact ⟨a.1, a.2, b.1, b.2⟩
  · intro m hm hA
    by_cases hmi : m = i
    · subst hmi; exact hi
    · by_cases hmj : m = j
      · subst hmj; exact hj
      · exact far_of_lt _ _ _ _ (hsep m hm hmi hmj hA)

/-! ## Symmetries of the square -/

/-- `t ↦ SC - t` if `b`. -/
def flipR (b : Bool) (t : ℝ) : ℝ := if b then SC - t else t

/-- The symmetry acting on points. -/
def Tr.ap (T : Tr) (p : Pt) : Pt :=
  (flipR T.fx (if T.sw then p.2 else p.1), flipR T.fy (if T.sw then p.1 else p.2))

/-- Its inverse. -/
def Tr.inv (T : Tr) (q : Pt) : Pt :=
  if T.sw then (flipR T.fy q.2, flipR T.fx q.1) else (flipR T.fx q.1, flipR T.fy q.2)

lemma flipR_flipR (b : Bool) (t : ℝ) : flipR b (flipR b t) = t := by cases b <;> simp [flipR]

lemma Tr.ap_inv (T : Tr) (q : Pt) : T.ap (T.inv q) = q := by
  obtain ⟨sw, fx, fy⟩ := T
  cases sw <;> simp [Tr.ap, Tr.inv, flipR_flipR]

lemma flipR_sq (b : Bool) (s t : ℝ) : (flipR b s - flipR b t) ^ 2 = (s - t) ^ 2 := by
  cases b
  · simp [flipR]
  · simp only [flipR, ite_true]; ring

lemma Tr.sqd_ap (T : Tr) (p q : Pt) : sqd (T.ap p) (T.ap q) = sqd p q := by
  obtain ⟨sw, fx, fy⟩ := T
  cases sw
  · simp only [Tr.ap, sqd, Bool.false_eq_true, ite_false, flipR_sq]
  · simp only [Tr.ap, sqd, ite_true, flipR_sq]; ring

lemma flipR_unit (b : Bool) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ SC) : 0 ≤ flipR b t ∧ flipR b t ≤ SC := by
  cases b
  · exact ⟨h0, h1⟩
  · simp only [flipR, ite_true]; constructor <;> linarith

lemma Tr.ap_mem (T : Tr) (p : Pt) (hp : p ∈ SQ) : T.ap p ∈ SQ := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  obtain ⟨sw, fx, fy⟩ := T
  cases sw
  · exact ⟨(flipR_unit fx _ h1 h2).1, (flipR_unit fx _ h1 h2).2, (flipR_unit fy _ h3 h4).1, (flipR_unit fy _ h3 h4).2⟩
  · exact ⟨(flipR_unit fx _ h3 h4).1, (flipR_unit fx _ h3 h4).2, (flipR_unit fy _ h1 h2).1, (flipR_unit fy _ h1 h2).2⟩

lemma Tr.inv_mem (T : Tr) (q : Pt) (hq : q ∈ SQ) : T.inv q ∈ SQ := by
  obtain ⟨h1, h2, h3, h4⟩ := hq
  obtain ⟨sw, fx, fy⟩ := T
  cases sw
  · exact ⟨(flipR_unit fx _ h1 h2).1, (flipR_unit fx _ h1 h2).2, (flipR_unit fy _ h3 h4).1, (flipR_unit fy _ h3 h4).2⟩
  · exact ⟨(flipR_unit fy _ h3 h4).1, (flipR_unit fy _ h3 h4).2, (flipR_unit fx _ h1 h2).1, (flipR_unit fx _ h1 h2).2⟩

/-- A covering is carried to a covering. -/
lemma Tr.cov (T : Tr) {C : ℕ → Pt} {ρ : ℝ} (hc : ∀ P ∈ SQ, ∃ k, k < 13 ∧ sqd P (C k) ≤ ρ) :
    ∀ P ∈ SQ, ∃ k, k < 13 ∧ sqd P (T.ap (C k)) ≤ ρ := by
  intro x hx
  obtain ⟨i, hi, h⟩ := hc (T.inv x) (T.inv_mem x hx)
  refine ⟨i, hi, ?_⟩
  have e := T.sqd_ap (T.inv x) (C i)
  rw [T.ap_inv] at e
  rw [e]; exact h

lemma flX_sound (b : Bool) (q : Q4) (p : Pt) (h : InQ q p) (hp : p ∈ SQ) : InQ (flX b q) (flipR b p.1, p.2) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases b
  · exact ⟨h1, h2, h3, h4⟩
  · refine ⟨?_, ?_, h3, h4⟩
    · show ((SC - q.x1 : ℕ) : ℝ) ≤ SC - p.1
      exact sub_cast_le (by linarith [hp.2.1]) (by linarith)
    · show SC - p.1 ≤ ((SC - q.x0 : ℕ) : ℝ)
      exact le_trans (by linarith) (sub_cast_ge SC q.x0)

lemma flY_sound (b : Bool) (q : Q4) (p : Pt) (h : InQ q p) (hp : p ∈ SQ) : InQ (flY b q) (p.1, flipR b p.2) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases b
  · exact ⟨h1, h2, h3, h4⟩
  · refine ⟨h1, h2, ?_, ?_⟩
    · show ((SC - q.y1 : ℕ) : ℝ) ≤ SC - p.2
      exact sub_cast_le (by linarith [hp.2.2.2]) (by linarith)
    · show SC - p.2 ≤ ((SC - q.y0 : ℕ) : ℝ)
      exact le_trans (by linarith) (sub_cast_ge SC q.y0)

lemma swQ_sound (b : Bool) (q : Q4) (p : Pt) (h : InQ q p) :
    InQ (swQ b q) (if b then p.2 else p.1, if b then p.1 else p.2) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases b
  · exact ⟨h1, h2, h3, h4⟩
  · exact ⟨h3, h4, h1, h2⟩

lemma sw_mem (b : Bool) (p : Pt) (h : p ∈ SQ) : ((if b then p.2 else p.1, if b then p.1 else p.2) : Pt) ∈ SQ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases b
  · exact ⟨h1, h2, h3, h4⟩
  · exact ⟨h3, h4, h1, h2⟩

lemma Tr.box_sound (T : Tr) (q : Q4) (p : Pt) (h : InQ q p) (hp : p ∈ SQ) : InQ (T.box q) (T.ap p) := by
  have m0 := sw_mem T.sw p hp
  have m1 : ((flipR T.fx (if T.sw then p.2 else p.1), if T.sw then p.1 else p.2) : Pt) ∈ SQ :=
    ⟨(flipR_unit _ _ m0.1 m0.2.1).1, (flipR_unit _ _ m0.1 m0.2.1).2, m0.2.2.1, m0.2.2.2⟩
  exact flY_sound T.fy _ _ (flX_sound T.fx _ _ (swQ_sound T.sw q p h) m0) m1

lemma Tr.ibox_sound (T : Tr) (q : Q4) (p : Pt) (h : InQ q p) (hp : p ∈ SQ) : InQ (T.ibox q) (T.inv p) := by
  have m1 : ((p.1, flipR T.fy p.2) : Pt) ∈ SQ :=
    ⟨hp.1, hp.2.1, (flipR_unit _ _ hp.2.2.1 hp.2.2.2).1, (flipR_unit _ _ hp.2.2.1 hp.2.2.2).2⟩
  have e := swQ_sound T.sw _ _ (flX_sound T.fx _ _ (flY_sound T.fy q p h hp) m1)
  obtain ⟨sw, fx, fy⟩ := T
  cases sw
  · exact e
  · exact e

end P13.FF

/-! ===== part `leaf/parts/L3_step.lean` (sha256 29dd80014b44801b...) ===== -/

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

/-! ===== part `leaf/parts/L4_tip.lean` (sha256 325d0f69091b48f4...) ===== -/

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

/-! ===== part `leaf/parts/L5_dual.lean` (sha256 6b023afa038f9a31...) ===== -/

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

/-! ===== part `leaf/parts/L6_leaf.lean` (sha256 ea3ef00bf0e73279...) ===== -/

-- Ported from Research/ExactOptimalityP16/leaf/parts/L6_leaf.lean by leaf/port_leaf.py, 2026-12-24.
/-!
# Far-field checker (p = 13): soundness of the relaxation leaf

No `sorry`, no `admit`, no `axiom`, no `native_decide`.
-/

namespace P13.FF

theorem stp_sound {B : List Q4} {C : ℕ → Pt} {ρ : ℝ} (hC : Cfg C ρ) (hB : BoxOK B C) {F : List Fc}
    (hF : ∀ f ∈ F, FcOK C ρ f) (s : Stp) (h : s.ok B F = true) : FcOK C ρ (s.out B) := by
  cases s with
  | fix px py f => exact fix_sound hC hB h
  | mid i j => exact mid_sound hC hB h
  | side d => exact side_sound hC hB hF h
  | tip d => exact tip_sound hC hB hF h

lemma cons_ok {C : ℕ → Pt} {ρ : ℝ} {F : List Fc} (hF : ∀ f ∈ F, FcOK C ρ f) {g : Fc} (hg : FcOK C ρ g) :
    ∀ f ∈ g :: F, FcOK C ρ f := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · exact hg
  · exact hF f hf

theorem chkL_sound {B : List Q4} {C : ℕ → Pt} {ρ : ℝ} (hC : Cfg C ρ) (hB : BoxOK B C) :
    ∀ (c : LC) (F : List Fc), (∀ f ∈ F, FcOK C ρ f) → chkL B c F = true → False := by
  intro c
  induction c with
  | dual W => intro F hF h; exact dual_sound hC hB hF h
  | step s c ih =>
    intro F hF h
    rw [chkL, bif_and] at h
    exact ih _ (cons_ok hF (stp_sound hC hB hF s h.1)) h.2
  | split q c1 c2 ih1 ih2 =>
    intro F hF h
    have hg := getF_ok hF q
    rw [chkL] at h
    generalize F.getD q default = g at h hg
    obtain ⟨b, cs, al⟩ := g
    cases al with
    | nil => exact absurd h Bool.false_ne_true
    | cons a l =>
      have h' : (bif chkL B c1 (⟨b, a :: cs, []⟩ :: F) then chkL B c2 (mkF b cs l :: F) else false) = true := h
      clear h
      rw [bif_and] at h'
      obtain ⟨P, hP, hb, hc, hal⟩ := hg
      rcases hal with hal | ⟨k, hk, hk16, hd⟩
      · exact absurd hal (List.cons_ne_nil _ _)
      · rcases List.mem_cons.mp hk with e | hk
        · have g1 : FcOK C ρ ⟨b, a :: cs, []⟩ := by
            refine ⟨P, hP, hb, ?_, Or.inl rfl⟩
            intro m hm
            rcases List.mem_cons.mp hm with e' | hm
            · rw [e', ← e]; exact ⟨hk16, hd⟩
            · exact hc m hm
          exact ih1 _ (cons_ok hF g1) h'.1
        · exact ih2 _ (cons_ok hF (mkF_ok P hP hb hc ⟨k, hk, hk16, hd⟩)) h'.2

lemma ancP_mem {k : ℕ} (hk : k < 12) : ancP k ∈ SQ := by
  have h : ∀ k < 12, (ancN.getD k (0, 0)).1 ≤ SC ∧ (ancN.getD k (0, 0)).2 ≤ SC := by decide
  obtain ⟨h1, h2⟩ := h k hk
  refine ⟨Nat.cast_nonneg _, ?_, Nat.cast_nonneg _, ?_⟩ <;> simp only [ancP]
  · exact_mod_cast h1
  · exact_mod_cast h2

theorem ancF_ok {C : ℕ → Pt} {ρ : ℝ} (hC : Cfg C ρ) : ∀ f ∈ ancF, FcOK C ρ f := by
  have key : ∀ k, k < 12 → FcOK C ρ ⟨⟨(ancN.getD k (0, 0)).1, (ancN.getD k (0, 0)).1, (ancN.getD k (0, 0)).2,
      (ancN.getD k (0, 0)).2⟩, [k], []⟩ := by
    intro k hk
    refine ⟨ancP k, ancP_mem hk, ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, ?_, Or.inl rfl⟩
    intro m hm
    rw [List.mem_singleton] at hm
    subst hm; exact ⟨by omega, hC.anc m hk⟩
  intro f hf
  simp only [ancF, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact key 0 (by norm_num)
  · exact key 1 (by norm_num)
  · exact key 2 (by norm_num)
  · exact key 3 (by norm_num)
  · exact key 4 (by norm_num)
  · exact key 5 (by norm_num)
  · exact key 6 (by norm_num)
  · exact key 7 (by norm_num)
  · exact key 8 (by norm_num)
  · exact key 9 (by norm_num)
  · exact key 10 (by norm_num)
  · exact key 11 (by norm_num)

end P13.FF

/-! ===== part `leaf/parts/T1_tree.lean` (sha256 c92f3e45ec24eaaf...) ===== -/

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

/-! ===== part `leaf/parts/T2_root.lean` (sha256 e0ff5ec75735b65a...) ===== -/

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

end
