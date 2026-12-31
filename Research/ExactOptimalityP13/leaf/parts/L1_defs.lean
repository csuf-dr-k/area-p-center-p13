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
