# p = 13 exact optimality: report

**Overall status: AXIOM-AUDITED (2026-12-25), pending the researcher's review.** `P13.p13_claims`
(`cert/P13Cert/Final.lean`) proves every claim of section 1 without hypotheses: the exact root and bracket, the covering at
`R13`, the unrestricted lower bound (L), `rho 13 Q = R13`, `IsLeast`, and finite non-attainment (N1), (N2). Nothing here is
labeled RESEARCH-REVIEWED.

## 1. Claim (frozen at intake, journal SPEC_READY, event 5)

Objects: `Pt = ℝ × ℝ`; `sqd u v = (u₁−v₁)² + (u₂−v₂)²` (Euclidean, not Mathlib's sup distance); `Q = [0,1]²`;
`Cover S F r := 0 ≤ r ∧ ∀ v ∈ S, ∃ i, sqd v (F i) ≤ r²` (closed disks, `F : Fin 13 → Pt`, any order, repeated centers
allowed); `Feas p S` = radii of coverings with all centers in `Q`; `rho p S = sInf (Feas p S)`.
Candidate: the root `z*` of the handoff's 106-variable system of degree at most 2 in the box `Bx`, and `R13 = √(z* 26)`.

- **C0** the root exists and is unique in `Bx`; `0.19431237143171902878 < R13 < 0.19431237143171902879`.
- **U** thirteen centers in `Q` cover `Q` at radius `R13`.
- **L** for every `F : Fin 13 → Pt` (centers anywhere in the plane) and every `r`, `Cover Q F r → R13 ≤ r`.
  Hence `rho 13 Q = R13` and `R13` is the least covering radius.
- **N1** `rho 13 V < R13`, and **N2** `rho 13 V < rho 13 Q`, for every finite `V ⊆ Q` (the empty set included).

Research claim ids: `optimality`, `nonattainment`. Uniqueness is optional in the handoff and is not claimed.

## 2. Results and status

| Claim | Declaration | Status |
|---|---|---|
| all claims of section 1 | `P13.p13_claims` (`cert/P13Cert/Final.lean`) | AXIOM-AUDITED |
| `rho 13 Q = R13`, `IsLeast`, N2 | `P13.p13_main` (same file) | AXIOM-AUDITED |
| L | `P13.lowerBound` (same file) | AXIOM-AUDITED |
| far-field statement | `P13.farField` (same file) | AXIOM-AUDITED |
| C0, bracket, U, `rho 13 Q ≤ R13`, NF, N1, `FarField ↔ LowerBound`, conditional main theorem | `P13.p13_local` (`P13Main.lean`) | AXIOM-AUDITED (checkpoint S0001) |
| `Good ACC rootB` (finite computation) | `P13.FF.root` (`cert/P13Cert/K0369.lean`) | KERNEL-CHECKED; raw axiom report clean |

Sources: `Final.lean` sha256 `15888b0d1260fd1e71817d776bedfd07ed36f3cf0177f6487e4e87559fe6c888`; `P13Main.lean`
`622f2d42…b055`; `Base.lean` `8f9493be…421e`; `Check.lean` `dda061c4…eebf`; library manifest
`deliverables/P13Cert_MANIFEST.sha256` (4,919 files, sha256 of the manifest
`68870c5a81be4c01eb30fde9a5b9d67f66f692fe02f02bc3dcc0f7e31bc71721`).

## 3. Candidate and exact root (C0)

The 106 unknowns, in the handoff's order: 26 center coordinates, `t = R²` (index 26), 28 free witness coordinates
(27–54), 51 contact weights (55–105). The equations are 51 contact equations, 26 center balances, 28 witness balances
and `Σ w = 1` (`sysR` in `parts/A_defs.lean`, written from the handoff's incidence data). No symmetry is imposed; the
candidate has none. `C0` is a contraction argument with kernel-evaluated integer certificates (`decide +kernel`).

## 4. Local geometry

- **U** (`parts/E_ub.lean`): explicit clipped Voronoi cells of the 13 centers, each covered by a fan of triangles.
- **S1** (`parts/F_stress.lean`): for arbitrary centers and witness coordinates, if all weighted contacts have squared
  length at most `s`, then `t* ≤ s`. The certificate is one polynomial identity over the root equations.
- **NF** (`parts/H_nf.lean`): `NB` is the set of center tuples whose 26 coordinates lie within `1/160` of the
  candidate. There every weighted witness is realized as a point of `Q` nearest to its owners (311 sign conditions,
  worst certified margin 4.1·10⁻⁵), so every covering by centers in `NB` satisfies `t* ≤ r²`. The half-width `1/152`
  fails one condition.
- **N1** (`parts/G_fin.lean`): moving the centers along the handoff's rational direction improves the distance at every
  point of `Q`; a finite `V` gets one common step.

## 5. Reduction of (L) to the far field (`parts/M_reduce.lean`)

Centers are projected to `Q`. Twelve anchors, pairwise at squared distance at least `1511088889/10¹⁰ > 4 R13²`, get
twelve distinct owners; the thirteenth center (label 12) is free. The anchor set is invariant under `(x,y) ↦ (1−x,1−y)`,
so the free center may be assumed to have `x ≤ 1/2`. `FarField` states that every such covering at a radius `r < R13` lies
in `NB` after one of the eight symmetries of the square and a relabeling. `NF` then gives a contradiction.

The anchors are the handoff's anchors rounded to five digits. This is a choice inside the proof. It does not appear in any
claim of section 1.

## 6. Far field

### 6.1 Method
Branch and bound over the 13 center boxes, with the checker of the p = 16 project ported to p = 13 (`leaf/parts/`).
Threshold `T = 377572977/10¹⁰ ≥ R13²`. Radii below `√12173121/(2·10⁴)` are excluded by 14 explicit points of `Q`
(pigeonhole, `L0_pig`). Every node and leaf is packed into a `Nat` that the kernel decodes and checks (`runN`, proved
sound by `runN_sound`). The leaves of the tree exclude a box or place it in one of the 7 acceptance boxes, which lie in
`NB` up to symmetry and relabeling.

### 6.2 The near-tie rival (NOT MECHANICALLY VERIFIED)
The symmetric competitor has radius 0.1943228848, only 1.05·10⁻⁵ above `R13`. Its squared-radius gap to the threshold is
4.1·10⁻⁶. The moving-witness relaxation excludes boxes of half-width 0.02 and 0.03 around each of its three labelled images
in the search domain with a single leaf each. No separate rival theorem is needed: these leaves are checked by the kernel
like all others.

### 6.3 The certificate
- **Lean side (kernel-checked).** 4,916 generated modules (`W00`–`W05`: 4,546 modules with 30,212 subtrees; `K0000`–`K0369`:
  the joining skeletons), 3,325,467 relaxation leaves, 5.05·10⁹ bytes of packed data, 10,557,074,329 bytes of Lean source
  including `Base`, `Check` and `Final`. The root is `P13.FF.root : Good ACC rootB`.
- **Search side (NOT MECHANICALLY VERIFIED; it only proposes certificates).** Depth-17 skeleton with 20,610 frontier boxes.
  Subtrees over 100,000 nodes were split again, up to three times. Every subtree was replayed in exact integers before it
  was written as Lean. Engine versions and options are saved in `discovery/runs/prod/engine1` … `engine4`.
- **Two defects of the search near the optimum.** The last seven boxes each contain a relabeled copy of the candidate. Under
  engine 3 two of them did not finish after 24 million nodes. Cause 1: near an acceptance box the engine bisected blindly
  instead of cutting along the faces of the accepted box. Cause 2: its floating-point margin (2·10⁻⁶) rejected a slab that is
  excluded with 1.94·10⁻⁶ to spare. Engine 4 (`accpeel=0.05 marg=5e-7`) closes the seven boxes with 337 leaves. No Lean
  definition, statement or checker was changed.
- Early size estimates (Knuth-type sampling) were too low by a factor of about two.

## 7. Verification record

Environment: `Lean (version 4.37.1, x86_64-unknown-linux-gnu, commit 6be762c4573d467cf3159beda61a8e74cc269a36, Release)`,
`Lake version 5.0.0-src+6be762c`, Mathlib v4.37.1. `lakefile.toml` gained exactly the authorized `[[lean_lib]]` entry
`P13Cert`. 38 cores, 369 GB RAM. All commands ran at niceness 19.

```
./build_lib13.sh NJOBS MEM_GB <module> …        (in discovery/; LEAN_NUM_THREADS=NJOBS, systemd-run --user --scope -p MemoryMax=… -p OOMPolicy=continue nice -n 19 lake build P13Cert.<module>:olean …)
nice -n 19 /usr/bin/python3 tools/researchctl.py check --file cert/P13Cert/Final.lean --theorem P13.<T> --timeout 7200 Research/ExactOptimalityP13
nice -n 19 lake env lean <scratch>/P13Raw.lean  (source: deliverables/P13Raw.lean.txt)
```

- **Strict checks** (`verify.sh`, `audit_theorem.sh`, raw `#print axioms`) on `Final.lean`, all PASS with
  `verify=0; audit=0; raw=0; raw-report=yes`, axioms `[propext, Classical.choice, Quot.sound]`:

  | Theorem | Finished (UTC, 2026-12-25) |
  |---|---|
  | `P13.p13_claims` | 16:10:46 (first verification of the complete result) |
  | `P13.p13_main` | 16:12:08 |
  | `P13.lowerBound` | 16:13:25 |
  | `P13.farField` | 16:14:42 |

  `P13.p13_local` on `P13Main.lean`: PASS, 2026-12-24 14:47:37 UTC.
- **Independent raw check** (`deliverables/raw_axioms_final.txt`, exit 0): elaborated statements, the definitions `Cover`,
  `Feas`, `rho`, `Q`, `sqd`, `LowerBound`, `FarField`, `Good`, and the axioms of 15 declarations, all
  `[propext, Classical.choice, Quot.sound]`.
- **Library build.** Every module was compiled once by Lake; 0 errors, no `sorry`. The only warnings are style-linter warnings
  (almost all for long lines) in the generated modules, `Base` and `Check`; `Final.lean` has none. About 250 core-hours in
  total; at most 6.4 GB of memory per certificate module (`Base`: 25.6 GB). All 4,916 module hashes equal the generator's records, and no module is older than its
  source.
- **Source scan** of all 4,919 files for `sorry`, `admit`, `axiom` declarations, `native_decide`, `ofReduceBool`,
  `implemented_by`, `extern`: the only matches are the comment lines stating their absence.
- **Failed attempts, kept for the record.** At 16:08 UTC four direct runs of `audit_theorem.sh` ended with "axiom report
  missing". The disk was full and the script could not write its temporary file. The strict checks above ran after space
  was made. The first run of the final build also stopped on the full disk, while writing `Final.lean`.

## 8. Files
- `P13Main.lean`: assembled local claims (`generators/assemble.sh`). `parts/`, `leaf/parts/`: sources of the assembled files.
- `cert/P13Cert/`: the Lake library `P13Cert`. `Base` = the parts of `P13Main.lean`, `Check` = `leaf/parts/`, `W*`, `K*` =
  certificate, `Final` = main theorems (`generators/final.lean.in`, `generators/gen_lib.py`).
- `deliverables/`: `raw_axioms_final.txt`, `P13Raw.lean.txt`, `P13Cert_MANIFEST.sha256`.
- `generators/`: programs that write the generated parts, with provenance headers; `src_pins.json` pins the reused sources.
- `discovery/`: search engine, exporters and samplers. Nothing there is trusted by the proof.
- `handoff/`, `P13_ExactOptimality_handoff.zip`: the original handoff.

## 9. Fidelity review

**The candidate system.** `discovery/fidelity13.py` (independent of the generators; exact and 80-digit arithmetic, not part
of the proof) reads the system from the text of `parts/A_defs.lean` and compares it with `handoff/data/`:
- the center and witness variables, the 51 contacts and the 28 free witness coordinates are identical, in the same order;
- the 106 equations of `sysR` have residual at most 3.2·10⁻⁶⁶ at the handoff's root vector;
- the center of `Bx` equals the handoff's rational box center in every coordinate, with half-width `10⁻³⁵`, and the
  handoff's root lies in the box;
- `R13` lies strictly inside the stated bracket.

**The claims,** compared line by line with the elaborated statement of `P13.p13_claims` (`deliverables/raw_axioms_final.txt`):
- (C0) `∃!` in the box `Bx`; strict inequalities in the bracket, which also gives `t > 0`.
- (U) centers in `Q`, closed disks, Euclidean distance.
- (L) every real `r` and every `F : Fin 13 → Pt`, centers anywhere in the plane, repeated centers allowed, no symmetry or
  labeling assumption. `0 ≤ r` is part of `Cover`.
- `rho` uses centers in `Q`; `IsLeast` uses unrestricted centers.
- (N1), (N2) hold for every `V : Finset Pt` inside `Q`, the empty set included, with strict `<`. (N2) is stated against
  `rho 13 Q`.
- No hypotheses.

**Choices inside the proof** that do not appear in the claims: the anchors rounded to five digits, the normalization
`x ≤ 1/2` of the free center, the threshold `T`, and the half-width `1/160` of the near-field box.

## 10. Limitations and open points
1. **Not reviewed.** The researcher has not reviewed the result. There was no clean-room rebuild.
2. **Trust boundary.** The certificate modules were checked by the Lean kernel when Lake built them. The strict checks load
   those build outputs. No independent replay of the build outputs (such as `lean4checker`) has been done.
3. **Size.** The library exceeds the 2 GiB limit of a `researchctl` checkpoint. Compressed with gzip it has 4.10·10⁹ bytes,
   more than the 2 GB GitHub accepts in one push.
4. Uniqueness of the optimal layout is not addressed.
5. The searches for rivals are numerical and do not prove that no other near-optimal layout exists. The proof does not use
   them.

## 11. Referee checklist
- [ ] `p13_claims` against section 1: the quantifiers of (L), `IsLeast` with unrestricted centers, strictness of (N1), (N2).
- [ ] `sysR` and `Bx` against the handoff system (section 9).
- [ ] `NF`: the box of half-width `1/160`, witnesses in `Q`, owners nearest.
- [ ] `M_reduce`: projection to `Q`, distinct owners of the twelve anchors, normalization `x ≤ 1/2` of the free center, the map
      back to `NB` by a symmetry and a surjective relabeling, direction of `r < R13`.
- [ ] `T2_root`: `root_ok` (the root box contains every normalized covering), the seven acceptance boxes, `FF_of_good`.
- [ ] `T1_tree`, `L0`–`L6`: soundness of the tree checker `runN` and of the relaxation leaves.
- [ ] Axioms: section 7 and `deliverables/raw_axioms_final.txt`.

## 12. Archive record
Both research claims (`optimality`, `nonattainment`) are complete unconditional proofs. They are archived in the private repository
`csuf-dr-k/area-p-center-p13`; the milestone tags, source manifests and server-timed receipts are recorded there (`RESULTS.md`,
`verification/`). The Lean sources (4.1 GB compressed) exceed the 2 GB that GitHub accepts in one push. They were therefore
committed in several `sources(...)` parts before the tagged proof commit, which has the complete tree. The user approved this
change to the archive helper on 2026-12-26. No public release and no DOI exist.
