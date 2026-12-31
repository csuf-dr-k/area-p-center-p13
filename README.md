# Area p-Center Problem: Exact Global Optimality for p = 13

## Obtaining the repository

Clone the repository using Git, then follow the
independent verification instructions below.

```bash
git clone https://github.com/csuf-dr-k/area-p-center-p13.git
cd area-p-center-p13
```

Git, Elan and internet access for obtaining the pinned
Lean and Mathlib dependencies are required. The clone
downloads about 4 GB and takes about 15 GB on disk.

## Mathematical Results

### Exact Global Optimality

The minimum radius required to cover the closed unit square
with thirteen congruent closed disks is exactly

$$
R_{13}=\sqrt{t^*}\approx 0.19431237143171902878,
$$

where the algebraic number $t^*$ is characterized by the
unique solution of a polynomial system within a certified
rational box.

The system has 106 equations of degree at most two in
106 unknowns. It describes a layout without any symmetry.
The certified bracket is

$$
0.19431237143171902878<R_{13}<0.19431237143171902879.
$$

The proof establishes a constructive upper bound and a
global lower bound, with disk centers unrestricted in
the Euclidean plane.

The layout and its radius agree with the best covering
reported by Nurmela and Östergård (2000), which was found
numerically.

### Finite Non-Attainment

For every finite subset $V$ of the closed unit square $Q$,

$$
\rho(13,V)<\rho(13,Q)=R_{13}.
$$

Consequently, no finite demand set contained in the unit
square attains the continuous 13-center optimal radius.

Uniqueness of the optimal layout is not claimed.

## Formal Verification

The principal Lean theorems are:

| Theorem | Mathematical result |
|---|---|
| `P13.p13_claims` | All results above in one statement |
| `P13.p13_main` | Exact global optimality and finite non-attainment |
| `P13.lowerBound` | Global lower bound |
| `P13.U` | Constructive upper bound |
| `P13.C0` | Existence and uniqueness of the algebraic root |
| `P13.R13_bracket` | Numerical bracket of the optimal radius |
| `P13.N1` | Strict improvement for finite demand sets |

Verification status:

- All 4,919 Lean library modules: PASS
- Strict verification of principal theorems: PASS
- Axiom audits: PASS
- Unauthorized axioms: None
- Independent researcher review: Pending

The principal theorems depend only on the standard axioms
`propext`, `Classical.choice`, and `Quot.sound`.

## Proof Methodology

The proof combines analytical geometry, certified
algebraic root isolation, an exact stress identity,
near-field analysis, and a kernel-checked far-field
branch-and-bound certificate. Configurations that come close
to the optimal radius are excluded by relaxation certificates
based on moving witness points.

The computational certificate includes:

- 20,610 frontier regions
- 3,325,467 relaxation certificates
- 4,919 Lean library modules
- 10.56 GB of Lean source

The certificate generators are untrusted. Certificate
validity is established by proved-sound Lean checkers
and verified by the Lean kernel.

## Repository Structure

| Path | Description |
|---|---|
| `Research/ExactOptimalityP13/cert/P13Cert/` | Complete formally verified certificate library |
| `Research/ExactOptimalityP13/cert/P13Cert/Final.lean` | Principal mathematical theorems |
| `Research/ExactOptimalityP13/cert/P13Cert/Base.lean` | Definitions and supporting proofs |
| `Research/ExactOptimalityP13/cert/P13Cert/Check.lean` | Certificate checkers and their soundness proofs |
| `Research/ExactOptimalityP13/generators/` | Generators of the supporting proofs |
| `Research/ExactOptimalityP13/parts/`, `Research/ExactOptimalityP13/leaf/` | Sources of the supporting proofs and checkers |
| `Research/ExactOptimalityP13/discovery/` | Far-field search, certificate programs and recorded search data |
| `Research/ExactOptimalityP13/handoff/data/` | Numerical input data |
| `Research/ExactOptimalityP13/REGENERATION.md` | How to generate the certificates again |
| `proof/REPORT.md` | Detailed mathematical and verification report |
| `proof/ROADMAP.md` | Development notes |
| `verification/` | Statements, axiom audits, logs and manifests of the dated proof milestones |
| `RESULTS.md` | Chronology of the proof milestones |
| `verify.sh`, `scripts/` | Complete automated check |
| `SHA256SUMS` | SHA-256 source integrity manifest |

## Reproducibility

- Lean: v4.37.1
- Mathlib: v4.37.1
- Mathlib commit: `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`

After installing Lean through Elan, the intended
verification commands are:

    lake exe cache get
    lake build P13Cert.Final

Building `P13Cert.Final` verifies the principal exact global
optimality and finite non-attainment theorems, not just
the supporting localization certificates.

The script `verify.sh` runs the same build together with the
source integrity check, a comparison of the dependencies with
`lake-manifest.json`, and the axiom audit. It also needs
Python 3 (standard library only):

    bash verify.sh

The complete certificate library is computationally
expensive to build. The original build took about 250 core-hours
and wrote about 36 GB of build products. It needed at most
6.4 GB of memory per certificate module and 25.6 GB for
`P13Cert.Base`.

A plain `lake build` starts many modules at once. If memory
is limited, build the modules in smaller groups with
`lake build P13Cert.<module>:olean`.

The researcher confirmed the replicability of this proof on
December 31, 2026; see [PROVENANCE.md](PROVENANCE.md). The
programs that generated the certificates are included, but are
not required for Lean kernel verification.


### Independent theorem and axiom inspection

After building `P13Cert.Final`, the principal theorems
can be inspected directly by importing that module.

The commands use a temporary Lean file and leave the
original verified source unchanged.

```bash
(
    set -e
    AUDIT=$(mktemp --suffix=.lean AuditXXXXXX)
    trap 'rm -f "$AUDIT"' EXIT
    printf 'import P13Cert.Final\n' > "$AUDIT"

    cat >> "$AUDIT" <<'LEAN'

#check P13.p13_claims
#check P13.p13_main

#print axioms P13.p13_claims
#print axioms P13.p13_main
#print axioms P13.lowerBound
LEAN

    lake env lean "$AUDIT"
)
```

The expected axiom dependencies for the principal theorems are:

```text
[propext, Classical.choice, Quot.sound]
```

No additional axioms or admitted proof obligations are expected.
In particular, an occurrence of `sorryAx` in the principal theorem
dependencies must not be accepted as a successful verification.

The `#check` commands display the formal mathematical statements.
The `#print axioms` commands report their transitive axiom
dependencies.

An ordinary compilation may produce no output when successful.
Check the process exit status and review any errors or warnings.
The axiom audit provides an additional independent check of the
assumptions underlying the stated results.


### Source Integrity

From the repository root, execute:

    sha256sum --strict --quiet -c SHA256SUMS

The manifest covers the Lean sources, the build configuration,
the verification scripts, the research report, the certificate
programs and the publication documents.

Verified SHA-256 of `P13Cert/Final.lean`:

    15888b0d1260fd1e71817d776bedfd07ed36f3cf0177f6487e4e87559fe6c888

## Computational certificate regeneration

The repository also contains the programs and data that
produced the certificates:

- Generators of the supporting proofs.
- The far-field search program and its options.
- The exact replay of the search output and the writer of the
  Lean modules.
- A list of all 30,212 subtrees of the search.

These programs are untrusted and are not needed for formal
verification. They use only files of this repository.

[REGENERATION.md](Research/ExactOptimalityP13/REGENERATION.md) gives the commands, the tests
and the original cost. As a quick check, the following commands
regenerate 10 random subtrees and compare them with the
published library:

    cd Research/ExactOptimalityP13/discovery
    python3 reproduce13.py --random 10

They need Python 3 and a C++ compiler.

On December 31, 2026 the supporting proofs, the constants, the
acceptance boxes, the search skeleton and 144 of the
30,212 subtrees were generated again in a separate folder.
All of them were identical to the published files. The full
search, about 727 hours of processor time, was not repeated.

## Research Provenance

- Researcher: Pawel Kalczynski
- Institution: California State University, Fullerton
- Original repository: MathResearch
- Original project: Research/ExactOptimalityP13
- Final verified step: S0002
- First complete verification: December 25, 2026, 16:10:46 UTC
- Original research report: December 25, 2026

The proof was archived in this repository as two dated
milestones, tagged

- `proof/optimality/20261225T161325Z-v1`
- `proof/nonattainment/20261225T161046Z-v1`

The verified proof sources were preserved without modification.

The original research report is retained as a historical
record. Its remarks on archive status and pending steps
describe the situation when it was written.

## Publication scope and independent reproducibility

This repository is an academic reproducibility supplement,
not a complete chronological archive of the research process.

The authoritative mathematical sources and their required Lean
certificate modules have been preserved without modification.

The original research repositories and their historical Git
commits are maintained separately and privately.

Independent formal verification requires only Lean, Mathlib,
Lake, and the supplied Lean source files. Python, commercial
optimization solvers, AI systems, and custom verification
scripts are not required.

The optional computational generators and data are retained
for transparency and certificate regeneration. The complete
search has not been repeated.

The research report and comments in the source files may
refer to other projects of the authors, intermediate files or
original execution logs that are not included. Such references
do not imply additional requirements for formal verification or
for certificate regeneration.

The original successful compilation and axiom-audit records
are supplied under the verification directories.

The researcher confirmed the replicability of this proof on December 31, 2026. Independent human mathematical review remains separate.

## Literature

See [REFERENCES.md](REFERENCES.md) for DOI links and
institutional publication records.

## Publication source integrity

The Lean sources are byte-for-byte those of the proof
milestones. To check them against the manifest that was
frozen with the optimality milestone, execute from the
repository root:

```bash
grep 'cert/P13Cert/' verification/milestones/optimality/20261225T161325Z-v1/source.sha256 | sha256sum --strict --quiet -c -
```

To obtain the complete state of a milestone, check out its tag.

## Publication authors, citation and licensing

Pawel Kalczynski and Zvi Drezner — College of Business and Economics,
California State University-Fullerton, Fullerton, CA 92834, USA;
Jack Brimberg — Dept. of Mathematics & Computer Science,
Royal Military College of Canada, Kingston, ON, Canada.

Please cite the archived proof when using these results:

- **Proof archive:** Version 1.0.0, [DOI: 10.5281/zenodo.25836257](https://doi.org/10.5281/zenodo.25836257),
  corresponding to Git commit `feee262947c43fac7459c11cc15d3e487630bc9b` and tag `v1.0.0`.
- **Related research note for p &le; 10:** Kalczynski, P., Drezner, Z., and Brimberg, J. (2026).
  *Exact Optimality and Finite Attainment of the Planar p-Center Problem in the Unit Square for p &le; 10*.
  arXiv:2612.20036v1. [DOI: 10.48550/arXiv.2612.20036](https://doi.org/10.48550/arXiv.2612.20036).

[CITATION.cff](CITATION.cff) supplies citation metadata for the archived software.
The current branch contains post-release citation documentation; the original
release and its archived proof files remain unchanged.
Original software and formal proof sources are licensed under
[Apache-2.0](LICENSE); original mathematical documentation under
[CC BY 4.0](LICENSE-DOCS), subject to the scope and third-party exclusions
in [NOTICE](NOTICE).

The replication of the proof is recorded in [PROVENANCE.md](PROVENANCE.md). This is proof reverification, not a claim of complete historical certificate regeneration or independent referee review.
