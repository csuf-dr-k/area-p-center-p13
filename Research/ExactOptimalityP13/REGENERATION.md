# How the p = 13 certificates were generated, and how to generate them again

**You do not need this file to check the proof.** The Lean sources in `cert/P13Cert` are complete, and the Lean kernel
checks them without any of the programs described here. The programs are untrusted: they only propose certificates.

Everything below uses only files of this repository. No file of another project is needed. Comments that name
`Research/ExactOptimalityP11`, `P12` or `P16` only record where a piece of code was first written.

All paths are relative to this folder, `Research/ExactOptimalityP13`.

## Files

| Path | Content |
|---|---|
| `handoff/data/` | Numerical input: candidate layout, root certificate, anchors, vertices, improving direction |
| `generators/` | Programs that write the supporting proofs in `parts/` and join the hand-written modules; text of `Final.lean` |
| `parts/`, `leaf/parts/` | Sources of `Base.lean` and `Check.lean` |
| `discovery/loc13m.cpp`, `discovery/mwr13_inc.h` | Far-field search program, final version (engine 4) |
| `discovery/engine1/` to `discovery/engine3/` | Earlier versions of the search program that produced most certificates |
| `discovery/opts_prod*.txt` | Search options for engines 1 to 4 |
| `discovery/chunk13.py`, `pack13.py`, `leafexp13.py`, `libfmt13.py`, `gencert13.py` | Exact replay of the search output and writing of the Lean modules |
| `discovery/prod13.py`, `rest13.py`, `redo13.py`, `sub13.py`, `search13.py`, `build13.py`, `build_lib13.sh` | Drivers of the original long run |
| `discovery/data/subtrees.csv` | The 30,212 subtrees of the certificate: engine, changed options, relaxation leaves, search time in seconds |
| `discovery/data/splits.csv` | Boxes that were split again, with the numbers given to their parts |
| `discovery/data/lib_state.json` | Module of every subtree and theorem, and the SHA-256 of every generated module |
| `discovery/reproduce13.py` | Regenerates chosen subtrees and compares them with the library |

## Requirements

- Linux on x86-64, Bash and a C++17 compiler. The original run used GCC 15.2.0.
- Python 3 with `sympy` and `mpmath`. The original run used Python 3.11.11, sympy 1.13.3 and mpmath 1.3.0. Only step 1
  needs the two packages.
- `systemd-run` and GNU `time`, only for `build_lib13.sh`.

The search uses floating-point arithmetic and is compiled for the processor at hand. On another computer it may take
different decisions and find a different certificate. Such a certificate is equally valid if Lean accepts it.

## Quick check

This regenerates ten random subtrees and compares them with the published library, word for word:

```bash
cd discovery
python3 reproduce13.py --random 10
```

The first call also compiles the search programs and computes the first-stage skeleton, which takes about 20 minutes
of processor time. `--seed`, `--threads` and `--max-seconds` change the choice. Subtree numbers can be given instead of
`--random`.

## Step 1. Supporting proofs, constants and acceptance boxes

```bash
for g in defs sys rootdata ub fin stress nf; do python3 generators/gen_$g.py; done
(
    cd discovery
    python3 mkconsts.py 377572977 10000000000 runs/ff13/loc13_consts.txt
    python3 acc13.py runs/ff13/loc13_consts.txt ../parts/H_nf.lean runs/acc/acc13
)
python3 generators/gen_root.py
bash generators/assemble.sh
python3 generators/gen_lib.py cert/P13Cert K0369
git diff --stat
```

This rewrites 27 files in `parts/`, the root box and the acceptance boxes in `leaf/parts/T2_root.lean`, the constants of the
search, and the modules `Base.lean`, `Check.lean` and `Final.lean`. All other files in `parts/` and `leaf/parts/` are hand-written
sources, some of them adapted from earlier projects of the authors.

`git diff --stat` must print nothing: every file is reproduced exactly. `assemble.sh` also writes `P13Main.lean`, the supporting
proofs in a single file. It is not part of the library.

## Step 2. Search programs and first-stage skeleton

```bash
cd discovery
F="-O3 -ffast-math -fno-finite-math-only -march=native -std=c++17 -pthread"
g++ $F -o loc13m_prod  engine1/loc13m.cpp
g++ $F -o loc13m_prod2 engine2/loc13m.cpp
g++ $F -o loc13m_prod3 engine3/loc13m.cpp
g++ $F -o loc13m_prod4 loc13m.cpp
mkdir -p runs/prod
./loc13m_prod skel runs/ff13/loc13_consts.txt 17 8 runs/prod/s17 $(cat opts_prod.txt)
sha256sum runs/prod/s17.skel runs/prod/s17.tasks
```

The skeleton divides the search region into 20,610 boxes. The number 8 is the number of threads. The expected hashes are

```text
bd8996dd0e2eba2a7e112e96bdf6852e77a06b82baf83fb8f59826d14250e40c  runs/prod/s17.skel
d55edda47efb350997ee478fc01deb39f934e31e5f4017ad142e50c4962bc09e  runs/prod/s17.tasks
```

## Step 3. Subtrees

For every box the search program writes a tree of splits and exclusions, and `chunk13.py` replays it in exact integers
and packs it. For a task file `TASKS` and output folders `EM` and `CK`:

```bash
./loc13m_prod3 emit runs/ff13/loc13_consts.txt TASKS 8 100000 EM $(cat opts_prod3.txt) > EM.log
python3 chunk13.py EM CK 8
```

The original run was done in stages, because the search program was improved while it ran:

- Engines 1 to 3 gave 722, 14,967 and 14,516 subtrees. Engine 4 gave the last 7, each of which contains a relabeled
  copy of the optimal layout.
- Subtrees rejected by the exact replay were computed again with a changed value of the option `cpr` (46 subtrees).
- Boxes that needed more than 100,000 nodes were split by a skeleton of depth 10 (engine 3, option `skelroot=`), up to three
  times. The published certificate uses 40 of the 47 recorded splits.

`data/subtrees.csv` and `data/splits.csv` record these choices for every subtree, and `reproduce13.py` follows them. To
regenerate the whole certificate, run it for all subtree numbers. `prod13.py` and `search13.py` are the original drivers,
which chose engine 3 for all remaining work.

## Step 4. Lean modules

`gencert13.py wave CK OUTDIR STATE.json 800` writes the modules `W*` for the packed subtrees in `CK`.
`gencert13.py final CK OUTDIR STATE.json runs/prod/s17.skel 800` writes the joining modules `K*`. `gen_lib.py` (step 1)
writes `Base.lean`, `Check.lean` and `Final.lean`. The library is then built and checked by Lean as described in the
[README](../../README.md).

## What was tested for this repository

On December 31, 2026 the programs in this folder were run in a separate folder that contained only these files, on the
computer of the original run.

| Test | Result |
|---|---|
| Step 1 | All generated files, constants, the 7 acceptance boxes, `Base.lean`, `Check.lean` and `Final.lean` identical |
| Step 2 | Search programs identical to the original ones; skeleton with 20,610 boxes identical |
| Second-stage skeletons | 6 of 47 repeated, all identical |
| Subtrees | 144 of 30,212 repeated, all identical; they include all 7 of engine 4, 28 with changed options and 47 from split boxes |
| Joining modules `K*`, from the original packed subtrees | 370 of 370 identical |
| Modules `W*` of the second wave, from its 2,336 original packed subtrees | 638 of 638 identical |

The full search and the generation of the full library were **not** repeated. The published library itself is checked
completely by the Lean kernel.

## Cost of the original run

- Search: about 27 hours, with up to 30 threads; 727 hours of processor time, including runs that were later split.
- Packed subtrees: 5.1 GB. Generated Lean source: 10.6 GB.
- Lean build of the library: about 250 core-hours; see the [README](../../README.md).

## Changes made for this repository

Two programs were adapted on December 31, 2026. All other files are unchanged copies from the research workspace, except
for the additions listed below.

- `generators/gen_defs.py` reads the general definitions from `generators/defs_generic.lean.in`. The original read the same 30
  lines from a file of another project. Its output is unchanged.
- `generators/gen_rootdata.py`: a private path in a comment was removed.

Added:

- `generators/gen_root.py`. It replaces two one-time scripts that adapted files of an earlier project. The comments in
  `parts/C_chk*.lean` still name one of them, `generators/port_local.py`.
- `generators/defs_generic.lean.in`, `discovery/reproduce13.py`, `.gitignore` and this file.
- `discovery/data/subtrees.csv` and `discovery/data/splits.csv`, extracted from the logs of the original run.

The file `discovery/data/lib_state.json` was written by `gencert13.py` in the original run.
