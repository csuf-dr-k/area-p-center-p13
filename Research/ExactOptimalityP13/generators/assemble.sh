#!/bin/bash
# Assemble P13Main.lean (local claims) from parts/.  usage: generators/assemble.sh
cd "$(dirname "$0")/.."; L="parts/A_defs.lean parts/B_iv.lean parts/C_qpoly.lean parts/C_rootdata.lean parts/C_rdefs.lean"
for i in $(seq 0 10); do L="$L parts/C_chk$i.lean"; done; L="$L parts/C_root.lean"
for i in $(seq 0 8); do L="$L parts/C_sys$i.lean"; done
for p in C_syseq C_cand D_geom E_ub F_stress G_fin H_nf M_reduce N_local; do L="$L parts/$p.lean"; done
/usr/bin/python3 -I generators/build.py P13Main.lean $L
