#!/usr/bin/env python3
# Ported from Research/ExactOptimalityP16/generators/gen_lib.py (p = 13), 2026-12-24.
"""Write the hand-written modules of the certificate library: `Base.lean` (parts/, the reduction to `FarField`),
`Check.lean` (leaf/parts/, the far-field checker and its soundness) and `Final.lean` (main theorems).
usage: gen_lib.py OUTDIR ROOTMODULE     (OUTDIR = cert/P13Cert)"""
import sys, re, hashlib
from pathlib import Path
P = Path(__file__).resolve().parent.parent; out = Path(sys.argv[1]); out.mkdir(parents=True, exist_ok=True)
parts = re.findall(r'===== part `([^`]*)`', (P / 'P13Main.lean').read_text())
parts = [p for p in parts if not p.endswith('N_local.lean')]     # bundle for the local audit only
leaf = ['leaf/parts/%s.lean' % x for x in 'L0_pig L1_defs L2_geo L3_step L4_tip L5_dual L6_leaf T1_tree T2_root'.split()]


def module(imports, files, name, doc):
    s = 'module\n\n' + ''.join('public import %s\n' % i for i in imports)
    s += '\n/-! # %s\n\n%s\nNo `sorry`, no `admit`, no `axiom`, no `native_decide`. -/\n\n@[expose] public section\n' % (name, doc)
    for f in files:
        t = (P / f).read_text(); s += '\n/-! ===== part `%s` (sha256 %s...) ===== -/\n\n%s' % (f, hashlib.sha256(t.encode()).hexdigest()[:16], t)
    return s + '\nend\n'


def put(n, s):
    if not (out / n).exists() or (out / n).read_text() != s: (out / n).write_text(s)


put('Base.lean', module(['Mathlib'], parts, 'P13Cert.Base', 'Definitions, exact root, explicit cover, near field, finite improvement and the reduction to `FarField`.'))
put('Check.lean', module(['P13Cert.Base'], leaf, 'P13Cert.Check', 'The far-field checker, its soundness, the root box and the acceptance boxes.'))
put('Final.lean', module(['P13Cert.' + sys.argv[2]], ['cert_final.lean.in'] if (P / 'cert_final.lean.in').exists() else ['generators/final.lean.in'], 'P13Cert.Final', 'The main theorems.'))
