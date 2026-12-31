#!/usr/bin/env python3
# Ported from Research/ExactOptimalityP16/discovery/prod16.py by port_export13.py, 2026-12-24.
"""Discovery tooling: production emission of the p = 13 far-field subtrees, resumable.
usage: prod13.py TASKS OUTDIR NTHREADS CAP [SEED]
Writes OUTDIR/<id>.txt for every task of TASKS without a finished file, in random order (so partial sums estimate the
total).  Untrusted: the Lean kernel checks what is built from the output."""
import sys, os, random, subprocess
tasks, out, nt, cap = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
seed = int(sys.argv[5]) if len(sys.argv) > 5 else 1
os.makedirs(out, exist_ok=True)
L = open(tasks).read().split('TASK ')[1:]
def done(i):
    try:
        with open(f'{out}/{i}.txt', 'rb') as f:
            f.seek(0, 2); f.seek(max(0, f.tell() - 200)); return b'ENDTASK' in f.read()
    except FileNotFoundError: return False
todo = [t for t in L if not done(t.split('\n', 1)[0].strip())]
random.Random(seed).shuffle(todo)
print(len(L), 'tasks,', len(todo), 'to do', flush=True)
if not todo: sys.exit()
tf = f'{out}/todo.tasks'
open(tf, 'w').write(''.join('TASK ' + t for t in todo))
opts = open('opts_prod3.txt').read().split()
sys.exit(subprocess.call(['nice', '-n', '19', './loc13m_prod3', 'emit', 'runs/ff13/loc13_consts.txt', tf, nt, cap, out] + opts,
                         stdout=open(f'{out}.log', 'a')))
