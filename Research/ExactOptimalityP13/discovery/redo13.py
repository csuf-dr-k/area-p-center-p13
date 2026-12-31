#!/usr/bin/env python3
"""Discovery tooling: regenerate subtrees that the exact exporter rejected (rare rounding failures), with changed options.
usage: redo13.py TASKS[,TASKS...] CKDIR NTHREADS OUTDIR 'EXTRA OPTIONS' ID...
Emits the listed tasks to OUTDIR with the extra options, exports them into CKDIR.  Untrusted; the kernel checks the result."""
import sys, os, subprocess
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import chunk13
sys.setrecursionlimit(100000)
tf, ck, nt, out, extra = sys.argv[1:6]; ids = set(sys.argv[6:]); os.makedirs(out, exist_ok=True)
T = [t for f in tf.split(',') for t in open(f).read().split('TASK ')[1:] if t.split('\n', 1)[0].strip() in ids]
open(out + '/redo.tasks', 'w').write(''.join('TASK ' + t for t in T))
drop = [e.split('=')[0] + '=' for e in extra.split() if '=' in e]
opts = [o for o in open('opts_prod3.txt').read().split() if not any(o.startswith(d) for d in drop)] + extra.split()
subprocess.run(['nice', '-n', '19', './loc13m_prod3', 'emit', 'runs/ff13/loc13_consts.txt', out + '/redo.tasks', nt, '100000', out] + opts, check=True, stdout=open(out + '.log', 'a'))
for i in sorted(ids):
    r = chunk13.work((f'{out}/{i}.txt', f'{ck}/{i}.pkl', int(i))); print(r[0], r[1], r[2].get('M'), flush=True)
