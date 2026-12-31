#!/usr/bin/env python3
"""Discovery tooling: second stage for capped production tasks.
usage: sub13.py EMDIR[,EMDIR...] DEPTH NTHREADS OUTTASKS
For every capped task without a skeleton in runs/prod/sub: skeleton of its box to DEPTH further splits (<id>.skel), and one
task file OUTTASKS with all frontier boxes, ids (id + 1) * 100000 + frontier index.  Untrusted; the kernel checks the result."""
import sys, os, subprocess
SUB = 'runs/prod/sub'; os.makedirs(SUB, exist_ok=True); K = 100000
opts = open('opts_prod3.txt').read().split(); out = []
for em in sys.argv[1].split(','):
    for f in sorted(os.listdir(em)):
        if not f.endswith('.txt'): continue
        L = open(f'{em}/{f}').read(4000).split('\n')
        if 'CAPPED' not in L: continue
        i = int(f[:-4]); root = [l for l in L if l.startswith('ROOT ')][0]; pre = f'{SUB}/{i}'
        if not os.path.exists(pre + '.tasks'):
            open(pre + '.root', 'w').write(root + '\n')
            subprocess.run(['nice', '-n', '19', './loc13m_prod3', 'skel', 'runs/ff13/loc13_consts.txt', sys.argv[2], sys.argv[3], pre] + opts + ['skelroot=' + pre + '.root'], check=True, stdout=open(pre + '.log', 'w'))
            print(i, open(pre + '.log').read().strip().split('\n')[-1], flush=True)
        for t in open(pre + '.tasks').read().split('TASK ')[1:]:
            j, r = t.split('\n', 1); out.append('TASK %d\n%s' % ((i + 1) * K + int(j), r))
open(sys.argv[4], 'w').write(''.join(out)); print(len(out), 'second-stage tasks')
