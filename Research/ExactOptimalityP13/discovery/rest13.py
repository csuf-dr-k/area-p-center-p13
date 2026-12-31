#!/usr/bin/env python3
"""Discovery tooling: write the first-stage tasks that still need work.
usage: rest13.py TASKS EMDIR HEAVY_OUT LIGHT_OUT    heavy = capped in EMDIR; light = no finished file in EMDIR"""
import sys, os
T = [(t.split('\n', 1)[0].strip(), 'TASK ' + t) for t in open(sys.argv[1]).read().split('TASK ')[1:]]; H, L = [], []
for i, t in T:
    try:
        with open(f'{sys.argv[2]}/{i}.txt', 'rb') as f: f.seek(0, 2); f.seek(max(0, f.tell() - 200)); e = f.read()
    except FileNotFoundError: e = b''
    if b'ENDTASK' not in e: L.append(t)
    elif b'CAPPED' in e: H.append(t)
open(sys.argv[3], 'w').write(''.join(H)); open(sys.argv[4], 'w').write(''.join(L)); print('tasks', len(T), 'heavy', len(H), 'light', len(L))
