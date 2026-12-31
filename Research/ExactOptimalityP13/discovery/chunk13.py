#!/usr/bin/env python3
# Ported from Research/ExactOptimalityP16/discovery/chunk16.py by port_export13.py, 2026-12-24.
"""Discovery tooling: turn finished engine streams (prod13.py) into packed tree chunks for the certificate library.
usage: chunk13.py EMDIR CKDIR NPROC [LIMIT_SECONDS]
For each EMDIR/<id>.txt with an ENDTASK line and no CKDIR/<id>.pkl: replay in exact integers, export every M leaf, pack the
nodes, cut the tree into chunks of at most LIM leaves, write CKDIR/<id>.pkl = (rest tree, chunks, statistics).
Tree: ('s', code, l, r, w) | ('t', code, w) | ('x', cid, w): w = leaf weight.  Chunk: (cid, box literal, tree, weight).
Nothing here is trusted: the Lean kernel checks the library built from it."""
import sys, os, pickle, time, multiprocessing as mp
from pack13 import *
LIM = 40


def code(t, stats):
    """Packed code of one node."""
    if t[0] == 's':
        _, gs, q, m = t[:4]
        return enc_node(0, gs, Bits().add(q & 1, 1).add(q >> 1, 4).add(m, 24)).v, 0
    _, gs, u = t[:3]; p = Bits(); w = 0
    if u[0] == 'm':
        L = parse(u[2])[0]
        _, steps, tr, st = export_leaf(L, u[1]); p = enc_cert(steps, tr); w = 1
        for k, v in st.items(): stats[k] = stats.get(k, 0) + v
        stats['M'] = stats.get('M', 0) + 1
    elif u[0] in 'wp':
        for x in u[1:]: p.add(x, 24)
    elif u[0] in 'enz': p.add(u[1], 24)
    c = enc_node(TAG[u[0]], gs, p)
    stats['bits'] = stats.get('bits', 0) + c.n
    return c.v, w


class Cutter:
    def __init__(self, pre): self.pre, self.ch = pre, []

    def cut(self, t, box):
        cid = '%s_%d' % (self.pre, len(self.ch)); self.ch.append((cid, enc_box(box), t, t[-1])); return ('x', cid, 0.05)

    def build(self, t, stats, sub=None):
        """Packed tree of t; subtrees are cut off so that every piece stays below LIM.  sub(j): packed tree of frontier j."""
        if t[0] == 's':
            c, w = code(t, stats); l = self.build(t[4], stats, sub); r = self.build(t[5], stats, sub)
            while l[-1] + r[-1] + 0.05 > LIM:
                if l[-1] >= r[-1]: l = self.cut(l, t[4][-1])
                else: r = self.cut(r, t[5][-1])
            return ('s', c, l, r, l[-1] + r[-1] + 0.05)
        if t[2][0] == 'x':
            if t[1]: raise Bad('contracted frontier node')
            return sub(t[2][1], t[2][2])
        c, w = code(t, stats); return ('t', c, w + 0.05)


def work(a):
    src, dst, i = a
    try:
        L = open(src).read().split('\n')
        if any(l.startswith('CAPPED') for l in L): return i, 'capped', {}   # second stage: sub13.py
        B, t, _ = replay(L); st = {}; cu = Cutter('g%d' % i); r = cu.build(t, st)
        pickle.dump((B, r, cu.ch, st), open(dst + '.tmp', 'wb'), 4); os.rename(dst + '.tmp', dst)
        return i, 'ok', st
    except (Bad, Fail) as e: return i, 'ERR %s %s' % (type(e).__name__, e), {}


if __name__ == '__main__':
    sys.setrecursionlimit(100000)
    em, ck, np = sys.argv[1], sys.argv[2], int(sys.argv[3]); tl = float(sys.argv[4]) if len(sys.argv) > 4 else 1e9
    os.makedirs(ck, exist_ok=True); t0 = time.time()
    have = {f[:-4] for f in os.listdir(ck) if f.endswith('.pkl')}
    done = [l.split()[1] for l in open(em + '.log') if l.startswith('ENDTASK')]
    todo = [(f'{em}/{i}.txt', f'{ck}/{i}.pkl', int(i)) for i in done if i not in have]
    tot = {}; n = bad = 0
    with mp.Pool(np) as pool:
        for i, s, st in pool.imap_unordered(work, todo, chunksize=1):
            n += 1
            if s not in ('ok', 'capped'): bad += 1; print(i, s, flush=True)
            for k, v in st.items(): tot[k] = tot.get(k, 0) + v
            if time.time() - t0 > tl: pool.terminate(); break
    m = max(1, tot.get('M', 0))
    print('tasks', n, 'bad', bad, 'M', tot.get('M', 0), 'bytes/M %.0f' % (tot.get('bits', 0) / 8 / m), 'sec %.0f' % (time.time() - t0),
          'cpu/M %.3f' % ((time.time() - t0) * np / m), 'ops/M %.0f' % (tot.get('ops', 0) / m), 'ops %.4g' % tot.get('ops', 0))
