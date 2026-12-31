#!/usr/bin/env python3
# Ported from Research/ExactOptimalityP16/discovery/gencert16.py (sha256 275d6a1a5f9c50aa...) by port_gencert13.py, 2026-12-24.
"""Discovery tooling: write the certificate library P13Cert from packed chunks (chunk13.py), in waves.
usage: gencert13.py wave  CKDIR OUTDIR STATE.json [MODW]             modules of the packed subtrees not in an earlier wave
       gencert13.py final CKDIR OUTDIR STATE.json SKELETON [MODW]    skeleton modules; the last chunk is `root : Good ACC rootB`
       gencert13.py check CKDIR OUTDIR STATE.json                    module files match STATE (sha256), every chunk placed once
A module of a wave never changes later, so waves can be built while the search runs.  The Lean kernel checks everything."""
import sys, os, pickle, json, hashlib
from chunk13 import *
from libfmt13 import *
sys.setrecursionlimit(200000)


SUB = 'runs/prod/sub'      # skeletons of capped subtrees (search13.py): <id>.skel, child id = <id>.base + frontier index


def place(chunks, mod, pre, modw, out, S):
    """Group chunks (cid, box, tree, weight) into modules by reference level; write them; extend the state."""
    lev, txt = {}, {}
    for cid, box, t, w in chunks:
        o, refs = theorem(cid, box, t); lev[cid] = 1 + max([lev.get(q, -1) for q in refs], default=-1); txt[cid] = (o, refs)
    groups = []
    for l in range(max(lev.values(), default=-1) + 1):
        cur, cw = [], 0
        for cid, _, _, w in chunks:
            if lev[cid] != l: continue
            if cur and cw + w > modw: groups.append((l, cur, cw)); cur, cw = [], 0
            cur.append(cid); cw += w
        if cur: groups.append((l, cur, cw))
    for k, (l, cur, cw) in enumerate(groups):
        nm = '%s%04d' % (pre, k)
        for c in cur: mod[c] = nm
    for k, (l, cur, cw) in enumerate(groups):
        nm = '%s%04d' % (pre, k); imp = sorted({mod[q] for c in cur for q in txt[c][1]} - {nm})
        s = HEAD % '\npublic import '.join(['P13Cert.Check'] + ['P13Cert.' + i for i in imp]) + '\n'.join(txt[c][0] for c in cur) + '\nend P13.FF\n\nend\n'
        p = f'{out}/{nm}.lean'
        if os.path.exists(p): raise SystemExit(p + ' exists')
        open(p, 'w').write(s)
        S['modules'].append(dict(name=nm, level=l, weight=round(cw, 2), imports=imp, sha256=hashlib.sha256(s.encode()).hexdigest(), chunks=len(cur)))
    return groups


def main():
    cmd, ck, out, sf = sys.argv[1:5]; rest = sys.argv[5:]
    S = json.load(open(sf)) if os.path.exists(sf) else dict(waves=0, tasks={}, modules=[], chunk={}, stat={})
    os.makedirs(out, exist_ok=True); mod = S['chunk']
    if cmd == 'wave':
        modw = float(rest[0]) if rest else 1000.0; k = S['waves']; chunks = []
        new = sorted(int(f[:-4]) for f in os.listdir(ck) if f.endswith('.pkl') and f[:-4] not in S['tasks'])
        for i in new:
            b, r, ch, st = pickle.load(open(f'{ck}/{i}.pkl', 'rb')); chunks.extend(ch); S['tasks'][str(i)] = k
            for a, v in st.items(): S['stat'][a] = S['stat'].get(a, 0) + v
        g = place(chunks, mod, 'W%02d_' % k, modw, out, S); S['waves'] = k + 1
        print('wave', k, 'tasks', len(new), 'chunks', len(chunks), 'modules', len(g), 'weight %.0f' % sum(x[2] for x in g))
    elif cmd == 'final':
        skel = rest[0]; modw = float(rest[1]) if len(rest) > 1 else 1000.0; used = set(); chunks = []; st = {}

        def sub(j, B):
            if str(j) not in S['tasks']:
                if not os.path.exists(f'{SUB}/{j}.skel'): raise SystemExit('subtree %d is not in a wave' % j)
                b, t, _ = replay(open(f'{SUB}/{j}.skel').read().split('\n')); base = int(open(f'{SUB}/{j}.base').read())
                if b != B: raise Bad('box of skeleton %d' % j)
                c = Cutter('u%d' % j); r = c.build(t, st, lambda k, C: sub(base + k, C)); chunks.extend(c.ch); return r
            b, r, ch, _ = pickle.load(open(f'{ck}/{j}.pkl', 'rb'))
            if b != B: raise Bad('box of task %d' % j)
            if j in used: raise Bad('task %d twice' % j)
            used.add(j); return r
        B, t, _ = replay(open(skel).read().split('\n')); assert B == [tuple(b) for b in json.load(open('../leaf/rootacc.json'))['root']]
        cu = Cutter('sk'); r = cu.build(t, st, sub); chunks += cu.ch + [('root', None, r, r[-1])]
        if len(used) != len(S['tasks']): raise SystemExit('unused subtrees')
        for a, v in st.items(): S['stat'][a] = S['stat'].get(a, 0) + v
        g = place(chunks, mod, 'K', modw, out, S); S['root'] = mod['root']
        print('skeleton chunks', len(chunks), 'modules', len(g), 'root module', mod['root'], 'total M', S['stat'].get('M'), 'cert MB %.0f' % (S['stat']['bits'] / 8e6))
    else:
        bad = [m['name'] for m in S['modules'] if hashlib.sha256(open(f"{out}/{m['name']}.lean", 'rb').read()).hexdigest() != m['sha256']]
        files = {f[:-5] for f in os.listdir(out) if f.endswith('.lean')} - {m['name'] for m in S['modules']}
        print('modules', len(S['modules']), 'hash mismatches', bad, 'other files', sorted(files)); sys.exit(1 if bad else 0)
    json.dump(S, open(sf + '.tmp', 'w')); os.replace(sf + '.tmp', sf)


if __name__ == '__main__': main()
