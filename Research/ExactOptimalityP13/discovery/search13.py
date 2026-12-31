#!/usr/bin/env python3
"""Discovery tooling: bring the far-field search to completion without supervision (replaces finish13.py; resumable).
usage: search13.py PID[,PID...] EMDIR[,EMDIR...]     (run in discovery/; PIDs: running emissions, EMDIRs: their output)
Loop: export finished subtrees (chunk13); regenerate rejected ones with other options (redo); split capped ones: skeleton
runs/prod/sub/<id>.skel, children ids <id>.base + frontier index, emitted to runs/prod/em4_<n>.  Ends when every first-stage
subtree is exported or completely split, and writes runs/prod/SEARCH_COMPLETE.  Untrusted; the Lean kernel checks the library."""
import sys, os, subprocess, time, re, json, glob
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from chunk13 import replay, Cutter, Bad, Fail
sys.setrecursionlimit(100000)
R = 'runs/prod'; CK, SUB = R + '/ck', R + '/sub'; TF = R + '/s17.tasks'; N19 = ['nice', '-n', '19']; PY = '/usr/bin/python3'
CAP, DEPTH = '100000', '10'; pids = [p for p in sys.argv[1].split(',') if p]; ems = [R + '/em'] + sys.argv[2].split(','); os.makedirs(SUB, exist_ok=True)
REDO = ['cpr=0.04', 'cpr=0.03', 'cpr=0.06', 'cpr=0.045', 'cpr=0.05 mwrw=0.7', 'cpr=0.05 mwrw=0.6']
sf = R + '/search_state.json'; ST = json.load(open(sf)) if os.path.exists(sf) else dict(round={}, base=1000000, em=[])
ems += [e for e in ST['em'] if e not in ems]
def log(*a): print(time.strftime('%m-%d %H:%M'), *a, flush=True)
def save(): json.dump(ST, open(sf + '.t', 'w')); os.replace(sf + '.t', sf)
def run(*a, out=None):
    r = subprocess.run([*N19, *a], stdout=open(out, 'a') if out else subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    if r.returncode: log('FAILED', ' '.join(a)[:200], (r.stderr or '')[-800:]); sys.exit('STOPPED: command failed')
    return r.stdout or ''
def alive(): return [p for p in pids if os.path.exists('/proc/' + p)]
def threads():
    n = open(R + '/threads').read().strip() if os.path.exists(R + '/threads') else ''     # shares the cores with the library build
    return n if n.isdigit() and 1 <= int(n) <= 30 else {0: '30', 1: '16'}.get(len(alive()), '6')
def tasks():
    d = {}
    for f in [TF] + glob.glob(SUB + '/*.child'):
        for t in open(f).read().split('TASK ')[1:]: d[t.split('\n', 1)[0].strip()] = 'TASK ' + t
    return d
def text(f): return open(f).read() if os.path.exists(f) else ''
def have(i): return os.path.exists(f'{CK}/{i}.pkl')
def missing(i):
    """leaves of the split tree below subtree i that are not exported yet"""
    if have(i): return []
    if not os.path.exists(f'{SUB}/{i}.child'): return [i]
    return [m for c in re.findall(r'^TASK (\d+)', open(f'{SUB}/{i}.child').read(), re.M) for m in missing(c)]
def emit(ids, em, extra=''):
    T = tasks(); os.makedirs(em, exist_ok=True)
    todo = [i for i in ids if not (os.path.exists(f'{em}/{i}.txt') and 'ENDTASK' in open(f'{em}/{i}.txt').read()[-300:])]
    if not todo: return
    open(em + '/todo.tasks', 'w').write(''.join(T[i] for i in todo)); drop = [e.split('=')[0] + '=' for e in extra.split() if '=' in e]
    opts = [o for o in open('opts_prod3.txt').read().split() if not any(o.startswith(d) for d in drop)] + extra.split(); n = threads()
    log('emit', len(todo), 'tasks to', em, extra, 'threads', n)
    run('./loc13m_prod3', 'emit', 'runs/ff13/loc13_consts.txt', em + '/todo.tasks', n, CAP, em, *opts, out=em + '.log')
def exact(f):
    """exact replay and packing of a skeleton; '' if fine"""
    try: b, t, _ = replay(open(f).read().split('\n')); Cutter('u').build(t, {}, lambda k, C: ('x', 'c%d' % k, 0.05)); return ''
    except (Bad, Fail) as e: return '%s %s' % (type(e).__name__, e)
def split(i):
    p = f'{SUB}/{i}'
    if os.path.exists(p + '.child'): return
    open(p + '.root', 'w').write([l for l in tasks()[i].split('\n') if l.startswith('ROOT ')][0] + '\n')
    for c in ('0.05', '0.04', '0.03', '0.06'):
        opts = [o for o in open('opts_prod3.txt').read().split() if not o.startswith('cpr=')] + ['cpr=' + c, 'skelroot=' + p + '.root']
        run('./loc13m_prod3', 'skel', 'runs/ff13/loc13_consts.txt', DEPTH, threads(), p, *opts, out=p + '.log'); e = exact(p + '.skel')
        if not e: break
        log('skeleton of', i, 'with cpr', c, 'rejected:', e)
    else: sys.exit('STOPPED: skeleton of %s rejected' % i)
    ch = open(p + '.tasks').read().split('TASK ')[1:]; b = ST['base']; ST['base'] = b + (len(ch) // 1000 + 1) * 1000; save(); open(p + '.base', 'w').write(str(b))
    open(p + '.t', 'w').write(''.join('TASK %d\n%s' % (b + int(t.split('\n', 1)[0]), t.split('\n', 1)[1]) for t in ch)); os.replace(p + '.t', p + '.child')
    log('split', i, 'into', len(ch), 'boxes from id', b)
while True:
    live = alive(); bad, cap = [], []
    for em in ems:
        if not os.path.isdir(em): continue
        o = run(PY, 'chunk13.py', em, CK, '6'); bad += re.findall(r'^(\d+) ERR', o, re.M)
        if em != R + '/em': cap += [i for i in re.findall(r'^ENDTASK (\d+) explored 10000[01] tree 0 ', text(em + '.log'), re.M)]
    cap = [i for i in dict.fromkeys(cap) if not have(i) and not os.path.exists(f'{SUB}/{i}.child')]
    bad = [i for i in dict.fromkeys(bad) if not have(i)]
    if bad:
        by = {}
        for i in bad: by.setdefault(ST['round'].get(i, 0), []).append(i)
        for k, L in sorted(by.items()):
            if k >= len(REDO): log('GIVING UP on', L); sys.exit('STOPPED: subtrees rejected with every option set: %s' % L)
            em = f'{R}/redo4_{k}'; emit(L, em, REDO[k]); o = run(PY, 'chunk13.py', em, CK, '6')
            for i in L: ST['round'][i] = k + 1
            save(); log('redo round', k, 'of', len(L), 'still rejected', [i for i in L if not have(i)][:20])
    if cap:
        for i in cap: split(i)
    new = [c for f in glob.glob(SUB + '/*.child') for c in re.findall(r'^TASK (\d+)', open(f).read(), re.M)]
    done = {i for e in ems for i in re.findall(r'^ENDTASK (\d+) ', text(e + '.log'), re.M)} if ST['em'] else set()
    new = [i for i in new if i not in done and not have(i)]
    if new:
        em = f"{R}/em4_{len(ST['em'])}"; ST['em'].append(em); save(); emit(new, em); ems.append(em); continue
    if not live and not bad and not cap:
        m = [x for i in re.findall(r'^TASK (\d+)', open(TF).read(), re.M) for x in missing(i)]
        if m: log('missing', len(m), m[:20]); sys.exit('STOPPED: no work left but %d subtrees are missing' % len(m))
        open(R + '/SEARCH_COMPLETE', 'w').write(time.strftime('%Y-%m-%dT%H:%M:%SZ\n', time.gmtime())); log('SEARCH COMPLETE'); break
    if not bad and not cap: time.sleep(300)
