#!/usr/bin/env python3
"""Regenerate chosen subtrees of the p = 13 far-field search and compare them with the published library.  (Written 2026-12-31.)
usage: python3 reproduce13.py [--random N] [--seed S] [--max-seconds T] [--threads K] [--work DIR] [SUBTREE ...]     (run in discovery/)

For every chosen subtree of data/subtrees.csv the search program is run with the engine version and the options that produced the
published certificate; its output is replayed in exact integers (chunk13.py) and written as Lean text (libfmt13.py).  This text must
then occur word for word in ../cert/P13Cert: the subtree's own theorems in the modules named by data/lib_state.json, its remaining
tree (all of it for a small subtree) in one of the joining modules K*.  The first call compiles the search programs and computes the
first-stage skeleton (about 20 minutes of CPU time); later calls reuse both.
A difference does not affect the proof, which is checked by the Lean kernel: another processor or compiler may round differently
and lead the search to another, equally valid certificate."""
import argparse, csv, hashlib, json, os, pickle, random, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__)); os.chdir(HERE); sys.path.insert(0, HERE); sys.setrecursionlimit(200000)
import libfmt13
FLAGS = '-O3 -ffast-math -fno-finite-math-only -march=native -std=c++17 -pthread'.split()
SRC = {'1': 'engine1/loc13m.cpp', '2': 'engine2/loc13m.cpp', '3': 'engine3/loc13m.cpp', '4': 'loc13m.cpp'}
BIN = {'1': './loc13m_prod', '2': './loc13m_prod2', '3': './loc13m_prod3', '4': './loc13m_prod4'}
OPT = {'1': 'opts_prod.txt', '2': 'opts_prod2.txt', '3': 'opts_prod3.txt', '4': 'opts_prod4.txt'}
CONSTS, NUMBER = 'runs/ff13/loc13_consts.txt', re.compile(r'0x[0-9a-f]+')
SKELETON = {'skel': 'bd8996dd0e2eba2a7e112e96bdf6852e77a06b82baf83fb8f59826d14250e40c', 'tasks': 'd55edda47efb350997ee478fc01deb39f934e31e5f4017ad142e50c4962bc09e'}


def run(cmd, log):
    with open(log, 'a') as f:
        if subprocess.call(['nice', '-n', '19'] + cmd, stdout=f, stderr=subprocess.STDOUT): sys.exit('FAILED: %s   (see %s)' % (' '.join(cmd)[:300], log))


def options(engine, changed=''):
    drop = tuple(e.split('=')[0] + '=' for e in changed.split())
    return [o for o in open(OPT[engine]).read().split() if not (drop and o.startswith(drop))] + changed.split()


def tasks(path):
    return {t.split('\n', 1)[0].strip(): t.split('\n', 1)[1] for t in open(path).read().split('TASK ')[1:]}


def source(t):
    """Lean text of a packed tree (libfmt13.src) with a mark in place of the numbers of the referenced theorems"""
    if t[0] == 's': return '(.s %s %s %s)' % (hex(t[1]), source(t[2]), source(t[3]))
    return '(.t %s)' % (hex(t[1]) if t[0] == 't' else '\0')


def occurs(parts, s):
    """do the parts occur in s one after the other, with one number between two parts?"""
    p = s.find(parts[0])
    while p >= 0:
        q = p + len(parts[0])
        for x in parts[1:]:
            m = NUMBER.match(s, q)
            if not m or not s.startswith(x, m.end()): break
            q = m.end() + len(x)
        else: return True
        p = s.find(parts[0], p + 1)
    return False


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--random', type=int, default=0, metavar='N'); ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--max-seconds', type=float, default=60, help='random choice only among subtrees whose recorded search time is at most this')
    ap.add_argument('--threads', type=int, default=2); ap.add_argument('--work', default='runs/reproduce'); ap.add_argument('subtree', nargs='*')
    a = ap.parse_args()
    T = {r['subtree']: r for r in csv.DictReader(open('data/subtrees.csv'))}
    splits = sorted((int(r['first_child_id']), int(r['children']), r['parent']) for r in csv.DictReader(open('data/splits.csv')))
    ids = list(dict.fromkeys(a.subtree))
    if a.random: ids += random.Random(a.seed).sample([i for i in T if i not in ids and float(T[i]['seconds']) <= a.max_seconds], a.random)
    if not ids or any(i not in T for i in ids): sys.exit('give subtree ids from data/subtrees.csv or --random N')
    W = a.work; os.makedirs(W, exist_ok=True); nt = str(a.threads)

    # search programs and first-stage skeleton
    for e in {T[i]['engine'] for i in ids} | {'1'} | ({'3'} if any(int(i) >= 1000000 for i in ids) else set()):
        if not os.path.exists(BIN[e]): run(['g++', *FLAGS, '-o', BIN[e], SRC[e]], W + '/compile.log')
    if not os.path.exists(W + '/s17.tasks'):
        print('first-stage skeleton ...', flush=True); run([BIN['1'], 'skel', CONSTS, '17', nt, W + '/s17', *options('1')], W + '/s17.log')
    same = all(hashlib.sha256(open(f'{W}/s17.{k}', 'rb').read()).hexdigest() == h for k, h in SKELETON.items())
    print('first-stage skeleton:', 'identical to the original' if same else 'DIFFERENT from the original (see the note in the docstring)')
    box = tasks(W + '/s17.tasks')

    def find(i):
        """box of subtree i; boxes with ids from 1000000 on come from second-stage skeletons"""
        if i not in box:
            b, n, parent = next(s for s in splits if s[0] <= int(i) < s[0] + s[1]); p = f'{W}/sub_{parent}'
            if not os.path.exists(p + '.tasks'):
                open(p + '.root', 'w').write([l for l in find(parent).split('\n') if l.startswith('ROOT ')][0] + '\n')
                run([BIN['3'], 'skel', CONSTS, '10', nt, p, *options('3', 'cpr=0.05'), 'skelroot=' + p + '.root'], p + '.log')
            for k, t in tasks(p + '.tasks').items(): box[str(b + int(k))] = t
        return box[i]

    # search, exact export
    em, ck = W + '/em', W + '/ck'; os.makedirs(em, exist_ok=True); groups = {}
    for i in ids: groups.setdefault((T[i]['engine'], T[i]['changed_options']), []).append(i)
    for k, ((e, x), g) in enumerate(sorted(groups.items())):
        g = [i for i in g if not os.path.exists(f'{ck}/{i}.pkl')]
        if g:
            open(f'{W}/{k}.tasks', 'w').write(''.join('TASK %s\n%s' % (i, find(i)) for i in g))
            print('engine', e, x, len(g), 'subtrees ...', flush=True); run([BIN[e], 'emit', CONSTS, f'{W}/{k}.tasks', nt, '100000', em, *options(e, x)], em + '.log')
    run([sys.executable, 'chunk13.py', em, ck, nt], W + '/chunk.log')

    # comparison with the library: the theorems of a subtree are in the modules W*, its remaining tree is part of a module K*
    st = json.load(open('data/lib_state.json')); lib, rest, res = {}, {}, {}
    for i in ids:
        if not os.path.exists(f'{ck}/{i}.pkl'): print('subtree', i, 'NOT EXPORTED'); continue
        _, r, ch, _ = pickle.load(open(f'{ck}/{i}.pkl', 'rb')); hit = 0; where = set()
        for cid, b, t, w in ch:
            m = st['chunk'].get(cid)
            if m and m not in lib: lib[m] = open(f'../cert/P13Cert/{m}.lean').read()
            if m and libfmt13.theorem(cid, b, t)[0] in lib[m]: hit += 1; where.add(m)
        rest[i] = source(r).split('\0'); res[i] = [len(ch), hit, sorted(where), None]
    for m in sorted(x['name'] for x in st['modules'] if x['name'].startswith('K')):
        left = [i for i in rest if res[i][3] is None]
        if not left: break
        s = open(f'../cert/P13Cert/{m}.lean').read()
        for i in left:
            if occurs(rest[i], s): res[i][3] = m
    good = 0
    for i, (n, hit, where, k) in res.items():
        ok = hit == n and k is not None; good += ok
        print('subtree', i, 'engine', T[i]['engine'], T[i]['changed_options'], 'relaxation leaves', T[i]['relaxation_leaves'], '| own theorems found: %d of %d' % (hit, n),
              '(%s)' % ', '.join(where[:4]) if where else '', '| remaining tree (%d characters): %s' % (sum(map(len, rest[i])), 'found in ' + k if k else 'NOT FOUND'), '' if ok else 'DIFFERENT')
    print('identical subtrees: %d of %d' % (good, len(ids))); sys.exit(0 if good == len(ids) else 1)


main()
