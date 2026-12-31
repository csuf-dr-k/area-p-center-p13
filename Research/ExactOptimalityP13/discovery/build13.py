#!/usr/bin/env python3
"""Discovery tooling: write and build the certificate library in waves while search13.py runs, then the final modules (resumable).
usage: build13.py [WAITPID]       (run in discovery/)
A wave is generated when at least WMIN bytes of packed subtrees are waiting (or the search is complete); a wave never changes
later.  After the last wave: skeleton modules K*, Base/Check/Final (generators/gen_lib.py) and `lake build P13Cert.Final`.
Every module is checked by the Lean kernel when Lake builds it; a build error stops the driver."""
import sys, os, subprocess, time, json, glob, shutil
R = 'runs/prod'; CK, SF, OUT = R + '/ck', R + '/lib_state.json', '../cert/P13Cert'; N19 = ['nice', '-n', '19']; PY = '/usr/bin/python3'; WMIN = 80e6
def log(*a): print(time.strftime('%m-%d %H:%M'), *a, flush=True)
def st(): return json.load(open(SF))
def run(*a, ok=False, cwd=None):
    r = subprocess.run([*N19, *a], capture_output=True, text=True, cwd=cwd); o = (r.stdout + r.stderr).strip()
    if r.returncode and not ok: log('FAILED', ' '.join(a)[:200], o[-1500:]); sys.exit('STOPPED')
    return r.returncode, o
def avail(): return int(next(l for l in open('/proc/meminfo') if l.startswith('MemAvailable')).split()[1]) / 1048576
def built(m):
    o = f'../../../.lake/build/lib/lean/P13Cert/{m}.olean'; return os.path.exists(o) and os.path.getmtime(o) >= os.path.getmtime(f'{OUT}/{m}.lean')
def build(ms):
    ms = [m for m in ms if not built(m)]
    if not ms: return
    for k in range(4):
        n = 26 if os.path.exists(R + '/SEARCH_COMPLETE') else 10; n = max(4, min(n, int((avail() - 60) / 8)))
        if shutil.disk_usage('.').free < 2e8: log("disk low")
        t = time.time(); rc, o = run('./build_lib13.sh', str(n), str(n * 8 + 20), *ms, ok=True); left = [m for m in ms if not built(m)]
        log('built', len(ms) - len(left), 'of', len(ms), 'jobs', n, 'wall %.0f s' % (time.time() - t), 'rc', rc)
        if not left: return
        bad = [l for l in o.split('\n') if 'error' in l and 'lean exited with code 137' not in l and 'code 9' not in l]
        log('left', len(left), left[:8], o[-1200:])
        if k and not any('137' in l or 'signal' in l.lower() for l in o.split('\n')): sys.exit('STOPPED: build errors')
        ms = left
    sys.exit('STOPPED: modules do not build')
if len(sys.argv) > 1:
    while os.path.exists('/proc/' + sys.argv[1]): time.sleep(20)
build([m['name'] for m in st()['modules']])
while True:
    full = os.path.exists(R + '/SEARCH_COMPLETE'); S = st()
    if 'root' in S: break
    new = [f for f in glob.glob(CK + '/*.pkl') if os.path.basename(f)[:-4] not in S['tasks']]; w = sum(os.path.getsize(f) for f in new)
    if new and (full or w >= WMIN):
        log(run(PY, 'gencert13.py', 'wave', CK, OUT, SF, '800')[1]); build([m['name'] for m in st()['modules']]); continue
    if full: log(run(PY, 'gencert13.py', 'final', CK, OUT, SF, R + '/s17.skel', '800')[1]); break
    time.sleep(120)
S = st(); log('root module', S['root']); build([m['name'] for m in S['modules']])
log(run(PY, 'gencert13.py', 'check', CK, OUT, SF)[1]); log(run(PY, '-I', 'generators/gen_lib.py', 'cert/P13Cert', S['root'], cwd='..')[1])
build(['Base', 'Check', 'Final'])
log('LIBRARY COMPLETE')
