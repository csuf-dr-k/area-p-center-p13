#!/bin/bash
# Build the certificate library with Lake.  usage: build_lib13.sh NJOBS MEM_GB TARGET...   (targets without the P13Cert. prefix)
# LEAN_NUM_THREADS bounds Lake's worker threads, hence the number of modules compiled at the same time.  Resumable: Lake
# skips modules that are up to date.  Log: runs/build/lib-<UTC>.log
renice -n 19 -p $$ >/dev/null; export PATH="$HOME/.elan/bin:$PATH"; N=$1; M=$2; shift 2
# runs/build/jobs (if present) overrides NJOBS, to share the cores with the search; at most 34 jobs, 8 GB each + 20 GB
D=$(cd "$(dirname "$0")" && pwd); J=$(cat "$D/runs/build/jobs" 2>/dev/null); [[ "$J" =~ ^[0-9]+$ ]] && [ "$J" -ge 1 ] && [ "$J" -le 34 ] && { N=$J; M=$((N * 8 + 20)); }
D=$(cd "$(dirname "$0")" && pwd); R=$(cd "$D/../../.." && pwd); mkdir -p "$D/runs/build"; L="${P13LOGDIR:-$D/runs/build}/lib-$(date -u +%Y%m%dT%H%M%SZ).log"
T=(); for t in "$@"; do T+=("P13Cert.$t:olean"); done
cd "$R" && LEAN_NUM_THREADS=$N systemd-run --user --scope -q -p MemoryMax=${M}G -p OOMPolicy=continue nice -n 19 /usr/bin/time -v lake build "${T[@]}" > "$L" 2>&1; rc=$?
echo "exit $rc log $L"; grep -E "^error|error:|warning:|Build completed|Some required" "$L" | cut -c1-240 | head -20; exit $rc
