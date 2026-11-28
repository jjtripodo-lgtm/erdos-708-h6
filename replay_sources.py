#!/usr/bin/env python3
"""Rebuild the complete private project source closure against pinned Mathlib.

Supply LEAN_BIN (verified official toolchain) and H6_MATHLIB_PATHS (only pinned
external package build library paths, delimited with os.pathsep).
"""
import concurrent.futures as cf
import os
from contextlib import nullcontext
from pathlib import Path
import re
import subprocess
import tempfile

root = Path(__file__).resolve().parent
order = (root / 'MODULE_ORDER.txt').read_text().splitlines()
known = set(order)
lean = os.environ.get('LEAN_BIN', 'lean')
external = os.environ['H6_MATHLIB_PATHS']
files = {m: root.joinpath(*m.split('.')).with_suffix('.lean') for m in order}
deps = {}
for m, p in files.items():
    code = re.sub(r'(?s)/-.*?-/', '', p.read_text())
    deps[m] = {d for line in re.findall(
        r'(?m)^\s*(?:(?:public|private|meta) )?import\s+([^\n]+)', code)
                for d in line.split('--')[0].split() if d in known}

jobs = int(os.environ.get('H6_JOBS', 4))
chosen = os.environ.get('H6_OUTPUT')
with (nullcontext(chosen) if chosen else tempfile.TemporaryDirectory(prefix='h6-rebuild-')) as tmp:
    outdir = Path(tmp)
    env = {**os.environ, 'LEAN_PATH': str(outdir) + os.pathsep + external}
    def build(m):
        o = outdir.joinpath(*m.split('.')).with_suffix('.olean')
        o.parent.mkdir(exist_ok=True, parents=True)
        if chosen and o.is_file():
            born = o.stat().st_mtime_ns
            if files[m].stat().st_mtime_ns <= born and all(
                outdir.joinpath(*d.split('.')).with_suffix('.olean').stat().st_mtime_ns <= born
                for d in deps[m]):
                return subprocess.CompletedProcess([], 0, 'Reused this run’s already rebuilt module.\n', '')
        return subprocess.run([lean, '-t0', '--root=' + str(root), '-o', str(o),
                               str(files[m])], env=env, text=True, capture_output=True)
    pending, running, done, failed = set(order), {}, set(), set()
    with cf.ThreadPoolExecutor(max_workers=jobs) as pool:
        while pending or running:
            for m in order:
                if m in pending and deps[m] <= done and len(running) < jobs:
                    pending.remove(m)
                    running[pool.submit(build, m)] = m
            if not running:
                if failed: break
                raise RuntimeError('Source graph is not acyclic')
            ready, _ = cf.wait(running, return_when=cf.FIRST_COMPLETED)
            for fut in ready:
                m = running.pop(fut)
                res = fut.result()
                print(f'[{len(done)+1}/{len(order)}] {m} exit={res.returncode}', flush=True)
                # Public receipt does not disclose the private execution directory.
                print((res.stdout + res.stderr).replace(str(root) + '/', ''), end='', flush=True)
                if res.returncode:
                    failed.add(m)
                else:
                    done.add(m)
    if failed:
        raise SystemExit('FAILED: ' + ', '.join(sorted(failed)))
    print(f'PASS: rebuilt all {len(done)} local proof modules from source at trust level zero.')
