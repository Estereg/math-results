#!/usr/bin/env python3
"""Kernel replay (lake env leanchecker) of every module of Kazazi/L3 and Kazazi/L3Cert, one at a
time, under the repo's memory rules. Writes replay.tsv next to this script.
Usage: python3 -I replay.py [module ...]"""
import os, sys, time, subprocess, glob, shlex
here = os.path.dirname(os.path.abspath(__file__))
lean = os.path.normpath(os.path.join(here, '..', '..', 'lean'))
os.environ['PATH'] = os.path.expanduser('~/.elan/bin') + ':' + os.environ['PATH']
mods = sys.argv[1:] or [p[:-5].replace('/', '.') for p in
        sorted(glob.glob('Kazazi/L3/*.lean', root_dir=lean)) +
        sorted(glob.glob('Kazazi/L3Cert/**/*.lean', root_dir=lean, recursive=True))]
out = os.path.join(here, 'replay.tsv')
with open(out, 'w') as f:
    f.write('module\tseconds\tmaxrss_MB\texit\toutput\n')
    for m in mods:
        # LEAN_WRAP: optional command prefix, e.g. 'flock <lockfile> systemd-run --user --scope -q -p MemoryMax=7G'
        cmd = shlex.split(os.environ.get('LEAN_WRAP', '')) + ['lake', 'env', 'leanchecker', m]
        t0 = time.time()
        p = subprocess.Popen(cmd, cwd=lean, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        outb = p.stdout.read()
        _, status, ru = os.wait4(p.pid, 0)
        dt = time.time() - t0
        code = os.waitstatus_to_exitcode(status)
        msg = outb.decode(errors='replace').replace('\n', ' | ')[:300]
        f.write(f'{m}\t{dt:.1f}\t{ru.ru_maxrss/1024:.0f}\t{code}\t{msg}\n'); f.flush()
    f.write('# done\n')
