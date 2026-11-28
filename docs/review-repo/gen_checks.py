#!/usr/bin/env python3
"""Write docs/review-repo/NameCheck.lean: one `#check @N` per namespaced Lean name cited in the
top-level and per-result docs and papers. Run from the repository root, then from lean/:
  lake env lean ../docs/review-repo/NameCheck.lean
Names that fail print 'unknown identifier/constant'. Only already-built modules are imported."""
import re, subprocess, os
root = subprocess.run(['git', 'rev-parse', '--show-toplevel'], capture_output=True, text=True).stdout.strip()
os.chdir(root)
docs = ['README.md', 'kazazi-backbite-conjecture/README.md', 'kazazi-backbite-conjecture/LEAN_STATUS.md',
        'graffiti-343/README.md', 'frankl-lean/README.md', 'frankl-lean/VERIFICATION.md',
        'liu-psd-hypothesis/VERIFICATION.md', 'liu-psd-hypothesis/REPORT.md',
        'kazazi-backbite-conjecture/paper/kazazi-backbite.tex', 'graffiti-343/paper/graffiti343.tex',
        'liu-psd-hypothesis/paper/liu-psd.tex', 'frankl-lean/paper/weighted-union-closed.tex']
roots = ('Kazazi.', 'Liu.', 'LiuHead.', 'Graffiti343.', 'Frankl', 'EntIneq.', 'Sharp1.')
names = {}
for d in docs:
    for i, line in enumerate(open(d, encoding='utf-8'), 1):
        for m in re.finditer(r"[`{]@?([A-Z][\w']*(?:\.[\w'\\]+)+)[`}]", line):
            n = m.group(1).replace('\\_', '_').replace('\\', '')
            if n.startswith(roots) and not re.search(r'\.(lean|md|py)$', n) and not re.match(r'^Kazazi\.(KLCerts|KLCertsOre|L3Cert)\.', n):
                names.setdefault(n, f'{d}:{i}')
mods = ['Kazazi.Theorem', 'Kazazi.Ore.Theorem', 'Kazazi.L3.Theorem', 'Liu', 'LiuHead', 'Graffiti343'] + \
       sorted(os.path.basename(f)[:-5] for f in os.listdir('lean') if re.match(r'(Frankl\w*|EntIneq|Sharp1)\.lean$', f))
with open('docs/review-repo/NameCheck.lean', 'w') as o:
    o.write(''.join(f'import {m}\n' for m in mods))
    for n, w in sorted(names.items()):
        o.write(f'-- {w}\n#check @{n}\n')
print(len(names), 'names')
