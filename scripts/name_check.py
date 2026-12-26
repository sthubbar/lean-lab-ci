#!/usr/bin/env python3
"""Refuse file names that break a Windows checkout or confuse tools.
Usage: name_check.py [BASE_REF]   with BASE_REF: check only paths added or renamed since it
       name_check.py --all        check every tracked path
Exit 1 and print one line per bad path. Rules: reserved device names, trailing dot or space,
any of : ? * \\ < > " | , any non printable ASCII character, path over 240 characters,
two paths equal ignoring case."""
import os, re, subprocess, sys, collections
NOWIN = 0x08000000 if os.name == "nt" else 0  # never a git window on Steve's PC
RES = {'CON','PRN','AUX','NUL'} | {f'COM{i}' for i in range(1,10)} | {f'LPT{i}' for i in range(1,10)}
def problems(path):
    why = []
    for c in path.split('/'):
        if c.split('.')[0].upper() in RES: why.append('reserved name')
        if c.endswith('.') or c.endswith(' '): why.append('trailing dot or space')
        if re.search(r'[:?*\\<>"|]', c): why.append('forbidden character')
    if len(path) > 240: why.append('path over 240')
    if any(ord(ch) < 32 or ord(ch) > 126 for ch in path): why.append('not plain ASCII')
    return sorted(set(why))
def git(*a):
    return subprocess.run(['git', *a], capture_output=True, check=True, creationflags=NOWIN).stdout.decode('utf-8', 'surrogateescape')
def main(argv):
    if argv and argv[0] != '--all':
        paths = [p for p in git('diff', '--name-only', '--diff-filter=AR', '-z', argv[0] + '...HEAD').split('\0') if p]
    else:
        paths = [p for p in git('ls-files', '-z').split('\0') if p]
    bad = [(p, w) for p in paths if (w := problems(p))]
    seen = collections.defaultdict(list)
    for p in [p for p in git('ls-files', '-z').split('\0') if p]: seen[p.lower()].append(p)
    chk = set(paths)
    for v in seen.values():
        if len(v) > 1 and chk & set(v):
            bad += [(p, ['case collision']) for p in v if p in chk]
    for p, w in bad: print(f'BAD NAME\t{p!r}\t{",".join(w)}')
    return 1 if bad else 0
if __name__ == '__main__': sys.exit(main(sys.argv[1:]))
