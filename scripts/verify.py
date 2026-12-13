#!/usr/bin/env python3
"""Check the input data, replay public statements and audit Lean's axiom reports."""
from collections import Counter
import hashlib
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
PROBE = ROOT / 'scripts' / 'Replay.lean'
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
REPORT = re.compile(r"^'([^'\n]+)' depends on axioms:\s*\[([^\[\]]*)\][ \t]*$", re.M)


def check_data():
    entries = (ROOT / 'scripts' / 'data.sha256').read_text(encoding='utf-8').splitlines()
    seen = set()
    for line in entries:
        digest, name = line.split('  ', 1)
        if not re.fullmatch(r'python/out/(riemann_siegel|euler_maclaurin)/zeros/'
                            r'(manifest\.json|zeros_[0-9]+\.txt)', name):
            raise ValueError(f'Unexpected data path {name!r}')
        path = ROOT / name
        if path in seen or path.is_symlink() or hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError(f'Invalid or duplicated data file {name}')
        seen.add(path)
    if len(seen) != 18 or seen != set((ROOT / 'python' / 'out').glob('*/zeros/*')):
        raise ValueError('Expected exactly the 18 listed input files')
    print('Verified 18 data files.', flush=True)


def check_reports(text, expected):
    if len(expected) != len(set(expected)) or not expected:
        raise ValueError('Missing or duplicated probe names')
    reports = REPORT.findall(text)
    if text.count('depends on axioms:') != len(reports) or 'does not depend on any axioms' in text:
        raise ValueError('Unexpected axiom report format')
    actual = Counter(name for name, _ in reports)
    wanted = Counter(expected)
    if actual != wanted:
        raise ValueError(f'Missing {wanted - actual}, extra {actual - wanted}')
    for name, raw in reports:
        items = [x.strip() for x in raw.split(',')]
        if len(items) != len(AXIOMS) or set(items) != AXIOMS:
            raise ValueError(f'Unexpected dependencies for {name}: {items}')
    print(f'Checked {len(reports)} declarations. Each uses propext, Classical.choice and Quot.sound.')


def main():
    check_data()
    if sys.argv[1:] == ['--data-only']:
        return
    if len(sys.argv) != 1:
        raise SystemExit('usage: python3 scripts/verify.py [--data-only]')
    expected = re.findall(r'^#print axioms (\S+)$', PROBE.read_text(encoding='utf-8'), re.M)
    if len(expected) != 43:
        raise ValueError('Expected 43 axiom commands in Replay.lean')
    run = subprocess.run(['lake', 'env', 'lean', '-j1', 'scripts/Replay.lean'], cwd=ROOT,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding='utf-8')
    print(run.stdout, end='', flush=True)
    run.check_returncode()
    check_reports(run.stdout, expected)


if __name__ == '__main__':
    main()
