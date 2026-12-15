#!/usr/bin/env python3
"""Type-correct negative controls. Run only in an idle disposable checkout.

Temporarily changes Challenge.lean, never Solution.lean or the configuration.
A compiler error, a different failed theorem or a failed checker is not a pass.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
CHALLENGE = ROOT / 'Challenge.lean'
TESTS = [
    ('temporal', 'infinite_accumulation', 'atTop z}.Infinite', 'atTop z}.Finite'),
    ('endpoint', 'infinite_accumulation', 'v i + 2 ≤', 'v i + 1 ≤'),
    ('period', 'aperiodic', '0 < p', '0 ≤ p'),
    ('offset', 'no_periodic_shadow', '2*v+k p+2', '2*v+k p+1'),
    ('terminal', 'fatal_progressions', 'x t = H (k+g)', 'x t = H (k+g+1)'),
    ('trap', 'noChartTrap', '∀ x, ¬ S x', '∀ x, S x'),
    ('start', 'counter_separation', 'visits 4 ∧ visits 1)', 'visits 4 ∧ visits 4)'),
    ('mirror', 'blank_dynamics', 's.2 (-z)', 's.2 z'),
    ('transition', 'blank_dynamics', 'R true 1, L false 3', 'R true 1, R false 3'),
]


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--inadvisably-no-sandbox', action='store_true')
    opts = parser.parse_args()
    cmd = ['lake', 'comparator']
    if opts.inadvisably_no_sandbox:
        cmd.append('--inadvisably-no-sandbox')
    config = json.loads((ROOT / 'comparator.json').read_text(encoding='utf-8'))
    names = {'BMO5.' + name for _, name, _, _ in TESTS}
    if set(config['theorem_names']) != names:
        raise RuntimeError('unexpected theorem list')
    clean = CHALLENGE.read_bytes()
    source = clean.decode('utf-8')
    cases = []
    for label, name, old, new in TESTS:
        start = source.index('theorem ' + name + ' ')
        end = source.index(':= by', start)
        section = source[start:end]
        if section.count(old) != 1:
            raise RuntimeError('ambiguous mutation ' + label)
        raw = (source[:start] + section.replace(old, new) + source[end:]).encode('utf-8')
        cases.append((label, name, old, new, raw))
    print('before', digest(clean), flush=True)
    try:
        for label, name, old, new, raw in cases:
            CHALLENGE.write_bytes(raw)
            result = subprocess.run(cmd, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT)
            log = result.stdout
            err = log.rsplit('error:', 1)[-1]
            if not (result.returncode == 1 and log.count('Build completed successfully') >= 2
                    and 'do not match' in err and 'BMO5.' + name in err):
                raise RuntimeError(f'{label}: expected a theorem mismatch, got:\n{log}')
            print(json.dumps(dict(label=label, theorem='BMO5.' + name, old=old, new=new,
                                  sha256=digest(raw), status=result.returncode,
                                  rejection=err.strip().splitlines()[0]),
                             ensure_ascii=False), flush=True)
    finally:
        CHALLENGE.write_bytes(clean)
        if CHALLENGE.read_bytes() != clean:
            raise RuntimeError('failed to restore challenge')
        print('restored', digest(clean), flush=True)
        subprocess.run(['lake', '--wfail', 'build'], cwd=ROOT, check=True)
    subprocess.run(cmd, cwd=ROOT, check=True)
    print(f'All {len(TESTS)} negative controls rejected; original accepted.')


if __name__ == '__main__':
    main()
