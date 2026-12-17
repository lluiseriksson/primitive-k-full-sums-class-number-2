"""Fast continuous-integration replay of verify/results.txt.

The full replay (verify/verify_zero_float.py) runs the C++20 join at the
paper's cutoffs, 2^42 in the five specified fields and 2^37 at D=-35. This
script reproduces, in a short time budget:

1. every line of verify/results.txt except the three join counters
   (pairs, hits, primitive_hits): the zero-float AST audit, the reduced forms
   and ideal generators, all comparison caps, the calibration margin floors
   and the coverage lines, byte for byte;
2. the Euler columns (prime ideals, all ideals, principal ideals, norm
   digest) of every join line at the full cutoff, recomputed from the class
   characters and splitting symbols, while the saved counters must record
   zero primitive hits;
3. the real C++20 join, compiled with -Wall -Wextra -Werror -ftrapv, for all
   six fields at the intermediate cutoff 2^CI_BITS, with every generator
   validated (sign, uniqueness, Euler multiplicity by norm, coordinate
   content), every exact sum checked, and zero primitive hits required.

Run from the repository root:  python -W error checks/ci_fast_replay.py
"""
import io
import sys
from contextlib import redirect_stdout
from os import environ
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / 'verify'))

import verify_zero_float as v  # noqa: E402
from arithmetic import euler  # noqa: E402
from bounds import FIELDS, check  # noqa: E402

CI_BITS = int(environ.get('CI_BITS', '34'))
PLACEHOLDER = '<pairs> <hits> <primitive_hits>'


def euler_line(_cmd, d, b):
    """Stand-in for v.execute that emits only the Euler columns."""
    p, total, hist = euler(d, b)
    count = sum(hist.values())
    digest = sum(n * j for n, j in hist.items()) % (1 << 64)
    return f'join {d} 5 {b} {p} {total} {count} {digest} {PLACEHOLDER}', b'', []


def expected_text():
    out = io.StringIO()
    real = v.execute
    v.execute = euler_line
    try:
        with redirect_stdout(out):
            v.report(None)
    finally:
        v.execute = real
    return out.getvalue().splitlines()


def compare_results():
    saved = (ROOT / 'verify' / 'results.txt').read_text().splitlines()
    rebuilt = expected_text()
    check(len(saved) == len(rebuilt), 'results.txt line count')
    joins = 0
    for s, r in zip(saved, rebuilt):
        if r.startswith('join ') and r.endswith(PLACEHOLDER):
            sw, rw = s.split(), r.split()
            check(len(sw) == 11 and sw[:8] == rw[:8], ('join line', s, r))
            pairs, hits, prim = map(int, sw[8:11])
            check(prim == 0 and 0 <= hits <= pairs, ('join counters', s))
            joins += 1
        else:
            check(s == r, ('results.txt mismatch', s, r))
    check(joins == len(FIELDS), 'join lines')
    print(f'results.txt: {len(saved)} lines reproduced; '
          f'Euler columns of {joins} joins at the full cutoffs match')


def ci_join():
    with TemporaryDirectory() as tmp:
        binary = v.build(tmp)
        pairs = 0
        for d in FIELDS:
            b = min(CI_BITS, 37 if d == 35 else v.BITS)
            last, data, hits = v.execute(binary, d, b)
            del data
            check(not hits, ('primitive solution in CI join', d, hits))
            pairs += int(last.split()[8])
            print(last, flush=True)
    print(f'C++ join at 2^{CI_BITS}: {pairs} pairs, all generators validated, 0 primitive hits')


if __name__ == '__main__':
    compare_results()
    ci_join()
    print('CI FAST REPLAY PASSED')
