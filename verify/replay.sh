#!/usr/bin/env bash
# Run only in a clean temporary copy. No external sources are read.
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
sha256sum --strict --check SHA256SUMS
python - <<'PYTHON'
from pathlib import Path
files = {p.as_posix() for p in Path('.').rglob('*') if p.is_file() and
         not {'.git','.lake','__pycache__','.pytest_cache'}.intersection(p.parts)
         and p.as_posix()!='SHA256SUMS'}
listed = [r.split('  ',1)[1] for r in Path('SHA256SUMS').read_text().splitlines()]
if sorted(files)!=sorted(listed):
    raise ValueError(('manifest coverage',files.symmetric_difference(listed)))
PYTHON
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
mkdir "$work/verify" "$work/paper" "$work/H2"
cp lean-toolchain lakefile.toml lake-manifest.json Audit.lean Report.lean H2.lean "$work/"
cp H2/*.lean "$work/H2/"
cp verify/*.py verify/join.cpp verify/join.hpp verify/foundations.sha256 "$work/verify/"
cp paper/main.tex "$work/paper/"
cd "$work"
lean --version | grep -F 'version 4.36.0,'
if grep -rnwE 'sorry|admit|axiom|native_decide|unsafe|extern|implemented_by|partial|csimp|grind' *.lean */*.lean; then
    echo "Forbidden Lean token" >&2
    exit 1
else
    test "$?" -eq 1
fi
if grep -h '^import ' *.lean H2/*.lean | grep -Ev '^import (Init|H2(\.[A-Za-z]+)?)$'; then exit 1; fi
# Join output is deterministic. Overlap the six searches with the Lean build.
python -W error -u verify/verify_zero_float.py > results.txt &
verification=$!
trap 'wait "$verification" 2>/dev/null || true; rm -rf -- "$work"' EXIT
SECONDS=0
lake build --wfail
duration=$SECONDS
echo "Clean Lean build took $duration seconds"
lake env lean Audit.lean > audit.txt
cmp "$root/verify/axioms.txt" audit.txt
python - <<'PY'
from pathlib import Path
import re
sources = list(Path('H2').glob('*.lean'))+[Path('H2.lean')]
names = sorted('H2.'+n for p in sources for n in
               re.findall(r'^theorem (\w+)',p.read_text(),re.M))
reports = []
for line in Path('audit.txt').read_text().splitlines():
    match = re.fullmatch(r"'([.\w]+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])",line)
    if not match:
        raise ValueError(line)
    reports.append(match[1])
    if match[2] and set(match[2].split(', '))-{'propext','Quot.sound','Classical.choice'}:
        raise ValueError(line)
if sorted(reports)!=names or len(set(names))!=82:
    raise ValueError('incomplete theorem audit')
print(len(reports),'theorems audited')
PY
lake env lean Report.lean > verify/endpoints.txt
cmp "$root/verify/endpoints.txt" verify/endpoints.txt
mkdir checks
cp "$root"/checks/*.py checks/
python -W error checks/check_quotations.py
pytest -W error -p no:cacheprovider -q verify
wait "$verification"
trap 'rm -rf -- "$work"' EXIT
diff -u "$root/verify/results.txt" results.txt
cat results.txt
cp results.txt verify/results.txt
python -W error checks/check_independent_sympy.py | tee independent.txt
tail -1 independent.txt | grep -Fx 'ALL INDEPENDENT CHECKS PASSED'
cd paper
for pass in 1 2 3; do
    pdflatex -halt-on-error -interaction=nonstopmode main.tex >"pass$pass.txt" || {
        tail -40 "pass$pass.txt"
        exit 1
    }
done
if grep -iE 'warning|overfull|underfull' main.log; then exit 1; fi
pdftotext -layout main.pdf main.txt
if grep -nE '[~—–]|--' main.tex main.txt; then exit 1; fi
grep -Fx '\author{Lluis Eriksson}' main.tex
pdfinfo main.pdf | grep -E '^Author: +Lluis Eriksson$'
pdfinfo main.pdf | grep -E '^Pages: +[1-9][0-9]+$'
python - <<'PY'
from pathlib import Path
from subprocess import check_output
info = check_output(['pdfinfo','main.pdf'],text=True)
title, = (r[6:].strip() for r in info.splitlines() if r.startswith('Title:'))
typeset = ' '.join(Path('main.txt').read_text().split('Lluis Eriksson')[0].split())
if title!=typeset:
    raise ValueError((title,typeset))
print('Title matches the typeset heading.')
PY
cmp main.pdf "$root/paper/main.pdf"
cd "$root"
sha256sum --strict --check --quiet SHA256SUMS
echo "Replay complete"
