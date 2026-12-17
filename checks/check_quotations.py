"""Check Appendix A. Optionally compare to the pinned LaTeX source of [E]."""
import hashlib
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
paper = (ROOT / 'paper' / 'main.tex').read_text()
pin = (ROOT / 'verify' / 'foundations.sha256').read_text().split()[0]
if pin not in paper:
    raise ValueError('missing source fingerprint')

# Only typography and cross-references are adapted to the local numbering.
def prepare(body):
    return body.strip().replace(r'~\eqref{E1gain}', ' (2.2)').replace(
        r'~\ref{sec:E1}', ' 2.1').replace(r'\label{eq:W-capped}', r'\tag{E3.8}').replace(
        r'\label{eq:W-direct}', r'\tag{E3.9}').replace('\n\n', '}\n\n\\emph{')


def quotes(source):
    for label, kind in [('thm:E','theorem'),('lem:E1pivots','lemma'),('thm:W-stability','theorem')]:
        start = source.split('\\label{'+label+'}\n')[1]
        yield prepare(start.split('\\end{'+kind+'}')[0])


app = paper.split(r'\label{appE2}')[1].split(r'\label{appE3}')[0]
local = [block.split('\\emph{',1)[1].split('\n\\end{quote}')[0].removesuffix('}')
         for block in app.split('\\begin{quote}')[1:]]
if len(local)!=3:
    raise ValueError('missing quotation')
if len(sys.argv)>1:
    source = Path(sys.argv[1]).read_bytes()
    if hashlib.sha256(source).hexdigest()!=pin:
        raise ValueError('wrong edition of [E]')
    if list(quotes(source.decode()))!=local:
        raise ValueError('quotation differs from pinned source')
    print('All three statements match [E].')
digest = hashlib.sha256('\n'.join(local).encode()).hexdigest()
if digest!='03e352e1b51d1939f7a3771625edb52289439d7a654591fda8b468a4e78271ad':
    raise ValueError(digest)
print('Appendix A quotation digest verified.')
