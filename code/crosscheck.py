"""Compare the printed boards, generated Lean inputs and Python construction."""
from pathlib import Path
import json
from check import graph_check, require
from construct import construct
from generate import lean

data = json.loads(Path(__file__).with_name('certificates.json').read_text())
paper = Path(__file__).resolve().parents[1] / "paper" / "paper.tex"
table = paper.read_text().split(r"\begin{Verbatim}")[1].split(r"\end{Verbatim}")[0].strip()
shown = {}
for line in table.splitlines():
    t, *rows = line.split()
    shown[t] = [[a, int(c)] for a,row in enumerate(rows) for c in row.split('/')]
require(shown == {t: b['points'] for t,b in data.items()}, 'printed table mismatch')
require(lean(data) == Path(__file__).resolve().parents[1].joinpath('lean/Small.lean').read_text(), 'Lean data mismatch')
print('PASS paper and Lean input match certificates')
for t in range(12,76):
    for s in (2*t//3, (2*t+2)//3):
        rows = construct(s,t)
        require(len(rows) == s, 'height mismatch')
        graph_check(t,s,[(a,c) for a,row in enumerate(rows) for c in row])
print('PASS both critical heights for t=12..75')
