"""Negative controls for check.py. Also emit kernel rejection tests."""
from copy import deepcopy
from pathlib import Path
import json
import check

data = json.loads(Path(__file__).with_name('certificates.json').read_text())
check.check(data)
examples = ['import Check', 'open Cylinder.Cert', 'set_option maxHeartbeats 4000000']


def reject(label, bad, expected):
    try:
        check.check(bad)
    except ValueError as exc:
        if expected not in str(exc):
            raise
        print(f'{label} rejected: {exc}')
    else:
        raise RuntimeError('accepted ' + label)
    b = bad['12']
    points = list(map(tuple, b['points']))
    examples.append(f"""
-- {label}
example : check 12 {b['mask']}
    {points}
    {b['paths']} = false := by decide +kernel""")


bad = deepcopy(data)
board = bad['12']
points = board['points']
points[0][1],points[4][1] = points[4][1],points[0][1]
board['mask'] = sum(1 << (12*a+c) for a,c in points)
reject('two columns exchanged across rows', bad, 'blocked')

bad = deepcopy(data)
bad['12']['paths'][0][0] ^= 2
reject('step flipped', bad, 'outside cylinder')

bad = deepcopy(data)
bad['12']['mask'] = 0
reject('missing marks in mask', bad, 'wrong mask')

Path(__file__).resolve().parents[1].joinpath('lean/Reject.lean').write_text('\n'.join(examples)+'\n')
