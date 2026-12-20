"""Emit one optimal board as a JSON list of rows, given s and t."""
import json
from pathlib import Path
import sys


def construct(s, t):
    if s < 1 or t < 12:
        raise ValueError('expected s >= 1, t >= 12')
    b, h = divmod(t, 3)
    if b < 6:
        board = json.loads(Path(__file__).with_name('certificates.json').read_text())[str(t)]
        rows = [[] for _ in range(s)]
        for x, y in board['points']:
            if x < s:
                rows[x].append(y)
        return rows

    e, f = int(h > 0), int(h == 2)
    perm = list(range(1, b, 2)) + ([0, 2] if b % 2 else [2, 0]) + list(range(4, b, 2))[::-1]
    rows = [[i+e, i+b+h, i+2*b+h] for i in reversed(perm)]
    if f:
        rows.append([0, b+1, 2*b+1])
    elif e and s > 2*b:
        rows.append([0, b])
    for u in perm:
        i = b-1-u
        rows.append([i, i+b+e, i+2*b+h])
    if f:
        rows.append([b])
    return rows[:s] + [[] for _ in range(s-len(rows))]


if __name__ == '__main__':
    print(json.dumps(construct(int(sys.argv[1]), int(sys.argv[2]))))
