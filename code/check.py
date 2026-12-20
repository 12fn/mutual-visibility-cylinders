"""Standalone certificate verifier. Python 3.8+, standard library, no search imports."""
from pathlib import Path
from collections import deque
import json
import sys


def require(condition, message):
    if not condition:
        raise ValueError(message)


def nat(x):
    return type(x) is int and x >= 0


def verify_points(t, points):
    require(isinstance(points, list) and len(points) == 2*t, 'wrong size')
    for i, p in enumerate(points):
        require(type(p) is list and len(p) == 2 and all(map(nat, p)), 'bad point')
        require(p[0] == i//3 and p[1] < t, 'bad coordinate or row size')
    vertices = [tuple(p) for p in points]
    graph_check(t, (2*t+2)//3, vertices)
    return vertices


def graph_check(t, height, vertices):
    marked = set(vertices)
    require(len(marked) == len(vertices), 'duplicate point')
    require(len(marked) == min(3*height, 2*t), 'nonoptimal size')
    require(all(0 <= a < height and 0 <= c < t for a,c in vertices), 'out of bounds')

    # Independent graph calculation. Stop at every mark other than the source.
    for start in vertices:
        queue = deque([start])
        dist = {start: 0}
        while queue:
            a, c = queue.popleft()
            for q in ((a+1, c), (a-1, c), (a, (c+1) % t), (a, (c-1) % t)):
                if q in dist or not 0 <= q[0] < height:
                    continue
                dist[q] = dist[a, c] + 1
                if q not in marked:
                    queue.append(q)
        for a, c in vertices:
            delta = abs(start[1] - c)
            expected = abs(start[0]-a) + min(delta, t-delta)
            require(dist.get((a, c)) == expected, f'blocked {start} to {(a, c)}')


def verify(t, cert):
    require(type(cert) is dict and set(cert) == {'points', 'mask', 'paths'}, 'bad fields')
    vertices = verify_points(t, cert['points'])
    marked = set(vertices)
    mask = cert['mask']
    require(nat(mask) and mask == sum(1 << (r*t+c) for r,c in vertices), 'wrong mask')
    paths = cert['paths']
    require(type(paths) is list and len(paths) == 2*t, 'missing paths')
    count = 0
    for i, start in enumerate(vertices):
        require(type(paths[i]) is list and len(paths[i]) == 2*t-i-1, 'wrong path count')
        for end, code in zip(vertices[i+1:], paths[i]):
            require(nat(code), 'bad code')
            p, q = (end, start) if code & 1 else (start, end)
            code >>= 1
            # Decode directly in the cylinder, tracing from q towards p.
            a, c = q
            dc = abs(p[1]-c)
            length = abs(p[0]-a) + min(dc, t-dc)
            for step in range(length):
                if code & 1:
                    c = (c-1) % t
                else:
                    a += 1 if p[0] > q[0] else -1
                code >>= 1
                require(0 <= a < (2*t+2)//3, 'outside cylinder')
                if step+1 < length:
                    require((a,c) not in marked, 'path hits mark')
            require((a,c) == p and code == 0, 'wrong path endpoint or trailing bits')
            count += 1
    return count


def check(data):
    require(type(data) is dict and set(data) == set(map(str, range(12,18))), 'bad range')
    return sum(verify(t, data[str(t)]) for t in range(12,18))


if __name__ == '__main__':
    with open(sys.argv[1] if len(sys.argv) > 1 else Path(__file__).with_name('certificates.json')) as stream:
        total = check(json.load(stream))
    print(f'PASS t=12..17, all six boards and {total} paths')
