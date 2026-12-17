"""Small independent checks for Opening.md. No inference to arbitrary sizes."""
from functools import cache
from itertools import permutations


@cache
def trees(n):
    if n == 1:
        return ((0, ()), (1, ()))
    return tuple((c, xs) for xs in forests(n-1) for c in (0, 1))


@cache
def forests(n):
    if n == 0:
        return ((),)
    return tuple((x, *xs) for k in range(1, n+1) for x in trees(k)
                 for xs in forests(n-k) if not xs or x <= xs[0])


@cache
def embeds(s, t):
    a, ss = s
    b, ts = t
    if a == b and any(all(embeds(x, y) for x, y in zip(ss, assign))
                      for assign in permutations(ts, len(ss))):
        return True
    return any(embeds(s, y) for y in ts)


def name(t):
    c, xs = t
    if len(xs) == 1:
        return str(c) + name(xs[0])
    return str(c) + ('(' + ','.join(map(name, xs)) + ')' if xs else '')


def examples(n, *forbid):
    return [t for t in trees(n) if embeds((0, ()), t)
            and all(not embeds(p, t) for p in forbid)]


def check():
    expected = {
        '00': {'1(0,0)': 5, '1(0,1)': 8, '0(1,1)': 3, '110': 6, '101': 5, '011': 4},
        '01': {'0(0,0)': 4, '1(0,0)': 5, '1(0,1)': 7, '000': 4, '100': 5, '110': 6},
        '10': {'0(0,0)': 5, '0(0,1)': 7, '0(1,1)': 5, '000': 6, '001': 6, '011': 5}
    }
    for p in examples(2):
        counts = {name(q): sum(embeds(q, x) for x in examples(4, p))
                  for q in examples(3, p)}
        assert counts == expected[name(p)], (name(p), counts)
        print(name(p), counts, sum(counts.values()))
    for n in range(1, 8):
        sizes = {len(examples(n, p)) for p in examples(2)}
        assert len(sizes) == 1
    print('Opening counts match through size 7.')


if __name__ == '__main__':
    check()
