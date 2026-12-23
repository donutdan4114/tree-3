#!/usr/bin/env python3
"""Finite checks for AfterD.md, Python 3.10+ with assertions enabled.

A node is (colour, *sorted_children). Embeddings use a bipartite matching
at a matched root, or put the whole source in one target child.
"""
from collections import Counter
from functools import cache, lru_cache
from itertools import permutations


def green(*kids):
    return (1, *sorted(kids))


def blue(*kids):
    return (0, *sorted(kids))


O, Z = green(), blue()
V = blue(O)
W = blue(green(O))
L = blue(green(green(O)))
F = blue(green(O, O))
M = green(W)
COPIES = 22


def name(t):
    if len(t) == 1:
        return str(t[0])
    if len(t) == 2:
        return str(t[0]) + name(t[1])
    return str(t[0]) + '(' + ','.join(map(name, t[1:])) + ')'


@cache
def size(t):
    return 1 + sum(map(size, t[1:]))


@cache
def has_zero(t):
    return t[0] == 0 or any(map(has_zero, t[1:]))


@cache
def marked(t):
    """A nonterminal zero occurs."""
    return (t[0] == 0 and len(t) > 1) or any(map(marked, t[1:]))


@cache
def in_d(t):
    if t[0] == 0:
        return len(t) <= 2 and not any(map(has_zero, t[1:]))
    return has_zero(t) and all(not has_zero(u) or in_d(u) for u in t[1:])


def match(src, dst):
    adj = [[j for j, u in enumerate(dst) if enters(t, u)] for t in src]
    owner = [-1] * len(dst)

    def extend(i, seen):
        for j in adj[i]:
            if j in seen:
                continue
            seen.add(j)
            if owner[j] == -1 or extend(owner[j], seen):
                owner[j] = i
                return True
        return False

    return all(extend(i, set()) for i in range(len(src)))


@lru_cache(maxsize=300_000)
def enters(s, t):
    if size(s) >= size(t):
        return s == t
    if s[0] == t[0] and len(s) <= len(t) and match(s[1:], t[1:]):
        return True
    return any(enters(s, u) for u in t[1:])


def enumerate_trees(limit, restricted):
    """Include green-only shapes as potential arms."""
    shapes = [Z, O]

    def forests(left, start):
        if not left:
            yield ()
            return
        for i in range(start, len(shapes)):
            x = shapes[i]
            if size(x) > left:
                break
            for tail in forests(left - size(x), i):
                yield (x, *tail)

    for n in range(2, limit + 1):
        batch = []
        for forest in forests(n - 1, 0):
            batch.append(green(*forest))
            if not restricted or (len(forest) == 1 and not has_zero(forest[0])):
                batch.append(blue(*forest))
        shapes.extend(batch)
    return [t for t in shapes if has_zero(t)]


@cache
def addresses(t, root=()):
    return {root: t[0]} | {
        p: c for i, u in enumerate(t[1:]) for p, c in addresses(u, root + (i,)).items()
    }


def meet(x, y):
    i = 0
    while i < min(len(x), len(y)) and x[i] == y[i]:
        i += 1
    return x[:i]


def brute(s, t):
    """Direct injection test, independent of the recursive matching rule."""
    a, b = addresses(s), addresses(t)
    for images in permutations(b, len(a)):
        f = dict(zip(a, images))
        if all(a[x] == b[f[x]] for x in a) and all(
            f[meet(x, y)] == meet(f[x], f[y]) for x in a for y in a
        ):
            return True
    return False


def options():
    g = green
    return {
        'tails': [F, L],
        'short': [M],
        'siblings': [
            g(g(V)), g(g(g(Z))),
            g(g(Z, Z)), g(g(Z, O)),
            g(Z, V), g(Z, g(Z)), g(Z, g(O)), g(O, V), g(O, g(Z)),
        ],
        'binary': [g(Z, Z, Z), g(Z, Z, O), g(Z, O, O)],
    }


def prelude():
    moves = [
        F, blue(green(green(green(O)))), green(green(L)),
        green(L, V), green(L, green(green(O))), green(L, green(O)),
    ]
    for b in range(5, -1, -1):
        top = 4 + len(moves) - 5 - b
        for c in range(top, -1, -1):
            moves.append(green(L, *([Z] * b), *([O] * c)))
    moves.append(L)
    assert len(moves) == 127
    for i, t in enumerate(moves):
        assert in_d(t) and size(t) <= 4+i
        assert enters(F, t) or enters(L, t)
        assert all(not enters(t, u) for u in moves[i+1:])
    return moves


def short(t):
    if t[0] == 0:
        return green(W, *t[1:])
    return green(t, *([Z] * COPIES))


def grouped(t):
    """A marked green-rooted subtree with one parent for all marks."""
    direct = [u for u in t[1:] if u[0] == 0 and marked(u)]
    other = [u for u in t[1:] if u not in direct]
    if direct:
        assert not any(map(marked, other))
        hub = green(V, V, *(u[1] for u in direct))
        return green(V, hub, *other)
    assert sum(map(marked, other)) == 1
    return green(*(grouped(u) if marked(u) else u for u in other))


def siblings(t):
    if t[0] == 0:
        return green(W, W, W, W, *t[1:])
    ordinary = green(W, W, *(u for u in t[1:] if not marked(u)))
    direct = green(W, W, W, *(u[1] for u in t[1:] if marked(u) and not u[0]))
    return green(ordinary, direct, *(grouped(u) for u in t[1:] if marked(u) and u[0]))


def binary(t):
    if t[0] == 0:
        return green(V, V, V, V, *t[1:])
    live = [binary(u) for u in t[1:] if marked(u)]
    assert len(live) <= 2
    spare = [green(V, V)] * (2 - len(live))
    ordinary = green(W, *(u for u in t[1:] if not marked(u)))
    return green(*live, *spare, ordinary)


def check_codes(family, trees, patterns):
    encode = {'short': short, 'siblings': siblings, 'binary': binary}[family]
    test = [t for t in trees if any(not enters(p, t) for p in patterns)]
    codes = []
    for t in test:
        a = encode(t)
        b = green(*a[1:], *([Z] * (COPIES-1)))
        assert in_d(b) and not enters(F, b) and not enters(L, b)
        assert size(a) <= COPIES * size(t) and size(b) == size(a) + COPIES - 1
        assert enters(a, b)
        if size(t) <= 6:
            codes.append((t, a, b))
    for s, a, _ in codes:
        for t, _, b in codes:
            if not enters(s, t):
                assert not enters(a, b), (family, name(s), name(t), name(a), name(b))
    print(family, len(test), 'shapes through size 8,', len(codes)**2, 'ordered pairs through size 6')
    return len(codes)**2


def histogram(trees, x):
    a = [t for t in trees if size(t) == 5 and not enters(x, t)]
    b = [t for t in trees if size(t) == 6 and not enters(x, t)]
    return Counter(sum(enters(s, t) for t in b) for s in a)


def main():
    if not __debug__:
        raise SystemExit('Run without -O to enable the checks.')
    ds = enumerate_trees(8, True)
    assert len(ds) == len(set(ds))
    small = {t for t in ds if size(t) <= 4}
    full = enumerate_trees(4, False)
    assert small == {t for t in full if not brute(blue(Z), t) and not brute(blue(O, O), t)}
    assert all(enters(s, t) == brute(s, t) for s in small for t in small)
    groups = options()
    fourth = [x for group in groups.values() for x in group]
    assert len(fourth) == 15 and set(fourth) == {t for t in small if size(t) == 4}
    assert all(any(enters(t, x) for x in fourth) for t in small)
    print('D by size', [sum(size(t) == n for t in ds) for n in range(1, 9)])
    print('Move and excluded counts at sizes 5, 6, 7, 8')
    for x in fourth:
        print(name(x), [sum(size(t) == n and enters(x, t) for t in ds) for n in range(5, 9)])
    a, b = histogram(ds, F), histogram(ds, L)
    assert a-b == Counter([11, 14]) and b-a == Counter([12, 13])
    assert sum(k*v for k, v in a.items()) == sum(k*v for k, v in b.items())
    print('5-to-6 edges', sum(k*v for k, v in a.items()), 'histogram differences', a-b, b-a)
    initial = len(prelude())
    assert initial + 4 == COPIES * 5 + COPIES - 1
    print('Preliminary moves', initial)
    count = sum(check_codes(k, ds, p) for k, p in groups.items() if k != 'tails')
    assert count == 140_370
    print('Total ordered pairs', count)


if __name__ == '__main__':
    main()
