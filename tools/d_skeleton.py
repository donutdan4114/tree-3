#!/usr/bin/env python3
"""Finite checks for DSkeleton.md. Use Python 3.10+ without -O.

A rooted tree is a pair of the root colour and the sorted tuple of children.
A skeleton record stores the word above a core and the core itself.
"""
from collections import Counter, defaultdict
from functools import cache, lru_cache
from itertools import combinations, permutations


def node(colour, *children):
    return colour, tuple(sorted(children))


@cache
def size(t):
    return 1 + sum(map(size, t[1]))


@cache
def zeros(t):
    return int(t[0] == 0) + sum(map(zeros, t[1]))


@cache
def forests(n):
    if n == 0:
        return ((),)
    return tuple((x, *xs) for k in range(1, n+1) for x in trees(k)
                 for xs in forests(n-k) if not xs or x <= xs[0])


@cache
def trees(n):
    # Include pure-green subtrees so all legal children can be generated.
    return tuple((c, xs) for xs in forests(n-1) for c in (0, 1)
                 if c or (len(xs) <= 1 and not any(map(zeros, xs))))


@lru_cache(maxsize=65536)
def direct(s, t):
    """Direct root match or dive. All ordered child assignments are tried."""
    c, xs = s
    d, ys = t
    if c == d and len(xs) <= len(ys):
        for choices in permutations(ys, len(xs)):
            if all(direct(x, y) for x, y in zip(xs, choices)):
                return True
    return any(direct(s, y) for y in ys)


@cache
def project(t, k):
    """All distinct trees obtained by keeping k of the original zeros."""
    def prune(u, keep):
        c, xs = u
        if c == 0:
            if next(keep):
                return u
            return xs[0] if xs else None
        return node(1, *(v for x in xs if (v := prune(x, keep)) is not None))

    masks = (frozenset(z) for z in combinations(range(zeros(t)), k))
    return frozenset(prune(t, iter(i in z for i in range(zeros(t)))) for z in masks)


@cache
def record(t):
    """Compress only vertices with exactly one zero-bearing branch."""
    colour, children = t
    if colour == 0:
        return (), (0, children, ())
    marked = tuple(x for x in children if zeros(x))
    bag = tuple(x for x in children if not zeros(x))
    if len(marked) == 1:
        word, core = record(marked[0])
        return (bag, *word), core
    assert len(marked) >= 2
    return (), (1, bag, tuple(map(record, marked)))


def weight(rec):
    word, (_, bag, branches) = rec
    return (1 + sum(map(size, bag)) + sum(map(weight, branches))
            + sum(1 + sum(map(size, letters)) for letters in word))


@cache
def skeleton(t):
    def bare(rec):
        return tuple(sorted(map(bare, rec[1][2])))
    return bare(record(t))


def matching(xs, ys, fits):
    """Independent subset DP for a bipartite matching covering the left."""
    if len(xs) > len(ys):
        return False
    masks = {0}
    for x in xs:
        bits = [1 << i for i, y in enumerate(ys) if fits(x, y)]
        masks = {m | b for m in masks for b in bits if not (m & b)}
        if not masks:
            return False
    return True


@cache
def forest_fits(xs, ys):
    # Every argument here has no zero. These are ordinary green embeddings.
    return matching(xs, ys, direct)


@lru_cache(maxsize=65536)
def fits(a, b):
    wa, (ca, bag_a, children_a) = a
    wb, (cb, bag_b, children_b) = b
    if ca != cb or len(children_a) != len(children_b):
        return False
    if not forest_fits(bag_a, bag_b):
        return False
    target = iter(wb)
    if not all(any(forest_fits(x, y) for y in target) for x in wa):
        return False
    return matching(children_a, children_b, fits)


def via_records(s, t):
    return any(fits(record(s), record(u)) for u in project(t, zeros(s)))


def examples():
    leaf, green = node(0), node(1)
    marker = node(0, green)
    s = node(1, leaf, green)
    t = node(1, leaf, marker)
    # The spare zero is spliced away to supply a green branch.
    assert direct(s, t) and via_records(s, t)
    assert project(t, 1) == {s, node(1, marker)}
    assert not direct(s, node(1, marker))
    # For another source the other projection is necessary.
    assert direct(marker, t) and via_records(marker, t)
    assert not direct(marker, s)
    # Equal zero count forces isomorphic bare skeletons.
    a = node(1, leaf, leaf, leaf)
    b = node(1, leaf, node(1, leaf, leaf))
    assert not direct(a, b) and not via_records(a, b)
    assert not direct(b, a) and not via_records(b, a)


def check_pairs(universe):
    cases = Counter()
    successes = Counter()
    groups = defaultdict(list)
    for t in universe:
        assert weight(record(t)) == size(t)
        groups[skeleton(t)].append(t)
        for k in range(1, zeros(t)+1):
            for p in project(t, k):
                assert zeros(p) == k and size(p) + zeros(t) == size(t) + k
        for s in universe:
            kind = ('equal' if zeros(s) == zeros(t) else
                    'fewer' if zeros(s) < zeros(t) else 'more')
            expected = direct(s, t)
            assert expected == via_records(s, t), (s, t)
            if expected and kind == 'equal':
                assert skeleton(s) == skeleton(t)
            cases[kind] += 1
            successes[kind] += int(expected)
    print(len(universe), 'trees in', len(groups), 'skeletons')
    for k in ('equal', 'fewer', 'more'):
        print(k, 'source zeros', cases[k], 'pairs', successes[k], 'embeddings exist')
    print(sum(cases.values()), 'ordered pairs checked')


def propagate(maxima):
    """Compress the weighted projections one zero deletion at a time."""
    labels = {x: size(x) for x in maxima}
    best = defaultdict(list)
    for k in range(max(map(zeros, maxima), default=0), 0, -1):
        layer = [x for x in labels if zeros(x) == k]
        for x in layer:
            value = labels[x]
            if any(x != y and labels[y] >= value and fits(record(x), record(y))
                   for y in layer):
                continue
            best[skeleton(x)].append((record(x), value))
            if k > 1:
                for u in project(x, k-1):
                    labels[u] = max(labels.get(u, 0), value)
    return best


def check_ideals(universe):
    """Compare fibre-maxima tests with direct closure and full profiles."""
    cells = defaultdict(list)
    for t in universe:
        cells[skeleton(t)].append(t)
    # Test a family of down-sets per skeleton with both outcomes for closure.
    choices = {frozenset(universe)}
    for y in universe:
        choices.add(frozenset(x for x in universe if direct(x, y)))
        choices.add(frozenset(x for x in universe if not direct(y, x)))
        choices.add(frozenset(x for x in cells[skeleton(y)] if direct(x, y)))
    passed = 0
    for chosen in choices:
        maxima = [x for x in chosen if not any(
            y != x and y in chosen and fits(record(x), record(y))
            for y in cells[skeleton(x)])]
        closed = all(project(x, zeros(x)-1) <= chosen for x in maxima if zeros(x) > 1)
        expected = all(y in chosen for x in chosen for y in universe if direct(y, x))
        assert expected == closed
        if not closed:
            continue
        passed += 1
        seeds = defaultdict(list)
        for y in maxima:
            for k in range(1, zeros(y)+1):
                for p in project(y, k):
                    seeds[skeleton(p)].append((record(p), size(y)))
        pruned = propagate(maxima)
        for x in chosen:
            exact = max(size(y) for y in chosen if direct(x, y))
            for table in (seeds, pruned):
                compressed = max(n for rec, n in table[skeleton(x)] if fits(record(x), rec))
                assert compressed == exact
    print(len(choices), 'candidate unions checked,', passed, 'ideals with profiles checked')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to enable assertions.')
    examples()
    families = [[t for t in trees(n) if zeros(t)] for n in range(1, 8)]
    print('D rank counts', list(map(len, families)))
    check_pairs(sum(families, []))
    check_ideals(sum(families[:5], []))
