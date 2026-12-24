"""Finite checks for WeakOpening.md. Run Python 3.9+ with assertions on.

These check opening coverage, finite arithmetic and the examples only.
The general upper bound is verified separately in TreeThree/WeakExact.lean.
"""

from functools import cache
from itertools import permutations

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

leaf = ()


def node(*kids):
    return tuple(sorted(kids))


def stem(n, tree):
    for _ in range(n):
        tree = (tree,)
    return tree


def path(n):
    assert n >= 1
    return stem(n - 1, leaf)


def fork(i, j):
    return node(path(i), path(j))


cherry = fork(1, 1)
star = node(leaf, leaf, leaf)
comb = node(leaf, cherry)
deep = stem(2, cherry)
one = stem(1, fork(1, 2))


@cache
def size(t):
    return 1 + sum(map(size, t))


@cache
def binary(n):
    """All unordered, unlabelled binary shapes of size n."""
    if n == 1:
        return {leaf}
    trees = {(u,) for u in binary(n - 1)}
    for i in range(1, (n - 1) // 2 + 1):
        for u in binary(i):
            for v in binary(n - 1 - i):
                trees.add(node(u, v))
    return trees


@cache
def fits(u, v):
    """Infimum embedding, allowing the root image to descend."""
    if size(u) > size(v):
        return False
    if any(fits(u, y) for y in v):
        return True
    return any(all(fits(x, y) for x, y in zip(u, kids))
               for kids in permutations(v, len(u)))


def check_openings():
    """Verify the opening lists and the residual through size 15."""
    names = {path(5), fork(1, 3), fork(2, 2), one, deep, comb}
    assert names == binary(5)
    allowed = {path(6), fork(1, 4), fork(2, 3), stem(1, fork(1, 3)),
               stem(1, fork(2, 2)), node(path(2), cherry), node(leaf, fork(1, 2))}
    assert allowed == {x for x in binary(6) if not fits(deep, x)}
    assert all(not fits(star, tree) for tree in names | allowed)
    a = [star, comb, stem(3, cherry), stem(2, fork(2, 2))]
    a += [stem(2, fork(1, j)) for j in range(4, 0, -1)]
    b = [star, deep, node(path(2), cherry), node(leaf, fork(2, 2))]
    b += [node(leaf, fork(1, j)) for j in range(4, 0, -1)]
    c = [star, deep, node(leaf, fork(1, 2)), node(cherry, cherry)]
    c += [node(path(j), cherry) for j in range(4, 0, -1)]
    for seq in [a, b, c]:
        assert len(seq) == 8
        assert all(size(t) <= i + 4 for i, t in enumerate(seq))
        assert all(not fits(u, v) for i, u in enumerate(seq) for v in seq[i + 1:])
        for n in range(1, 16):
            for t in binary(n):
                stems = 0
                subtree = t
                while len(subtree) == 1:
                    stems += 1
                    subtree = subtree[0]
                simple = not subtree or (stems <= 1 and all(x == path(size(x)) for x in subtree))
                assert simple == all(not fits(u, t) for u in seq)


@cache
def path_only(t):
    return not t or (len(t) == 1 and path_only(t[0]))


@cache
def forks(t):
    return int(len(t) == 2) + sum(map(forks, t))


@cache
def chain_cherry(t):
    return t == cherry or (len(t) == 1 and chain_cherry(t[0]))


@cache
def comb_only(t):
    return (len(t) < 2 or leaf in t) and all(map(comb_only, t))


def check_classes(limit=17):
    """Compare residual descriptions with the embedding test on small trees."""
    d = {cherry, fork(1, 2), fork(2, 2)}
    count = 0
    for n in range(1, limit + 1):
        for t in binary(n):
            count += 1
            assert (forks(t) <= 1) == (not fits(comb, t))
            assert comb_only(t) == (not fits(fork(2, 2), t))
            assert all(path_only(x) or chain_cherry(x) for x in t) == (not fits(one, t))
            shallow = all(path_only(y) for x in t for y in x)
            assert shallow == (not fits(deep, t))
            if not shallow:
                continue
            children = [x for x in t if len(x) == 2]
            assert (forks(t) <= 1 or leaf in t) == (not fits(node(path(2), cherry), t))
            assert (len(t) < 2 or all(x == cherry for x in children)) == (
                not fits(node(leaf, fork(1, 2)), t))
            assert all(x in d for x in children) == (not fits(stem(1, fork(1, 3)), t))
            assert all(leaf in x for x in children) == (not fits(stem(1, fork(2, 2)), t))
    print("Eight residual descriptions tested on", count, "binary trees through size", limit)


def F(t):
    """Shifted endpoint for the elementary sorted-pair game."""
    return (6 + 2 * (t % 2)) * 2**(t // 2) - 4


def triangle(d):
    return d * (d + 1) // 2


@cache
def bound(s, costs):
    """B(s,L). Ordinary endpoint bound for root pairs plus independent lines."""
    if not costs:
        return F(s - 1)
    terms = []
    for i, c in enumerate(costs):
        if c <= s:
            terms.append(bound(2 * s - c + 1, costs[:i] + costs[i + 1:]))
    for x in range((s - 1) // 2 + 1):
        d = s - 1 - 2 * x
        terms.append((s + 1 + triangle(d)) * 2**(x + len(costs)))
    return max(terms)


def strip(b, slack, k):
    """Number of sorted pairs (i,j) with b <= i < k and i <= j < b+slack."""
    rows = slack if k is None else max(0, min(slack, k - b))
    return rows * slack - rows * (rows - 1) // 2


@cache
def layers(d, k=None, lines=0):
    """H(d,k,l). Shifted endpoint bound for stems 0 and 1 plus extra lines."""
    if k == 0 and lines == 0:
        return F(d)
    terms = []
    if lines and d >= 2:
        terms.append(layers(2 * d - 1, k, lines - 1))
    for b in range(d // 2 + 1):
        slack = d - 2 * b
        points = triangle(slack) + strip(b, slack, k)
        active = b if k is None else min(b, k)
        terms.append((d + 2 + points) * 2**(b + active + lines))
    for b in range((d - 1) // 2 + 1):
        if k is None or b < k:
            points = strip(b, d - 1 - 2 * b, k)
            terms.append(layers(d + 1 + points, b, lines))
    return max(terms)


def plane(d, lines):
    """G(d,l). One unsorted plane and lines, all with offset zero."""
    first_plane = (d + 2) * 2**(d + lines)
    if lines == 0:
        return first_plane
    return max(first_plane, plane(2 * d + 1, lines - 1))


def short_cases():
    """Bounds with the shifted endpoint d + 1 + length, before appending paths."""
    # Three layers at d=4. Keys are (first stem, first short excess).
    capped = {}
    for b in range(3):
        capped[0, b] = (6 + 3 * triangle(4 - 2 * b)) * 2**(3 * b)
    for b in range(2):
        capped[1, b] = bound(8 + 2 * triangle(3 - 2 * b), (4,) * (2 * b)) - 2
    capped[2, 0] = layers(8)
    capped[2, 1] = layers(5, None, 1)

    # Unbounded stems at d=3.
    ordinary_first = bound(8, (4,) * 3) - 2
    sorted_first = max(plane(5 + triangle(4 - 2 * b), b) for b in range(3))
    free = {
        (0, 0): 5 * 2**6,
        (0, 1): plane(4, 1),
        (1, 0): bound(7, (4,) * 3) - 2,
        (1, 1): max(ordinary_first, sorted_first),
        (2, 0): layers(4, None, 1),
        (3, 0): max(capped.values()),
    }
    return capped, free


def check_arithmetic():
    N = F(F(F(2))) + 2
    assert 2 * N == F(94) == 844_424_930_131_964
    capped, free = short_cases()
    assert capped == {
        (0, 0): 36,
        (0, 1): 120,
        (0, 2): 384,
        (1, 0): 4090,
        (1, 1): 196_602,
        (2, 0): 6_442_450_940,
        (2, 1): N - 2,
    }
    assert free == {
        (0, 0): 320,
        (0, 1): 5632,
        (1, 0): 786_426,
        (1, 1): 209_715_200,
        (2, 0): 25_165_820,
        (3, 0): N - 2,
    }
    assert max(capped.values()) == max(free.values()) == N - 2
    assert layers(9) == layers(5, None, 1) == N - 2
    print("Capped stem cases", capped)
    print("Unbounded stem cases", free)
    table = {
        (12, (5, 5)): 1_048_572,
        (8, (4, 4)): 12_284,
        (14, (4, 4, 4)): 211_106_232_532_988,
        (9, (4, 5, 6, 7)): 70_368_744_177_660,
        (13, (5, 5)): 4_194_300,
        (11, (5, 5, 5)): 4_294_967_292,
        (23, (5, 5)): 4_398_046_511_100,
    }
    for case, expected in table.items():
        value = bound(*case)
        assert value == expected < 2 * N
        print("B", case, value)
    assert 21 * 2**35 < 2 * N
    print("First-star length implied by the paper reductions", 2 * N - 4)


if __name__ == "__main__":
    check_openings()
    check_classes()
    check_arithmetic()
