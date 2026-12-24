"""Identify one of 57 formal rows by individual omissions at cost t+2.

All 57 rows are possible inputs to this finite test. Whether any given row
occurs in a longest uncapped play is a separate question. See AfterStars.md.
"""
from collections import Counter
from functools import cache
from itertools import combinations

from compressed import adj, covers, records, size, star, triple


@cache
def arm_key(tree):
    """Order by vertex count, then by the multiset of child shapes."""
    return size[tree], tuple(sorted((arm_key(c), n) for c, n in records[tree]))


def row_key(y):
    return tuple(sorted(arm_key(c) for c in y))


def query_pools():
    """Each pool contains the row numbers answering yes to one omission."""
    m = 2**48 - 1
    a, e = star(m), star(m + 1)
    first = triple(a, e, e)
    layer = {triple(a, a, a)}
    for _ in range(3):
        layer = adj(layer)
    excluded = covers(first)
    rows = sorted(layer - excluded, key=row_key)
    assert len(rows) == len(set(map(row_key, rows))) == 57
    index = {y: i for i, y in enumerate(rows)}
    pools = []
    for z in adj(layer) - adj(excluded):
        pool = frozenset(index[y] for y in covers(z, False) if y in index)
        assert pool == {i for i, y in enumerate(rows) if z in covers(y)}
        pools.append(pool)
    assert Counter(map(len, pools)) == {1: 16, 2: 91, 3: 107, 4: 9}
    assert len(pools) == 223 and len(set(pools)) == 222
    return pools


def recognition(pools):
    singles = set().union(*(p for p in pools if len(p) == 1))
    assert len(singles) == 15
    for i in range(57):
        through = {p for p in pools if i in p}
        assert any(p & q == {i} for p, q in combinations(through, 2))
    print("Rows recognized by one omission: 15. By at most two: 57.")


# Zero-based lexicographic order of row_key, independent of interned IDs.
GROUPS = (
    (21, 45, 47, 48), (32, 39, 51, 53), (22, 31, 33), (6, 18, 20),
    (5, 7, 12), (13, 29, 30), (27, 42, 52), (1, 2, 24),
    (0, 17, 23), (40, 49, 55), (26, 41, 54), (8, 37, 38),
    (10, 43, 44), (4, 36), (25, 34), (28, 50),
    (9, 19), (14, 15), (35, 46), (3, 16),
)


def adaptive_upper(pools):
    # Distinct signatures let us split any k rows in at most k-1 more tests.
    assert len({tuple(i in p for p in pools) for i in range(57)}) == 57
    used = set()
    for step, group in enumerate(GROUPS, 1):
        pool = frozenset(group)
        assert pool in pools and used.isdisjoint(pool)
        assert step + len(pool) - 1 <= 21
        used.update(pool)
    assert len(GROUPS) == 20 and set(range(57)) - used == {11, 56}


def packings(pools, fours):
    """Maximize disjoint three-subsets after reserving j disjoint four-pools."""
    triples = sorted({t for p in pools for t in combinations(sorted(p), 3)})
    # A packing is a clique in the disjointness graph. Bit i denotes vertex i.
    masks = [sum(1 << i for i in t) for t in triples]
    neighbors = [sum(1 << i for i, b in enumerate(masks) if not a & b)
                 for a in masks]

    def search(count, candidates):
        nonlocal best
        best = max(best, count)
        # Greedy independent color classes. Each prefix admits at most
        # one clique vertex per color, so we can prune in reverse order.
        order = []
        uncolored = candidates
        color = 0
        while uncolored:
            color += 1
            available = uncolored
            while available:
                bit = available & -available
                i = bit.bit_length() - 1
                order.append((i, color))
                uncolored ^= bit
                available &= ~(bit | neighbors[i])
        for i, bound in reversed(order):
            if count + bound <= best:
                return
            search(count + 1, candidates & neighbors[i])
            candidates ^= 1 << i

    for j in range(4):
        best = -1  # No admissible choice of j four-pools.
        for choice in combinations(fours, j):
            used = set().union(*choice)
            if len(used) == 4 * j:
                search(0, sum(1 << i for i, t in enumerate(triples)
                              if used.isdisjoint(t)))
        yield best


def adaptive_lower(pools, fours):
    maxima = list(packings(pools, fours))
    assert maxima == [16, 14, 11, -1]
    # On the all-negative path count only newly covered rows. Each query
    # contributes at most two plus two for a full four or one for a triple.
    covered = max(2 * 19 + 2 * j + maxima[j] for j in range(3))
    assert covered == 54 and 57 - covered > 2  # One more test cannot finish.
    print("Triple packing maxima:", maxima[:3], "Adaptive depth: 21.")


def nonadaptive_lower(fours):
    def weight(choice):
        degrees = Counter(i for p in choice for i in p)
        return sum(min(2, d) for d in degrees.values())

    maxima = [max(map(weight, combinations(fours, j)))
              for j in range(len(fours) + 1)]
    assert maxima == [0, 4, 8, 12, 16, 20, 22, 24, 24, 24]
    assert all(w <= 3 * j + 5 for j, w in enumerate(maxima))
    # With q tests, at most one all-zero row and q singleton signatures.
    # Each remaining test outside the fours adds at most three to the weight.
    assert 2 * (57 - 1) - 26 > 3 * 26 + 5
    print("Truncated weights:", maxima, "Nonadaptive depth: at least 27.")


def check():
    pools = query_pools()
    fours = [p for p in pools if len(p) == 4]
    recognition(pools)
    adaptive_upper(pools)
    adaptive_lower(pools, fours)
    nonadaptive_lower(fours)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check()
