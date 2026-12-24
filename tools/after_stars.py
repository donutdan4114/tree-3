"""Uncapped Three. Enumerate a superset of optimal starts after the stars.

Use the necessary conditions of StarOpening.actual, StarHigh.high and
Second.threeCosts. The smaller table also uses StarDelay.two and
MiddleDelay.early. Neither the cap optimum nor the m=45 reduction is used.
"""
from collections import Counter
from functools import cache
from compressed import adj, covers, layer, records, size, star, triple, up


@cache
def max_degree(c):
    """Moving roots require checking all vertices of the arm."""
    children = records[c]
    return max([sum(n for _, n in children)] + [max_degree(u) for u, _ in children])


def survives(row, m):
    """Necessary delay tests on all-high rows outside the first cone."""
    assert all(max_degree(c) >= m-1 for c in row)
    upper = [c for c in row if max_degree(c) >= m]
    assert len(upper) <= 1
    if all(size[c] > m for c in row):
        return True
    return (sum(size[c] > m for c in row) == 2 and
            len(upper) == 1 and size[upper[0]] > m+1)


def check():
    m = 2**48 - 1
    t = 3*m + 2
    a, e, d = star(m), star(m+1), up(star(m))
    first = triple(a, e, e)
    assert layer(first) == t == 844424930131967
    base = {triple(a, a, a)}
    for _ in range(3):
        base = adj(base)
    later = adj(base)
    x1 = covers(first)
    x2 = adj(x1)
    x3 = adj(x2)
    assert (len(base), len(later), len(x1), len(x2), len(x3)) == (63, 253, 6, 30, 133)
    assert x1 <= base and x2 <= later
    second = base - x1
    third = later - x2
    by_size = Counter(tuple(sorted(size[c]-m for c in y)) for y in second)
    assert by_size == {(0, 0, 3): 26, (0, 1, 2): 24, (1, 1, 1): 7}
    print("Second candidates grouped by spare vertices:", sorted(by_size.items()))

    rows = {y: covers(y) - x2 for y in second}
    assert len(set(map(frozenset, rows.values()))) == len(second) == 57
    counts = Counter(z for zs in rows.values() for z in zs)
    assert set(counts) == third and len(third) == 223 and max(counts.values()) == 4
    widths = [len(row) for row in rows.values()]
    assert min(widths) == 4 and max(widths) == 14
    print("Possible additional omission sets at t+2, by size:", sorted(Counter(widths).items()))

    y_pool = {y for y in second if survives(y, m)}
    z_pool = {z for z in third if survives(z, m)}
    assert (len(y_pool), len(z_pool)) == (13, 75)
    assert Counter(tuple(sorted(size[c]-m for c in z)) for z in z_pool) == {
        (0, 1, 3): 18, (0, 2, 2): 18, (1, 1, 2): 39}
    reduced = Counter()
    losses = Counter()
    best = set()
    for y, y1 in rows.items():
        assert layer(y) == t+1 and y1 <= third
        y2 = adj(covers(y))
        for z in third - y1:
            assert layer(z) == t+2
            lost = (len(x1), len(x2 | covers(y)), len(x3 | y2 | covers(z)))
            losses[sum(lost)] += 1
            if y in y_pool and z in z_pool:
                reduced[sum(lost)] += 1
            if sum(lost) == 201:
                assert lost == (6, 34, 161)
                best.add((y, z))
    assert sum(losses.values()) == 12156 and (min(losses), max(losses)) == (201, 305)
    diag = triple(d, d, d)
    assert best == {(diag, triple(a, a, star(m+4))), (diag, triple(d, d, star(m+2)))}
    print("Candidate pairs:", sum(losses.values()), "loss range:", min(losses), max(losses))
    print("Minimizers in this finite superset:", len(best), "with losses 6, 34, 161.")
    assert (sum(reduced.values()), min(reduced), max(reduced)) == (868, 201, 264)
    assert {(y, z) for y, z in best if y in y_pool and z in z_pool} == {
        (diag, triple(d, d, star(m+2)))}
    print("After both delays: 13 second rows, 75 third rows, 868 pairs.")
    print("Reduced range: 201 to 264. One pair remains at 201.")
    print("The later third-move theorem excludes 201 in the uncapped game. See ThirdStar.md.")


if __name__ == "__main__":
    check()
