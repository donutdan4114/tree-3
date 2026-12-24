"""Uncapped Three. Enumerate a superset of optimal starts after the stars.

Use the necessary conditions of StarOpening.actual, StarHigh.high and
Second.threeCosts. Neither the cap optimum nor the m=45 reduction is used.
"""
from collections import Counter
from compressed import adj, covers, layer, size, star, triple, up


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

    losses = Counter()
    best = set()
    for y, y1 in rows.items():
        assert layer(y) == t+1 and y1 <= third
        y2 = adj(covers(y))
        for z in third - y1:
            assert layer(z) == t+2
            lost = (len(x1), len(x2 | covers(y)), len(x3 | y2 | covers(z)))
            losses[sum(lost)] += 1
            if sum(lost) == 201:
                assert lost == (6, 34, 161)
                best.add((y, z))
    assert sum(losses.values()) == 12156 and (min(losses), max(losses)) == (201, 305)
    diag = triple(d, d, d)
    assert best == {(diag, triple(a, a, star(m+4))), (diag, triple(d, d, star(m+2)))}
    print("Candidate pairs:", sum(losses.values()), "loss range:", min(losses), max(losses))
    print("Minimizers in this finite superset:", len(best), "with losses 6, 34, 161.")
    print("Attainability in an optimal uncapped play remains open.")


if __name__ == "__main__":
    check()
