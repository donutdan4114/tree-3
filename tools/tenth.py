#!/usr/bin/env python3
"""Finite checks after the forced ninth tree, run with Python 3.10+.

The Lean classification in TwinRows is used to choose the candidate family.
The two finite matchers check that family independently. We also exhibit
why a substitution on arbitrary interleaved plays would be insufficient.
"""
from collections import Counter

from complex_ninth import opening, replace_tag
from d_skeleton import forests, zeros
from row_shift import B, F, G, L, OPENINGS, direct, green, ideal, size


def marked(prefix, z):
    candidates = {z} | {green(z, *xs) for k in range(6) for xs in forests(k)}
    assert all(direct(a, x) == (a in ideal(x)) for a in prefix for x in candidates)
    valid = {x for x in candidates if ideal(x).isdisjoint(prefix)}
    assert all(size(x) <= 10 and direct(z, x) for x in valid)
    return valid


def main():
    tags = (L, F)
    rows = [(*opening(row, z), green(z, z))
            for row, z in zip(OPENINGS, tags, strict=True)]
    pools = [marked(row, z) for row, z in zip(rows, tags, strict=True)]
    for z, other, src, dst in ((L, F, 0, 1), (F, L, 1, 0)):
        images = {x: replace_tag(x, z, other) for x in pools[src]}
        assert set(images.values()) == pools[dst] and len(images) == len(pools[dst])
        assert all(size(x) == size(y) for x, y in images.items())
        for x in images:
            for y in images:
                assert direct(x, y) == (x in ideal(y)) == direct(images[x], images[y])
        for x in images:
            if size(x) < 10:
                assert any(size(y) == size(x)+1 and direct(x, y) for y in images)
        # The unmarked tree G(B,A) can use the extra B of G(z,B)
        # while A fits in precisely one of the two four-vertex tags.
        a, = other[1]
        first = green(B, a)
        second = green(z, B)
        assert zeros(first) and size(first) <= 10
        assert all(ideal(first).isdisjoint(row) for row in rows)
        assert second in images and not direct(first, second)
        assert direct(first, images[second])
    counts = Counter(map(size, pools[0]))
    widths = Counter(len(t[1])-1 for t in pools[0] if size(t) == 10)
    assert [counts[k] for k in range(4, 11)] == [1, 1, 2, 5, 12, 31, 88]
    assert widths == {1: 51, 2: 32, 3: 3, 4: 1, 5: 1}
    # Test the remaining shapes at cost 5 and 6. The theorem proving
    # that every optimum uses the five-leaf forest is in Tenth.lean.
    def wide(n):
        return {xs for xs in forests(n) if len(xs) >= 3 and not any(map(zeros, xs))}

    first = wide(5)
    winner = (G,)*5
    assert winner in first and len(first) == 5
    assert Counter(len(xs) for xs in first) == {3: 3, 4: 1, 5: 1}
    for z, pool, row in zip(tags, pools, rows, strict=True):
        assert {green(z, *xs) for xs in first} == {
            t for t in pool if size(t) == 10 and len(t[1]) >= 4
        }
        turn10 = green(z, *winner)
        possible = set()
        for xs in wide(6):
            turn11 = green(z, *xs)
            assert size(turn11) == 11 and ideal(turn11).isdisjoint(row)
            assert direct(turn10, turn11) == (turn10 in ideal(turn11)) == (len(xs) >= 5)
            if len(xs) <= 4:
                possible.add(xs)
        assert Counter(len(xs) for xs in possible) == {3: 7, 4: 3}
    print("Full-size wide forests per row on turns 10 and 11:", len(first), len(possible))
    print("Marked shapes at sizes four to ten:", [counts[k] for k in range(4, 11)])
    print("Full shapes by number of sides:", sorted(widths.items()))
    print("Ordered pairs per direction:", len(pools[0])**2)
    print("Interleaved counterexamples verified in both directions.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    main()
