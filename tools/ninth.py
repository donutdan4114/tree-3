#!/usr/bin/env python3
"""Ninth-move counts and a finite obstruction after G(z,B,G,G).

Run python3 -B tools/ninth.py from the repository root with Python 3.10+.
The rows F and L name the *fourth* move. The unused four-vertex pattern z
is L in row F and F in row L. A marked tree contains the row's z.

Consider a single function applied to each move, independently of its
turn and history. Suppose it sends every legal one- or two-move suffix
starting on turn nine to a legal suffix in the other row, with the same
budgets. It suffices to test pairs x,y both drawn from the ninth pool.
Each also fits on turn ten. If x does not embed in y, the pair is legal,
so the images cannot embed in that order. Distinct isomorphism classes
therefore get distinct images, since mutual embedding implies isomorphism.
Equal pool sizes make the function bijective on classes. If the function
uses vertex numbers we can first choose one representative per class.

For each x count the targets in its own pool into which x embeds,
including itself. The degree of an image cannot exceed the degree of its
source, by bijectivity and reflection. Thus at each degree threshold
the source must have at least as many qualifying trees as the target.
The two thresholds checked below contradict the two directions separately.

Each test uses the same colour or pattern requirement on both sides.
In particular, the marked-only test requires marked outputs too.
These tests do not compare optimal lengths or exclude history-dependent
maps, different maps on different turns, or maps only for optimal play.
"""
from collections import Counter

from row_shift import (
    B, F, G, L, OPENINGS, blue as blue_node, direct, generate, green, ideal, size, test, zeros,
)


def legal_ninth(previous, opening, z):
    """Filter the turn-seven residual through size nine by the eighth move."""
    eighth = green(z, B, G, G)
    assert {opening[0], z} == {F, L}
    assert size(eighth) == 8 and eighth in previous
    assert all(not direct(forbidden, eighth) for forbidden in opening)
    # Cross-check the new exclusion and the marking test using the
    # recursive injection matcher, independently of the ideal computation.
    for t in previous:
        assert direct(eighth, t) == (eighth in ideal(t))
        assert direct(z, t) == (z in ideal(t))
    return frozenset(t for t in previous if eighth not in ideal(t))


def maximal(pool):
    """Remove every shape strictly below some legal ninth move."""
    result = set(pool)
    for target in pool:
        result.difference_update(ideal(target) - {target})
    return frozenset(result)


def describe(name, pools, expected, thresholds):
    print(name)
    for row, pool in zip(("F", "L"), pools, strict=True):
        by_size = Counter(map(size, pool))
        counts = tuple(by_size[n] for n in range(1, 10))
        assert counts == expected and len(pool) == sum(expected)
        top = maximal(pool)
        assert top == frozenset(t for t in pool if size(t) == 9)
        print(f"  {row}  sizes 1 to 9 {counts}  total {len(pool)}  maximal {len(top)}")
    # row_shift.test checks pool equality, both threshold counts and the
    # reversal of their inequalities. Its edges include self-comparisons.
    test(pools, 9, 9, thresholds)


def group_counts(full, z):
    """Count the cases in Nine.md independently of the Lean proof."""
    edge, fork = green(G), green(G, G)
    five = {green(z, B, green(edge)), green(z, B, fork),
            green(z, blue_node(G), edge), green(z, green(B), edge),
            green(z, edge, edge)}
    assert len(five) == 5 and five <= full
    # The comparison tree need not be a playable ninth move.
    target = green(z, green(blue_node(G)), green(fork))
    assert all(direct(t, target) for t in five)
    last = {green(z, z), green(z, edge, G, G), green(z, G, G, G, G)}
    assert last <= full and not five & last
    groups = Counter()
    for t in full - five - last:
        arms = list(t[1])
        arms.remove(z)
        if len(arms) == 1:
            assert arms[0] != z and size(arms[0]) == 4
        else:
            assert len(arms) == 2 and G in arms
            arms.remove(G)
            assert size(arms[0]) == 3
        assert direct(t, green(z, arms[0], G))
        groups[len(t[1])-1] += 1
    assert groups == {1: 17, 2: 7}


def main():
    tags = (L, F)
    pools = tuple(legal_ninth(game, opening, z)
                  for game, opening, z in zip(generate(), OPENINGS, tags, strict=True))
    blue = tuple(frozenset(t for t in pool if zeros(t)) for pool in pools)
    marked = tuple(frozenset(t for t in pool if z in ideal(t))
                   for pool, z in zip(pools, tags, strict=True))

    describe("Blue required", blue,
             (1, 2, 5, 14, 43, 139, 466, 1581, 5471),
             [(10, 2216, 2217), (12, 2155, 2154)])
    describe("Unrestricted colours", pools,
             (2, 3, 7, 18, 52, 159, 514, 1696, 5757),
             [(10, 2414, 2415), (12, 2352, 2351)])
    describe("Marked required", marked,
             (0, 0, 0, 1, 1, 2, 5, 12, 32),
             [(10, 12, 13), (12, 10, 9)])

    # Check every ordered pair in the small marked pools independently.
    # Count arms beside one copy of z, even when there are two copies.
    expected_arms = {1: 18, 2: 12, 3: 1, 4: 1}
    for pool, z in zip(marked, tags, strict=True):
        assert all(direct(x, y) == (x in ideal(y)) for x in pool for y in pool)
        full = maximal(pool)
        assert all(colour == 1 and z in children for colour, children in full)
        arms = Counter(len(children) - 1 for _, children in full)
        assert arms == expected_arms
        group_counts(full, z)
    print("  Each row has 32 marked trees of size nine.")
    print("  Counts by number of arms beside z", expected_arms)
    print("  Cases in Nine.md verified in each row: 17 + 7 + 5 + 1 + 1 + 1.")
    print("Both directions fail for a fixed map in each game.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    main()
