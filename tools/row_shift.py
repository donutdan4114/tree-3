#!/usr/bin/env python3
"""Finite obstruction to a fixed zero-cost translation after turn seven.

Run python3 -B tools/row_shift.py from the repository root, Python 3.10+.
Use rooted unordered colour-preserving meet embeddings with moving roots.
Each tree stands for one isomorphism class. The F and L columns denote
the fourth move, so F leaves the chain tag L and L leaves the fork tag F.

Let P and Q be the two option sets at the first residual turn. If a fixed
termwise map preserves legal histories of lengths one and two, then it maps
P into Q and reflects comparisons there. Indeed, if x does not enter y,
the history x, y is legal since both already fit on turn eight. The images
must be distinct. This forces injectivity on isomorphism classes since two
distinct classes cannot enter each other in both directions. Even if the
map uses vertex numbers, choose one representative per input class and
take output classes. Equal counts then give a bijection despite completely
free reassignment of all sizes up to eight.

For each x, write d(x) for the number of options y into which x enters,
including x itself. Reflection and bijectivity imply d(x) >= d(f(x)).
At every threshold d, at least as many source as target options must have
degree >= d. Thresholds with opposite count differences rule out both
directions. The same argument works with a separate equally sized band
of targets of size nine for maps reflecting all ordered comparisons that
respect the budget at each turn. The first-pool test alone suffices.

These tests do not compare optimal lengths. They leave open maps depending
on the history, rearrangements of sequences and arguments about optima only.
"""
from collections import Counter
from functools import cache
from itertools import product

from d_skeleton import direct, node, size, trees, zeros


def green(*children):
    return node(1, *children)


def blue(*children):
    return node(0, *children)


B, G = blue(), green()
F = blue(green(G, G))
L = blue(green(green(G)))
OPENINGS = (
    (F, blue(green(green(green(G)))), green(green(L)), green(L, B, B)),
    (L, blue(green(G, G, G)), green(green(F)), green(F, B, B)),
)


@cache
def ideal(t):
    """Compute all distinct embedded shapes without comparing every pair.

    If the target root is missed, one child receives the entire source.
    Otherwise each target child receives zero or one source child. These
    choices suffice because the meet of different arms is the matched root.
    """
    colour, children = t
    parts = [ideal(child) for child in children]
    result = set().union(*parts)
    for arms in product(*((None, *part) for part in parts)):
        result.add(node(colour, *(arm for arm in arms if arm is not None)))
    return frozenset(result)


def generate():
    # d_skeleton.trees constructs unordered multisets of smaller children.
    # Avoiding 00 and 0(1,1) is exactly the restriction that any blue root
    # has at most one child and all its descendants are green.
    all_trees = [t for n in range(1, 10) for t in trees(n)]
    assert len(set(all_trees)) == len(all_trees)
    assert all(t in ideal(t) for t in all_trees)
    # Cross-check against a separate recursive permutation matcher.
    # Check the exclusions against every tree, and every pair through six.
    tests = {blue(B), blue(G, G)}.union(*OPENINGS)
    for t in all_trees:
        for s in tests:
            assert direct(s, t) == (s in ideal(t))
        assert blue(B) not in ideal(t) and blue(G, G) not in ideal(t)
    small = [t for t in all_trees if size(t) <= 6]
    assert all(direct(s, t) == (s in ideal(t)) for s in small for t in small)
    for moves in OPENINGS:
        for turn, t in enumerate(moves, 4):
            assert size(t) == turn and zeros(t)
            assert ideal(t).isdisjoint(moves[:turn-4])
    return tuple(frozenset(t for t in all_trees if ideal(t).isdisjoint(moves))
                 for moves in OPENINGS)


def degrees(lower, upper):
    """Number of distinct upper targets per lower source."""
    counts = Counter(dict.fromkeys(lower, 0))
    for t in upper:
        counts.update(ideal(t).intersection(lower))
    return Counter(counts.values())


def at_least(hist, threshold):
    return sum(multiplicity for degree, multiplicity in hist.items()
               if degree >= threshold)


def test(games, first, last, thresholds):
    # Equal cut sizes make any size-nonincreasing reflecting map a
    # bijection on each cut, hence also on their difference.
    pools = [frozenset(t for t in game if size(t) <= first) for game in games]
    targets = pools if first == last else [
        frozenset(t for t in game if first < size(t) <= last) for game in games
    ]
    assert len(pools[0]) == len(pools[1]) and len(targets[0]) == len(targets[1])
    hist = [degrees(a, b) for a, b in zip(pools, targets)]
    labels = f"<= {first} to " + (f"<= {last}" if first == last else str(last))
    edges = [sum(d*n for d, n in h.items()) for h in hist]
    print(f"  {labels}   pool {len(pools[0])}   target {len(targets[0])}"
          f"   edges F,L {edges[0]}, {edges[1]}")
    for threshold, f, l in thresholds:
        actual = tuple(at_least(h, threshold) for h in hist)
        assert actual == (f, l), (labels, threshold, actual)
        print(f"    degree >= {threshold:2}    F {f:4}    L {l:4}")
    assert any(f < l for _, f, l in thresholds)
    assert any(l < f for _, f, l in thresholds)


def check(unrestricted, hit):
    games = [frozenset(t for t in g if zeros(t)) for g in unrestricted] if hit else unrestricted
    label = "Blue required" if hit else "Unrestricted colours"
    print(label)
    counts = [tuple(sum(size(t) == n for t in g) for n in range(1, 10)) for g in games]
    assert counts[0] == counts[1]
    print("  Each branch by size 1 through 9", counts[0])
    if hit:
        assert counts[0] == (1, 2, 5, 14, 43, 139, 466, 1582, 5475)
        test(games, 6, 6, [(13, 31, 32), (15, 24, 23)])
        test(games, 8, 8, [(16, 413, 416), (21, 209, 207)])
        test(games, 8, 9, [(18, 1214, 1219), (23, 677, 674)])
    else:
        assert counts[0] == (2, 3, 7, 18, 52, 159, 514, 1697, 5761)
        test(games, 4, 4, [(8, 7, 8), (10, 5, 4)])
        test(games, 8, 8, [(16, 478, 480), (21, 251, 249)])
        test(games, 8, 9, [(18, 1367, 1371), (23, 769, 766)])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    rows = generate()
    check(rows, True)
    check(rows, False)
    print("Both directions fail for a fixed map in each game.")
