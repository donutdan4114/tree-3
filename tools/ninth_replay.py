#!/usr/bin/env python3
"""Finite tests for a possible replay after 24 of the 32 marked ninth moves.

Run python3 -B tools/ninth_replay.py from the repository root.
The tree format and meet-preserving embedding test are from after_d.py.
We require a blue vertex. F and L name the fourth moves and z is the
other four-vertex tag. G denotes a green root and B a blue leaf.

Replace the proposed ninth move by ten moves through turn 18. Test the
replacement of every allowed marked tree of size at most ten and every
allowed unmarked tree of size at most five. A cost increase of at most
nine fits from turn 19. Check the whole prefix, every image and every
ordered pair, including pairs where the original sizes decrease.

This is a finite test. It does not prove the transformation for arbitrary
sizes, compare optimal lengths, or address the other eight marked moves.
"""
from after_d import F, L, O as G, W as BGG, Z as B
from after_d import blue, enters, enumerate_trees, green, has_zero, in_d, name, size


GG = green(G)
FORK = green(G, G)
CHAIN = green(GG)
FOUR = (green(CHAIN), green(FORK), green(GG, G), green(G, G, G))
PURE = (*FOUR, FORK, CHAIN, GG, G)


def opening(z):
    first = F if z == L else L
    fifth = blue(green(CHAIN)) if z == L else blue(green(G, G, G))
    return [first, fifth, green(green(z)), green(z, B, B), green(z, B, G, G)]


def front(z):
    return [green(z, G, G, G, G), green(z, GG, GG, G),
            *(green(z, u, G, G) for u in PURE)]


def valid(t, prefix):
    return in_d(t) and not any(enters(x, t) for x in prefix)


def check_prefix(prefix):
    # in_d checks the two prohibitions at turns two and three.
    for turn, t in enumerate(prefix, 4):
        assert size(t) <= turn and valid(t, prefix[:turn-4]), (turn, name(t))


def marker(a, double):
    if has_zero(a):
        return a
    if double:
        return green(BGG) if a == CHAIN else green(B, G, G)
    return green(B, a)


def replay(t, z, m, double):
    if not enters(z, t):
        return green(B, B, B, t)
    if t == z:
        return t
    sides = list(t[1:])
    sides.remove(z)
    if double and len(sides) <= 1:
        # Keep the bare stem and the twin. Protect every other single arm.
        if not sides or sides[0] == z:
            return t
        q = green(green(green(green(m))))
        return green(z, green(q, sides[0]))
    marked = [x for x in sides if has_zero(x)]
    if marked:
        x, = marked
        sides.remove(x)
        assert x == z or not enters(m, x)
        slot = green(green(m)) if x == z else green(m, x)
    else:
        slot = m
    h = green(slot, *sides)
    return green(z, h, G) if double else green(z, h)


def check(z, pool, a, double):
    ninth = green(z, a, G) if double else green(z, a)
    before = opening(z) + [ninth]
    after = opening(z) + front(z)
    check_prefix(before)
    check_prefix(after)
    assert size(ninth) == 9 and len(after) - len(before) == 9
    m = marker(a, double)
    assert enters(a, m) and in_d(m) and not enters(z, m)
    pairs = []
    for t in pool:
        if not valid(t, before):
            continue
        y = replay(t, z, m, double)
        assert size(y) <= size(t) + 9 and valid(y, after), (name(t), name(y))
        pairs.append((t, y))
    for t, y in pairs:
        for u, v in pairs:
            assert not enters(y, v) or enters(t, u), tuple(map(name, (t, y, u, v)))
    return ninth, len(pairs)


def main():
    trees = enumerate_trees(10, True)
    singles = [t for t in trees if size(t) == 4 and t not in (F, L)] + list(FOUR)
    doubles = [t for t in trees if size(t) == 3] + [CHAIN, FORK]
    assert (len(singles), len(doubles)) == (17, 7)
    for row, z in (("F", L), ("L", F)):
        pool = [t for t in trees if size(t) <= 5 or enters(z, t)]
        marked = {t for t in pool if size(t) == 9 and enters(z, t) and valid(t, opening(z))}
        assert len(marked) == 32
        results = dict(check(z, pool, a, double)
                       for double, choices in ((False, singles), (True, doubles))
                       for a in choices)
        assert len(results) == 24 and results.keys() <= marked
        tested = sum(n*n for n in results.values())
        print(f"Row {row}  17 singles and 7 pairs passed, {tested} ordered pairs.")
        print("  Untested ninth moves", *sorted(map(name, marked - results.keys())))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    main()
