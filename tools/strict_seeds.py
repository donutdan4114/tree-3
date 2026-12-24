"""Check the minimal pairs and the two- and three-elongation test.

Uses compressed leaf counts. Exhaustive over small trees only. No
maximum-length computation or prediction about a winning first pair.
"""
from itertools import combinations_with_replacement
from five_pair import node, path, unary, star, le, mat, shapes, sz


def test(b, pool):
    plain = star(b)
    edge = path(2)

    def extended(*arms):
        return node(*arms, tips=b-2-len(arms))

    least = extended(edge)
    double = extended(edge, edge)
    triple = extended(edge, edge, edge)
    choices = [double, unary(least), extended(path(3)), extended(star(3))]

    def strict(t):
        return sz(t) > b and le(least, t) and not le(plain, t)

    assert all(sz(t) == b+1 and strict(t) for t in choices)
    assert sz(triple) == b+2 and strict(triple)
    assert [t for t in choices if le(t, triple)] == [double]
    if b+1 in pool:
        first = [t for t in pool[b+1] if strict(t)]
        assert len(first) == 4 and set(first) == set(choices)
        for row in pool.values():
            for t in row:
                if strict(t):
                    assert any(le(c, t) for c in choices)

    pairs = list(combinations_with_replacement(choices, 2))
    assert len(pairs) == 10
    for x in pairs:
        assert [y for y in pairs if mat(y, x)] == [x]
    probe = (double, triple)
    assert [x for x in pairs if mat(x, probe)] == [(double, double)]
    assert all(not mat(probe, x) for x in pairs)


if __name__ == "__main__":
    pool = shapes(11)
    assert sum(map(len, pool.values())) == 3047
    for b in (7, 8, 9, 10, 12, 20, 2**48):
        test(b, pool)
    print("Four minimal shapes, ten incomparable pairs, one predecessor of the test pair.")
    print("Exhaustive pool through size 11 at b=7 through 10. Named shapes also checked at b=12, 20, 2^48.")
