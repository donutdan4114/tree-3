"""Finite checks of the opening and the revised supply in Sector.md.

Use delay.py's compressed stars. Count local continuations before using
the comparison of entire plays. No longest sequence is computed here.
"""
from collections import Counter
from itertools import combinations_with_replacement
from delay import node, degree, size, embed, inject, grow


def check():
    b = 2**48
    d = b-2

    def pad(*args):
        return node(d-len(args), *args)

    p2 = node(1)
    p3 = node(0, p2)
    s3 = node(2)
    s4 = node(3)
    y, spike, m = pad(p2), pad(p2, p2), pad(s4)

    def free(x):
        return not embed(spike, x) and not embed(m, x)

    layer = [{y}]
    for k in range(1, 7):
        layer.append({x for u in layer[-1] for x in grow(u, d) if free(x)})
        assert all(size(x) == b+k and embed(y, x) for x in layer[-1])

    # Six fixed trees used before the variable part of sectorWide.
    warm = [pad(child) for child in (
        node(0, s4), node(5), node(4),
        node(1, p2, p3), node(1, p2, s3), node(1, p2, p2)
    )]
    for i, w in enumerate(warm):
        assert degree(w) == d and not embed(spike, w)
        assert embed(m, w) and size(m) < size(w) <= b+3+i
        assert all(not embed(v, w) for v in warm[:i])

    cases, probes = Counter(), 0
    for a in layer[4]:
        amount = 0
        for t in layer[6]:
            if embed(a, t):
                continue
            amount += 1
            prefix = [(spike, spike), (spike, m), (m, m), (spike, a), (m, a), (spike, t)]
            for i, pair in enumerate(prefix):
                assert sum(map(size, pair)) == 2*b+2+i
                assert all(not inject(old, pair) for old in prefix[:i])
            generators = (spike, m, a, t)
            legal = {pair for pair in combinations_with_replacement(generators, 2)
                     if all(not inject(old, pair) for old in prefix)}
            assert legal == {(m, t), (a, a), (a, t), (t, t)}
            assert {p for p in legal if sum(map(size, p)) <= 2*b+8} == {(m, t), (a, a)}
            starters = [(a, a)] + [(t, w) for w in warm]
            for i, pair in enumerate(starters):
                assert sum(map(size, pair)) <= 2*b+8+i
                assert all(not inject(old, pair) for old in prefix + starters[:i])
            # A unary parent over M would enter a legal packet after
            # the rival (M,T) opening. The revised starters all miss it.
            assert all(not inject(old, (a, a)) for old in prefix + [(m, t)])
            packet = (t, node(0, m, a, a))
            assert inject((t, node(0, m)), packet)
            assert all(not inject(old, packet) for old in prefix + starters)
            probes += 1
        cases[amount] += 1
        inject.cache_clear()
    assert len(layer[4]) == 46 and probes == 13474
    print("Free layers", list(map(len, layer)))
    print("Compatible pairs", probes, "counts by number of partners", sorted(cases.items()))


if __name__ == "__main__":
    check()
