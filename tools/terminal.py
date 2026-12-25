"""Test the one-vertex partners in Terminal.md at the actual degree.
The count concerns legal continuations, without optimizing lengths.
"""
from collections import Counter
from delay import node, size, embed, inject, grow


def check():
    b = 2**48
    d = b-2

    def pad(*args):
        return node(d-len(args), *args)

    p2 = node(1)
    p3 = node(0, p2)
    s3 = node(2)
    p4 = node(0, p3)
    p5 = node(0, p4)
    s4 = node(3)
    y, spike, m = pad(p2), pad(p2, p2), pad(s4)

    def free(x):
        return not embed(spike, x) and not embed(m, x)

    layer = [{y}]
    for k in range(1, 8):
        layer.append({x for u in layer[-1] for x in grow(u, d) if free(x)})
        assert all(size(x) == b+k and embed(y, x) for x in layer[-1])

    counts = Counter()
    example = pad(node(0, p2, s3)), pad(node(0, p3, p4))
    seen = False
    covers = {t: {v for v in grow(t, d) if free(v)} for t in layer[6]}
    assert all(embed(t, v) and size(v) == b+7 for t, ws in covers.items() for v in ws)
    for a in layer[4]:
        for t, ws in covers.items():
            if embed(a, t):
                continue
            choices = {w for w in ws if not embed(a, w)}
            counts[len(choices)] += 1
            prefix = [(spike, spike), (spike, m), (m, m), (spike, a), (m, a), (spike, t), (a, a)]
            assert len(choices) >= 2
            for w in choices:
                assert size(m)+size(w) == 2*b+9
                assert all(not inject(old, (m, w)) for old in prefix)
            if (a, t) == example:
                seen = True
                assert choices == {node(0, t), pad(node(0, node(0, p3, p4))),
                                   pad(node(0, p4, p4)), pad(node(0, p3, p5))}
        inject.cache_clear()
    assert seen
    assert counts == {3: 10, 4: 77, 5: 300, 6: 650, 7: 1531, 8: 3022,
                      9: 4117, 10: 2791, 11: 945, 12: 31}
    assert sum(counts.values()) == 13474
    assert sum(k*n for k, n in counts.items()) == 116361
    # A unary parent can restore the forbidden earlier arm.
    a = node(0, pad(p5))
    t = pad(node(0, node(0, node(0, p5))))
    assert a in layer[4] and t in layer[6]
    assert not embed(a, t) and embed(a, node(0, t))
    print("Free layers", list(map(len, layer)))
    print("Partner counts", sorted(counts.items()))
    print("Total triples", sum(k*n for k, n in counts.items()))


if __name__ == "__main__":
    check()
