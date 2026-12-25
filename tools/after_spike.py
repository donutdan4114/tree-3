"""Finite audit for AfterSpike.md. Trees are canonical tuples of child trees.

Use an independent matching algorithm on small degrees. These samples
exercise the two replay forms, seven restrictions and their size bounds.
"""
from functools import cache
from itertools import combinations_with_replacement, product

TIP = ()


def node(*xs):
    return tuple(sorted(xs))


def up(tree, count=1):
    for _ in range(count):
        tree = (tree,)
    return tree


def path(n):
    return up(TIP, n - 1)


def star(n):
    return (TIP,) * (n - 1)


@cache
def size(t):
    return 1 + sum(map(size, t))


@cache
def degree(t):
    return max([len(t), *map(degree, t)])


@cache
def successors(t):
    return {up(t), node(TIP, *t)} | {
        node(*t[:i], larger, *t[i + 1:])
        for i, child in enumerate(t) for larger in successors(child)
    }


@cache
def enters(x, y):
    if size(x) > size(y):
        return False
    if size(x) == size(y):
        return x == y
    return not x or any(enters(x, z) for z in y) or aligns(x, y)


@cache
def aligns(a, b):
    if len(a) > len(b):
        return False
    if not a or not a[-1]:  # remaining source children are all tips
        return True
    return any(
        enters(a[-1], z) and aligns(a[:-1], b[:i] + b[i + 1:])
        for i, z in enumerate(b) if i == 0 or z != b[i - 1]
    )


def match(a, b):
    (x, y), (v, w) = a, b
    return (enters(x, v) and enters(y, w)) or (enters(x, w) and enters(y, v))


def comb(coords):
    t = TIP
    for j in reversed(coords):
        t = node(TIP, up(t, j))
    return t


def group(t, marker, encode):
    children = [encode(x) for x in t]
    return node(node(marker, *children[:2]), node(marker, *children[2:]))


def strip(t):
    count = 0
    while len(t) == 1:
        count, t = count + 1, t[0]
    return t, count


def check(d):
    b = d + 2

    def graft(*xs):
        return node(*xs, *((TIP,) * (d - len(xs))))

    y = graft(path(2))
    spike = graft(path(2), path(2))
    k = graft(star(3))
    m0 = graft(star(4))
    m1 = graft(node(path(2), path(2)))
    rivals = [
        graft(path(4)), graft(up(star(3))), graft(node(TIP, path(2))),
        up(graft(path(3))), up(k), up(up(y)), node(y, TIP),
    ]

    @cache
    def local(x, i):
        if len(x) == d:
            z = max(x, key=size)
            assert sum(bool(t) for t in x) <= 1
            if i < 2:
                return graft(comb([size(t) for t in z] + [0] * (d - len(z))))
            if i == 2:
                body, pad = strip(z)
                return graft(up(node(TIP, path(len(body) + 1)), pad))
            return graft(path(size(z) + 2))
        return star(4) if not x else node(*(local(t, i) for t in x))

    def inner(t):
        return group(t, y, lambda z: z)

    def code(t, i):
        if i < 3:
            return local(t, i)
        if i < 5:
            return group(t, k, lambda z: local(z, i))
        if i == 5:
            return group(t, k, inner)
        body, pad = strip(t)
        return up(inner(body), pad)

    assert len({m0, *rivals}) == 8
    for x in [m0, *rivals]:
        assert size(x) == b + 2 and degree(x) == d and enters(y, x)
        assert not enters(spike, x)

    # Enumerate three levels above y and add some deeper and wider branches.
    layer = {y}
    pool = {
        graft(y), graft(path(9)), graft(star(d + 1)), graft(node(path(2), path(4))),
        node(y, y), node(y, k, TIP), up(y, 6), node(k, star(3)),
    }
    for _ in range(3):
        layer = {v for x in layer for v in successors(x) if degree(v) <= d}
        pool.update(layer)
    missing = [x for x in pool if not enters(spike, x)]
    taking = [x for x in pool if enters(spike, x)]
    unmixed = list(combinations_with_replacement(missing, 2))
    packets = [node(spike, *z) for z in unmixed]
    arms = {
        graft(path(2), path(2), path(2)), graft(path(3), path(3)),
        graft(star(3), star(3)), graft(path(3), star(3)),
    }
    payloads = {path(2)}
    for _ in range(4):
        payloads = {v for x in payloads for v in successors(x) if degree(v) < d}
        arms.update(graft(path(2), v) for v in payloads)
    assert all(enters(spike, t) and not any(enters(w, t) for w in arms) for t in packets)
    assert all(
        enters(t, v) == match(z, z1)
        for z, t in zip(unmixed, packets) for z1, v in zip(unmixed, packets)
    )
    assert all(
        enters(node(x, TIP), node(v, TIP)) == enters(x, v) for x, v in product(taking, repeat=2)
    )
    count = 0
    for i, rival in enumerate(rivals):
        data = [(x, up(code(x, i), 3)) for x in missing if not enters(rival, x)]
        for x, v in data:
            assert degree(v) <= d and enters(y, v) and size(v) > size(m1)
            assert all(not enters(j, v) for j in (spike, m0, m1))
            assert size(v) <= 4 * size(x) + 2 * b * b + 3
            for z, w in data:
                assert not enters(v, w) or enters(x, z)
                count += 1
    print(f"Degree {d} passed {len(unmixed)**2} packet and {count} variable comparisons.")
    return len(unmixed)**2, count


if __name__ == "__main__":
    counts = [check(d) for d in (4, 5, 6)]
    assert tuple(map(sum, zip(*counts))) == (2_155_042, 22_667)
