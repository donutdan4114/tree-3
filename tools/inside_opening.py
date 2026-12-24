"""Finite checks of the four-copy exchange. See InsideOpening.md."""
from functools import cache
from itertools import combinations_with_replacement as pairs, product

from five_upper import root, up, leaf, star, size, emb, match, through


def comb(runs):
    tree = leaf
    for length in reversed(runs):
        tree = root(up(tree, length), leaf)
    return tree


def check(d):
    b = d + 2

    def full(*parts):
        return root(*parts, *star(d - len(parts)))

    edge = up(leaf)
    path, fork = up(edge), star(2)
    plain = star(d + 1)
    least = full(edge)
    double = full(edge, edge)
    minima = (double, up(least), full(path), full(fork))
    m0, m1 = full(star(3)), full(root(edge, edge))
    marks = (double, m0, m1)
    guard = full(comb([0] * (d + 1)))
    tags = [root(guard, root(up(leaf, 3 - i), *star(i))) for i in range(4)]
    assert len(set(tags)) == 4 and all(size(z) == 3*b + 3 for z in tags)

    def strict(t):
        return size(t) > b and emb(least, t) and not emb(plain, t)

    @cache
    def encode(i, t):
        if i == 1:
            assert len(t) == d
            return root(root(least, *t[:-2]), root(least, *t[-2:]))
        if len(t) == d:
            return full(comb([size(v) for v in t]))
        if not t:
            return star(3)
        return root(*(encode(i, v) for v in t))

    pool = {t for t in through(b + 3) if strict(t)}
    small = [t for t in pool if size(t) <= b + 2]
    for lengths in pairs(range(1, 5), d):
        for ray in (lambda j: up(leaf, j - 1), lambda j: star(j - 1)):
            t = full(*(ray(j) for j in lengths))
            if strict(t):
                pool.update((t, root(t, up(t))))
    for i in range(1, 4):
        source = [t for t in pool if not emb(minima[i], t)]
        for t in source:
            w = encode(i, t)
            assert size(w) <= 4*size(t)
            assert not any(emb(h, w) for h in (plain, *marks, guard))
        for t, v in product(source, repeat=2):
            assert not emb(encode(i, t), encode(i, v)) or emb(t, v)

    blocks = set()
    cases = set()
    for i, j in pairs(range(4), 2):
        if j == 0:
            continue
        opener = root(minima[i], minima[j])
        for a, c in pairs(small, 2):
            original = root(a, c)
            if match(opener, original):
                continue
            options = [(k, encode(k, t), root(double, v)) for k in {i, j}
                       for t, v in ((a, c), (c, a)) if k and not emb(minima[k], t)]
            if not options:
                assert not emb(double, a) and not emb(double, c)
                options = [(0, leaf, root(double, a, c))]
            for k, left, right in options:
                cases.add(k)
                label = root(tags[k], left)
                assert strict(label) and strict(right)
                assert not any(emb(m, label) for m in marks)
                block = tuple(root(up(label, p), right) for p in (3, 2, 1, 0))
                assert b + size(block[0]) - 1 <= 4*(b + size(original) - 1) + 10*b + 3
                assert all(not match(v, w) for h, w in enumerate(block) for v in block[:h])
                blocks.add((original, block))
    assert cases == set(range(4))
    # Any comparison across blocks implies one from shortest to longest.
    for (a, block), (c, other) in product(blocks, repeat=2):
        assert not match(block[-1], other[0]) or match(a, c)

    prefix = [root(double, double), root(m0, double), root(m0, m0)]
    for t in (full(edge, edge, edge), full(path, path), full(fork, fork),
              full(path, fork), full(edge, star(6)), full(edge, up(leaf, 5)),
              full(edge, path), double):
        prefix.append(root(m1, t))
    for h, pair in enumerate(prefix):
        assert size(pair) - 1 <= 2*b + 2 + h
        assert all(strict(t) and any(emb(m, t) for m in marks) for t in pair)
        assert not any(match(v, pair) for v in prefix[:h])
        assert not any(match(pair, w[0]) for _, w in blocks)
    print(f"d={d}, {len(pool)} trees, {len(blocks)} images, {len(blocks)**2} block comparisons")
    for call in (size, emb, match):
        call.cache_clear()


if __name__ == "__main__":
    for degree in (7, 8):
        check(degree)
