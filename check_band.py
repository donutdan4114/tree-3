"""Finite checks for BandShape and BandStack using unordered tree embeddings."""
from collections import Counter
from itertools import combinations, permutations, product

from check_spine import B, G, body, embeds, green, guard


def size(tree):
    return 1 + sum(map(size, tree[1]))


def root_match(s, t):
    """Test the actual child assignments with the two roots fixed."""
    return s[0] == t[0] and any(
        all(embeds(x, y) for x, y in zip(s[1], assignment))
        for assignment in permutations(t[1], len(s[1]))
    )


def line(rows, b, x):
    tree = body(0, b, x)
    for a, m in reversed(rows):
        tree = body(a, m, tree)
    assert size(tree) == size(x) + b + 1 + sum(2*a + m + 1 for a, m in rows)
    assert embeds(B, tree)
    return tree


def check():
    if not __debug__:
        raise RuntimeError("run without -O so assertions are checked")
    payloads = (G, green(G), green(G, G), green(green(G)))
    prefix = ((0, (B,)), (0, (G, G)), (0, (green(G, G),)),
              (0, (green(green(green(G))),)), (0, (green(green(G)),)), (0, (green(G),)))
    assert all(size(t) <= i for i, t in enumerate(prefix, 2))
    assert all(not embeds(s, t) for s, t in combinations(prefix, 2))
    # Exhaustive up to depth two and two blue arms per band. Add longer
    # stacks with three ranks, repeated maxima, and an interior maximum.
    arms = [(a, m) for a in range(3) for m in range(3-a)]
    words = [w for k in range(3) for w in product(arms, repeat=k)]
    for ranks in ((2, 1, 0), (0, 2, 1), (2, 0, 2), (1, 2, 0, 2), (2, 1, 2, 0, 1)):
        for extra in (0, 1):
            words.append(tuple((a, extra if a < 2 else 0) for a in ranks))
    cases = [(line(w, b, x), w, b, x) for w, b, x in product(words, (1, 2), payloads)]
    splits = [green(body(a, m, x), guard) for (a, m), x in product(arms, payloads) if a+m]
    for s, t in product(prefix, splits):
        assert not embeds(s, t)
    for s, (t, *_) in product(prefix + tuple(splits), cases):
        assert not embeds(s, t)

    counts = Counter()
    for (s, u, p, x), (t, v, q, y) in product(cases, repeat=2):
        hit = embeds(s, t)
        if u:
            tail = s[1][-1]
            if hit:
                assert embeds(tail, t)  # drop
            if not v:
                assert not hit  # avoidBody
                continue
            (a, m), (b, n) = u[0], v[0]
            target_tail = t[1][-1]
            root = a <= b and a+m <= b+n and embeds(tail, target_tail)
            dive = embeds(s, target_tail)
            assert hit == (root or dive), (u, v)
            if hit:
                assert root == root_match(s, t)
                counts['both' if root and dive else 'root' if root else 'dive'] += 1
        if not hit:
            continue
        counts['hits'] += 1
        assert len(u) <= len(v)
        if len(u) == len(v):
            assert all(a <= b and a+m <= b+n for (a, m), (b, n) in zip(u, v))
            assert p <= q
            if p == q:
                assert embeds(x, y)
        if not u:
            continue
        # Each pass checks Stack over a fresh base. When the largest
        # rank occurs equally often, its first occurrence starts a Top
        # of that fixed count. Use this Top as the next base and test
        # the lower ranks in front of it.
        left, right = u, v
        while left:
            ranks = {a for a, _ in left + right}
            d = max(ranks)
            r = sum(a == d for a, _ in left)
            k = sum(a == d for a, _ in right)
            assert r <= k
            if len(ranks) >= 3:
                counts['mixed'] += 1
            if len(left) > 1 and right and left[1][0] == right[0][0] == d:
                assert r - (left[0][0] == d) != k  # topGood
            if r != k:
                break
            if left[0][0] == right[0][0] == d:
                assert m <= n and embeds(tail, target_tail)  # reflect
                counts['reflected' if left == u else 'nested'] += 1
            left = left[:next(i for i, (a, _) in enumerate(left) if a == d)]
            right = right[:next(i for i, (a, _) in enumerate(right) if a == d)]
    assert all(counts[key] for key in ('root', 'dive', 'both', 'mixed', 'reflected', 'nested'))
    print(f"Band checks passed for {len(cases)**2:,} ordered pairs "
          f"({counts['hits']:,} embeddings). Band matches: {counts['root']:,} root only, "
          f"{counts['dive']:,} dive only, {counts['both']:,} both. "
          f"{counts['reflected']:,} direct and {counts['nested']:,} nested reflections, "
          f"{counts['mixed']:,} three-rank matches, "
          f"{len(prefix)*(len(splits)+len(cases)):,} prefix exclusions and "
          f"{len(splits)*len(cases):,} split exclusions.")


if __name__ == "__main__":
    check()
