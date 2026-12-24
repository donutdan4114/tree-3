"""Check the compulsory middle-tree counts on small inputs. See InsideFive.md."""
from collections import Counter
from itertools import combinations_with_replacement
from math import comb

from five_upper import leaf, up, root, star, trees, size, emb


def totals(d, limit, avoid):
    """Count unlabelled rooted shapes by adding multisets of children by size."""
    arity = d - int(avoid)
    forests = {(0, 0): 1}
    for n in range(1, limit + 1):
        count = sum(forests.get((j, n - 1), 0) for j in range(arity + 1))
        if avoid and n == d + 1:
            count += 1  # The only permitted degree-d root has all tips.
        yield count
        if not count:
            continue
        fresh = Counter(forests)
        for (j, m), number in forests.items():
            for k in range(1, min(arity - j, (limit - 1 - m)//n) + 1):
                fresh[j + k, m + k*n] += number * comb(count + k - 1, k)
        forests = fresh


def full(d, last):
    pool = {up(leaf, 2), star(2)}
    length = 3
    for i in range(last + 1):
        number = comb(len(pool) + d - 1, d)
        pool = {root(*xs) for xs in combinations_with_replacement(pool, d)}
        length = 1 + d*length
        assert len(pool) == number
        assert all(size(t) == length for t in pool)
        print(f"d={d}, level {i}, {length} vertices, {number} shapes")


def check(d, limit):
    plain = star(d + 1)
    y = root(up(leaf), *star(d - 1))
    all_trees = list(totals(d, limit, False))
    missing = list(totals(d, limit, True))
    middle = set()
    for n in range(1, limit + 1):
        allowed = [t for t in trees(n) if not emb(plain, t)]
        actual = {t for t in allowed if emb(y, t)}
        assert len(allowed) == all_trees[n - 1]
        assert len(actual) == all_trees[n - 1] - missing[n - 1]
        middle.update(actual)
    for side in (star(2), up(leaf, 2)):
        uppers = (root(plain, side), root(plain, up(leaf)),
                  root(plain, leaf), up(plain), plain)
        assert len({root(w, y, t) for w in uppers for t in middle}) == 5*len(middle)
    print(f"d={d}, through {limit} vertices, {len(middle)} middle shapes, {5*len(middle)} triples")


if __name__ == "__main__":
    for degree in (3, 4, 5, 7, 8):
        check(degree, 12)
    for degree, last in ((2, 4), (3, 2), (7, 1)):
        full(degree, last)
    b = 2**48
    t = 3*b - 1
    assert 48*(20*t + 1) + 12 <= 1000*t
    print(f"At d={b-2}, the exponent comparison holds through level {20*t}.")
