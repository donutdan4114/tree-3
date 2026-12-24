"""Finite test of the full-marker rank code in Balance.md, with moving roots."""
from functools import cache
from itertools import permutations, product

# Share identical subtrees so the complete markers stay small in memory.
trees = []
ids = {}


def node(*children):
    key = tuple(sorted(children))
    if key not in ids:
        ids[key] = len(trees)
        trees.append(key)
    return ids[key]


@cache
def size(x):
    return 1 + sum(map(size, trees[x]))


@cache
def fits(x, y):
    if x == y:
        return True
    if size(x) >= size(y):
        return False
    a, b = trees[x], trees[y]
    if any(fits(x, child) for child in b):
        return True
    return any(all(fits(s, t) for s, t in zip(a, image))
               for image in permutations(b, len(a)))


def shapes(limit):
    result = [node()]

    def forests(n, low=0):
        if n == 0:
            yield ()
            return
        for i in range(low, len(result)):
            x = result[i]
            if size(x) > n:
                break
            for rest in forests(n - size(x), i):
                yield (x,) + rest

    for n in range(2, limit + 1):
        result.extend([node(*f) for f in forests(n - 1)])
    return result


@cache
def full(d, i):
    if i == 1:
        return node()
    return node(*([full(d, i - 1)] * d))


@cache
def rank(d, x):
    i = 1
    while fits(full(d, i + 1), x):
        i += 1
    return i


@cache
def code(d, i, x, rev):
    assert rank(d, x) <= i
    high = [u for u in trees[x] if rank(d, u) == i]
    low = [u for u in trees[x] if rank(d, u) < i]
    assert len(high) < d
    stack = full(d, 2 * i - 1)
    for u in (reversed(low) if rev else low):
        stack = node(code(d, i - 1, u, rev), stack)
    slots = [code(d, i, u, rev) for u in high]
    slots.extend([full(d, 2 * i)] * (d - 1 - len(high)))
    y = node(*slots, stack)
    assert rank(d, y) == 2 * i and size(y) > size(full(d, 2 * i))
    return y


def main():
    xs = shapes(7)
    assert len(set(xs)) == len(xs) == 85
    for d, i in product((3, 4), (2, 3)):
        assert all(rank(d, x) <= i for x in xs)
        codes = [(x, code(d, i, x, rev)) for x in xs for rev in (False, True)]
        for (x, u), (y, v) in product(codes, repeat=2):
            assert not fits(u, v) or fits(x, y), (x, y, u, v)
        print(f"d={d}, i={i}: {len(codes)**2:,} ordered pairs with both list orders passed.")


if __name__ == "__main__":
    main()
