"""Small independent checks of the letters in TreeThree/NestLetters.lean."""
from functools import lru_cache
from itertools import product


def node(*children):
    return tuple(sorted(children))


TIP = ()


def lift(i, tree):
    for _ in range(i):
        tree = (tree,)
    return tree


def path(vertices):
    return lift(vertices - 1, TIP)


@lru_cache(None)
def size(tree):
    return 1 + sum(map(size, tree))


@lru_cache(None)
def assign(source, target):
    """Match child occurrences injectively, allowing a dive inside each child."""
    if not source:
        return True
    if len(source) > len(target):
        return False
    for i, child in enumerate(target):
        if i and target[i - 1] == child:
            continue
        if enters(source[-1], child) and assign(source[:-1], target[:i] + target[i + 1:]):
            return True
    return False


@lru_cache(None)
def enters(source, target):
    return assign(source, target) or any(enters(source, child) for child in target)


def deep(i, h):
    return lift(i, node(path(h + 2), TIP))


def broad(i, h):
    return node(*((path(2),) * (i + 1) + (TIP,) * (h + 1)))


def trees(limit):
    """List unordered trees by size, taking child indices in nondecreasing order."""
    pool = [TIP]

    def children(budget, start=0):
        if not budget:
            yield ()
            return
        for i in range(start, len(pool)):
            cost = size(pool[i])
            if cost > budget:
                break
            for rest in children(budget - cost, i):
                yield (pool[i],) + rest

    for count in range(2, limit + 1):
        pool += [node(*xs) for xs in children(count - 1)]
    return pool


def main():
    marker = node(path(3), path(2))
    assert size(marker) == 6
    keys = list(product(range(7), range(6)))
    for make in (deep, broad):
        for i, h in keys:
            letter = make(i, h)
            assert size(letter) == (i if make is deep else 2 * i) + h + 4
            assert not enters(marker, letter)
            for j, k in keys:
                other = make(j, k)
                assert enters(make(i, 0), other) == (i <= j)
                if (i, h) > (j, k):
                    assert not enters(letter, other)
    pool = trees(10)
    assert len(set(pool)) == len(pool) == 1205
    star = node(TIP, TIP, TIP)
    for initial in pool:
        if size(initial) >= 8:
            make = deep if enters(star, initial) else broad
            assert all(not enters(initial, make(*key)) for key in keys)
    x = 281_474_976_710_652
    a = x + 1
    phases, slack = divmod(6 * a + 10 - (3 * a + 40), 6)
    assert phases == 140_737_488_355_321 and slack == 3
    assert 4 * 32**4 + 3 * 32 <= 2**32
    print(f"Checked {2 * len(keys)**2} letter comparisons, {len(pool)} starting shapes, "
          f"{phases} phases and {slack} spare vertices.")


if __name__ == "__main__":
    main()
