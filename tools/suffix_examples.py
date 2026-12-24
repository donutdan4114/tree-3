"""Examples for Counting.md. Only the stated finite instances are tested."""
from functools import lru_cache
from itertools import combinations_with_replacement, permutations, product


def path(n):
    tree = ()
    for _ in range(1, n):
        tree = (tree,)
    return tree


fork = ((), ())


@lru_cache(None)
def embed(a, b):
    """Match at a descendant or inject children at the root."""
    if a == b or any(embed(a, c) for c in b):
        return True
    return any(all(embed(x, y) for x, y in zip(a, children))
               for children in permutations(b, len(a)))


def fits(a, b):
    return any(all(embed(x, y) for x, y in zip(a, arms))
               for arms in permutations(b))


def size(tree):
    return 1 + sum(map(size, tree))


def legal(start, play):
    for i, move in enumerate(play):
        assert sum(map(size, move)) <= start + i
        assert all(not fits(earlier, move) for earlier in play[:i])


def first_example():
    three = (path(3), fork)
    four = (path(4), (fork,), ((), path(2)), ((), (), ()))
    assert len(set(four)) == 4 and all(size(x) == 4 for x in four)
    blockers = [pair + (x,) for pair in combinations_with_replacement(three, 2)
                for x in four if pair != (path(3), path(3)) or x != path(4)]
    prefix = [(path(3), path(4), path(4))] + blockers
    s = 11 + len(prefix)
    extras = list(combinations_with_replacement(three, 3))[1:]
    chain = [(path(3), path(3), path(j)) for j in range(20, 2, -1)]
    cheap = len(extras) + sum(sum(map(size, x)) < s for x in chain)
    assert (s, cheap, len(extras) + len(chain)) == (23, 17, 21)
    legal(11, prefix + extras + chain)
    print("Three at 11, next allowance 23, cheap count 17, continuation length 21.")


def obstruction(t, arms):
    c = t - 8
    base = 2 * arms + 3
    front = ((),) * (3 - arms)
    small = list(combinations_with_replacement((path(3), fork), arms))[1:]
    prefix = [front + x for x in small]
    if arms == 3:
        prefix.append((path(4),) * 3)
        front = (path(3),)

    def move(u, v):
        return front + (path(u + 3), path(v + 3))

    prefix += [move(0, c + 1), move(7, 7)]
    s = t + len(prefix)
    grid = [(u, v) for u in range(7) for v in range(u, c + 1)]
    for u, v in combinations_with_replacement(range(c + 3), 2):
        assert ((u, v) in grid) == (not any(fits(x, move(u, v)) for x in prefix))
    peak = move(6, c)
    assert sum(map(size, peak)) == s + 1 == base + c + 6
    assert all(fits(move(u, v), peak) for u, v in grid)
    ordered = sorted(grid, key=sum, reverse=True)
    assert ordered[0] == (6, c)
    rest = [move(*pair) for pair in ordered[1:]]
    legal(t, prefix + rest)
    assert len(rest) == 7 * c - 15 and (len(rest) + s) % 2 == 1


if __name__ == "__main__":
    first_example()
    for t, arms in product(range(18, 31), (2, 3)):
        obstruction(t, arms)
    print("Opposite parity after a legal prefix in both games for t = 18 through 30.")
