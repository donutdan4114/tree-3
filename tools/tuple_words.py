"""Independent finite checks for the word proposal in Decomposition.md."""
from functools import cache
from itertools import product


@cache
def candidates(m, budget):
    """All nonnegative vectors, including those below budget."""
    if not m:
        return ((),)
    return tuple((x,) + t for x in range(budget + 1)
                 for t in candidates(m - 1, budget - x))


def le(x, y):
    return all(a <= b for a, b in zip(x, y))


@cache
def exhaustive(m, budget, minima):
    """Every longest continuation, using only the definition of a legal move."""
    best = ((),)
    for x in candidates(m, budget):
        if any(le(y, x) for y in minima):
            continue
        # A previously forbidden cone disappears from the representation
        # only when the new forbidden cone contains it.
        new = tuple(sorted([y for y in minima if not le(x, y)] + [x]))
        tails = exhaustive(m, budget + 1, new)
        n = 1 + len(tails[0])
        if n >= len(best[0]):
            paths = tuple((x,) + tail for tail in tails)
            best = paths if n > len(best[0]) else best + paths
    return best


@cache
def proposal(m, d):
    if m == 1:
        return (tuple((x,) for x in reversed(range(d + 1))),)
    result = []
    for word in product(range(m), repeat=d):
        p = [word.count(i) for i in range(m)]
        paths = [(tuple(p),)]
        for i in word:
            p[i] -= 1
            budget = d + len(paths[0]) - sum(p)
            smaller = proposal(m - 1, budget)
            def place(t):
                padded = t[:i] + (0,) + t[i:]
                return tuple(a + b for a, b in zip(p, padded))
            paths = [prefix + tuple(map(place, tail))
                     for prefix in paths for tail in smaller]
        result.extend(paths)
    return tuple(result)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    for m, largest in [(1, 5), (2, 3), (3, 1), (4, 0)]:
        for d in range(largest + 1):
            actual = exhaustive(m, d, ())
            expect = proposal(m, d)
            assert len(set(expect)) == len(expect)
            assert set(actual) == set(expect)
            assert len({tuple(map(sum, path)) for path in actual}) == 1
            print(f"m={m}, d={d}: length {len(actual[0])}, {len(actual)} optima", flush=True)
            exhaustive.cache_clear()
