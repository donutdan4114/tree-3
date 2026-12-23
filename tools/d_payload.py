#!/usr/bin/env python3
"""Check the adjacent-level formulas in Payload.md by direct matching.

Use python3 -B tools/d_payload.py from the repository root.
"""
from collections import Counter
from functools import cache
from after_d import F, L, O, Z, blue, green, enumerate_trees, enters, size


@cache
def zeros(t):
    return int(t[0] == 0) + sum(zeros(c) for c in t[1:])


@cache
def convert(t):
    """From the chain version to the star version. Keep bare greens."""
    if t[0] == 0:
        return Z if t == Z else blue(green(*([O] * (size(t) - 2))))
    return green(*(convert(c) for c in t[1:]))


@cache
def orbit_counts(t):
    """Count vertex orbits by recursing once per distinct child type.

    Return bare chains of size >= 3, bare stars of size >= 3, and
    zeros carrying at least three greens. Stop at each zero.
    """
    if t[0] == 0:
        return 0, 0, int(size(t) >= 4)
    c = s = z = 0
    if size(t) >= 3 and not zeros(t):
        c = int(not enters(green(O, O), t))
        s = int(not enters(green(green(O)), t))
    for u in set(t[1:]):
        a, b, k = orbit_counts(u)
        c, s, z = c + a, s + b, z + k
    return c, s, z


def check_layer(lower, upper):
    left, right = Counter(), Counter()
    extras = []
    lost = gained = 0
    for t in upper:
        a = {x for x in lower if enters(x, t)}
        b = {x for x in lower if enters(convert(x), convert(t))}
        assert len(a) == len(b)
        assert all(zeros(x) + 1 == zeros(t) for x in a ^ b)
        n = orbit_counts(t)[2] if zeros(t) >= 2 else 0
        assert len(a - b) == len(b - a) == n
        left.update(a)
        right.update(b)
        lost += len(a - b)
        gained += len(b - a)
    for t in lower:
        c, s, _ = orbit_counts(t)
        assert left[t] - right[t] == c - s
        extras.append(c - s)
    assert sum(extras) == 0 and lost == gained
    print(size(lower[0]), len(lower), len(upper), sum(left.values()), lost,
          min(extras), max(extras), sum(v*v for v in left.values()),
          sum(v*v for v in right.values()))
    return len(lower) * len(upper)


def main():
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    ts = enumerate_trees(8, True)
    a = [t for t in ts if not enters(F, t)]
    b = [t for t in ts if not enters(L, t)]
    assert len(a) == len(b) and set(map(convert, a)) == set(b)
    assert all(size(t) == size(convert(t)) for t in a)
    layers = {n: [t for t in a if size(t) == n] for n in range(1, 9)}
    print("n |X| |Y| edges changed_each_way min_delta max_delta squares_chain squares_star")
    count = sum(check_layer(layers[n], layers[n+1]) for n in range(1, 8))
    print("Checked", count, "pairs in each of two models.")


if __name__ == "__main__":
    main()
