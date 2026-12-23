#!/usr/bin/env python3
"""Finite tests for ResearchPackages.md. Run with Python 3.10+.

A tree is a tuple (colour, *children) with canonically sorted children.
The embedding test recursively matches source children to distinct target
arms and permits the source root to move. These checks do not prove the
proposed transfers on arbitrary trees.
"""
from functools import cache, lru_cache


def green(*children):
    return (1, *sorted(children))


def blue(*children):
    return (0, *sorted(children))


ONE, ZERO = green(), blue()


def chain(n, tail=None):
    """Prepend n green nodes, or build a green chain of n vertices."""
    if tail is None:
        assert n > 0
        n, tail = n - 1, ONE
    for _ in range(n):
        tail = green(tail)
    return tail


@cache
def size(t):
    return 1 + sum(map(size, t[1:]))


def match_arms(src, dst):
    """Find a matching that covers src, using augmenting paths."""
    edges = [[j for j, b in enumerate(dst) if enters(a, b)] for a in src]
    owner = [-1] * len(dst)

    def augment(i, seen):
        for j in edges[i]:
            if j in seen:
                continue
            seen.add(j)
            if owner[j] == -1 or augment(owner[j], seen):
                owner[j] = i
                return True
        return False

    return all(augment(i, set()) for i in range(len(src)))


@lru_cache(maxsize=160_000)
def enters(src, dst):
    if size(src) >= size(dst):
        return src == dst
    if src[0] == dst[0] and len(src) <= len(dst):
        if match_arms(src[1:], dst[1:]):
            return True
    return any(enters(src, child) for child in dst[1:])


@cache
def has_zero(t):
    return enters(ZERO, t)


def mixed(t):
    return t[0] == 1 and has_zero(t)


def in_d(t):
    return has_zero(t) and not enters(blue(ZERO), t) and not enters(blue(ONE, ONE), t)


def e_trees(limit):
    """Generate stars and green-rooted trees over smaller shapes.

    The auxiliary list also includes pure green trees needed as branches.
    Indices are nondecreasing to enumerate forests up to permutation.
    """
    shapes = [ONE, ZERO]

    def forests(n, start=0):
        if n == 0:
            yield ()
            return
        for i in range(start, len(shapes)):
            t = shapes[i]
            if size(t) > n:
                break
            for tail in forests(n - size(t), i):
                yield (t, *tail)

    for n in range(2, limit + 1):
        batch = [blue(*([ZERO] * (n - 1)))]
        batch.extend(green(*f) for f in forests(n - 1))
        shapes.extend(batch)
    return [t for t in shapes if has_zero(t)]


def fork(sizes):
    return green(ONE, ONE, *(chain(k) for k in sizes))


def protect_leaves(t):
    """For the set-aside K1 trees with only terminal zeros."""
    if t == ONE:
        return green(ONE, ONE)
    if t == ZERO:
        return ZERO
    return green(*map(protect_leaves, t[1:]))


def comb(t):
    """K1 binary chain with a unique fork of degree at least three."""
    if t[0] == 0:
        return fork([size(t)])
    branches = [u for u in t[1:] if u[0]]
    sizes = [size(u) for u in t[1:] if not u[0]]
    if not branches:
        return green(ONE, fork(sizes))
    assert len(branches) == 1 and all(k == 1 for k in sizes)
    return green(chain(1 + len(sizes)), comb(branches[0]))


def fixed_height(t, h=3):
    assert h >= 0
    marker = green(ONE, ONE) if t[0] else chain(3)
    payload = green(chain(3 + 2 * h), *(fixed_height(u, h - 1) for u in t[1:]))
    return green(marker, payload)


def branch_record(t):
    """An L1 branch gives a count of green nodes plus a forest of stars."""
    if t[0] == 0:
        return green(t)
    branches = [u for u in t[1:] if u[0]]
    stars = [u for u in t[1:] if not u[0]]
    if not branches:
        return green(ONE, *stars)
    assert len(branches) == 1 and not stars
    return green(ONE, *branch_record(branches[0])[1:])


def encode(t, case, padding):
    def package(payload):
        nonlocal padding
        result = blue(chain(padding, payload))
        padding = 0  # Only the first package encountered receives padding.
        return result

    def j_case(tree):
        if tree[0] == 0:
            return package(fork([size(tree)]))
        if tree == ONE:
            return green(ONE, green(ONE, ONE))
        greens = [u for u in tree[1:] if u[0]]
        sizes = [size(u) for u in tree[1:] if not u[0]]
        children = list(map(j_case, greens))
        if sizes:
            children.append(package(fork(sizes)))
            if case == 'J2':
                extra = 1 if any(map(mixed, greens)) else 4 - len(children)
                assert extra > 0
                children.extend([ONE] * extra)
        return green(*children)

    def k2(tree):
        branches = [u for u in tree[1:] if has_zero(u)]
        side = [u for u in tree[1:] if not has_zero(u)]
        if len(branches) == 1 and mixed(branches[0]):
            assert all(u == ONE for u in side)
            return green(*side, k2(branches[0]))
        return package(fixed_height(tree))

    def l2(tree):
        if tree[0] == 0:
            return package(fork([size(tree)]))
        branches = [u for u in tree[1:] if mixed(u)]
        side = [u for u in tree[1:] if not has_zero(u)]
        sizes = [size(u) for u in tree[1:] if not u[0]]
        if branches:
            assert len(branches) == 1 and not side
            continuation = l2(branches[0])
            if sizes:
                return green(continuation, package(fork(sizes)))
            return green(continuation)
        assert sizes
        return green(*side, ONE, ZERO, package(fork(sizes)))

    if case in ('J1', 'J2'):
        return j_case(t)
    if case == 'K1':
        if mixed(t) and not enters(blue(ZERO), t):
            return green(*protect_leaves(t)[1:], *([ONE] * padding))
        return package(comb(t))
    if case == 'K2':
        return k2(t)
    if case == 'L1':
        if t[0] == 0:
            return package(fixed_height(green(branch_record(t))))
        records = green(*(branch_record(u) for u in t[1:] if has_zero(u)))
        side = [u for u in t[1:] if not has_zero(u)]
        return green(*side, package(fixed_height(records)))
    if case == 'L2':
        return l2(t)
    raise ValueError(case)


def cases():
    """Missing E pattern, preliminary D list and two-fork family size offset."""
    g, z, o, v = green, ZERO, ONE, blue(ONE)
    r = blue(g(o, g(o, o)))
    unique = [
        g(z, z, z), g(v, v), chain(3, g(z, z)), chain(2, g(z, z, g(o))),
        *(chain(2, g(z, z, *([o] * j))) for j in range(3, -1, -1)),
        *(g(g(z, z, *([o] * j))) for j in range(8, 0, -1)),
    ]
    return {
        'J1': (g(z, z, o), [
            g(z, z, z), g(z, z, g(o)), g(v, v, o),
            *(g(z, v, *([o] * j)) for j in (3, 2, 1)), g(z, z, o),
        ], 3),
        'J2': (g(z, o, o), [
            g(z, z, z), g(z, z, g(o)), g(z, z, o, o, o), g(z, z, o, o),
            g(z, r), g(g(r)), g(r),
        ], 3),
        'K1': (g(blue(z), o), [
            g(blue(g(o))), chain(3, v), g(g(v, g(o))),
            *(g(g(v, *([o] * j))) for j in range(3, -1, -1)),
            *(g(v, *([o] * j)) for j in range(8, -1, -1)),
        ], 5),
        'K2': (g(z, g(o)), unique, 5),
        'L1': (g(g(z, o)), unique, 5),
        'L2': (g(o, g(z)), [
            g(z, z, z), g(g(z), g(z)), g(g(z, g(z), o)),
            g(z, g(z), g(o)), g(z, g(z), o, o), g(z, g(z), o),
        ], 3),
    }


def check_schedule(start, q):
    """Verify sizes and lexicographic descent, returning the next free turn."""
    m = 1 if q == 3 else 10
    turn, prev = start, None
    for a in (3, 2, 1):
        top = min((turn - q - a) // 2, turn - q - a - m)
        for b in range(top, 0, -1):
            s = turn
            for c in range(s - q - a - b, max(b, m) - 1, -1):
                assert q + a + b + c <= turn
                assert prev is None or prev > (a, b, c)
                prev = (a, b, c)
                turn += 1
            assert turn == 2 * s - q - a - b - max(b, m) + 1
            if turn >= 383:
                return turn
    raise AssertionError('insufficient preliminary budget')


def check_case(trees, case, pattern, prelude, q):
    for i, t in enumerate(prelude):
        assert size(t) <= 4 + i and in_d(t)
        assert enters(green(ZERO), t)
        assert all(not enters(t, u) for u in prelude[i + 1:])
    turn = check_schedule(4 + len(prelude), q)
    if q == 3:
        minimum = blue(green(ONE, green(ONE, ONE)))
    else:
        minimum = blue(green(ONE, ONE, green(ONE, ONE, chain(10))))
    tests = []
    for t in trees:
        if enters(pattern, t):
            continue
        for padding in (0, 2):
            code = encode(t, case, padding)
            assert in_d(code) and size(code) <= 64 * size(t) + padding
            assert not any(enters(p, code) for p in prelude)
            assert not enters(minimum, code)
            if padding:
                assert size(code) == size(tests[-1][1]) + padding
            tests.append((t, code))
    for x, a in tests:
        for y, b in tests:
            if not enters(x, y):
                assert not enters(a, b), (case, x, y, a, b)
    print(case, len(tests) // 2, 'trees,', len(tests)**2, 'pairs, next turn', turn)
    return len(tests)**2


def main():
    if not __debug__:
        raise SystemExit('Run without -O so that the assertions are enabled.')
    trees = e_trees(6)
    assert len(trees) == len(set(trees)) == 208
    assert all(not enters(blue(ONE), t) and not enters(blue(blue(ZERO)), t)
               for t in trees)
    total = sum(check_case(trees, case, *data) for case, data in cases().items())
    assert total == 579_620
    print(len(trees), 'E trees through size 6,', total, 'ordered pairs passed')


if __name__ == '__main__':
    main()
