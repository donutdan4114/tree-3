"""Finite check of the proposed ten probes. No game optimization."""
from functools import lru_cache
from two_moves import layer, extensions


@lru_cache(None)
def size(tree):
    return 1 + sum(size(child) for child in tree)


def parent(tree):
    return (tree,)


def add_leaf(tree):
    return ((),) + tree


def elongate(tree):
    if not tree:
        return ((),)
    i = min(range(len(tree)), key=lambda j: size(tree[j]))
    return tuple(sorted(tree[:i] + (elongate(tree[i]),) + tree[i+1:]))


def menu(tree):
    if len(tree) > 1:
        return parent(tree), add_leaf(tree), elongate(tree)
    child, = tree
    third = elongate(child) if len(child) > 1 else parent(add_leaf(child[0]))
    return (add_leaf(tree), parent(parent(child)),
            parent(add_leaf(child)), parent(third))


def probes(shape):
    # Fix a smallest and a largest active arm.
    w, *rest, t = sorted(shape, key=size)
    if size(w) == size(t):
        return set()
    assert size(t) >= 4 and size(w) >= 3

    def make(u, v):
        return tuple(sorted((u, v, *rest)))

    tests = {make(w, parent(parent(t))), make(w, add_leaf(add_leaf(t)))}
    for u in (parent(w), add_leaf(w)):
        for v in menu(t):
            tests.add(make(u, v))
    assert len(tests) <= (8 if len(t) > 1 else 10)
    return tests


def check(arms, extra):
    lo, mid, hi = (layer(arms, extra+i) for i in range(3))
    first, second = extensions(lo, mid), extensions(mid, hi)
    at = {a:i for i, a in enumerate(hi)}
    pred = [0] * len(hi)
    for j, covers in enumerate(second):
        for k in covers:
            pred[k] |= 1 << j
    bans = [sum(1 << j for j in covers) for covers in first]
    above = [set().union(*(second[j] for j in covers)) for covers in first]
    total = tested = 0
    for z, candidate in enumerate(lo):
        test = {at[v] for v in probes(candidate)}
        if not test:
            continue
        assert test <= above[z]
        tested += 1
        for x, blocked in enumerate(above):
            if x == z:
                continue
            # Can a legal Y block every test that X did not block?
            ys = ((1 << len(mid)) - 1) ^ bans[x]
            for k in test - blocked:
                ys &= pred[k]
                if not ys:
                    break
            assert not ys, (arms, extra, z, x, ys)
            total += 1
    print(f"arms={arms} extra={extra} candidates={tested} distinct rivals checked={total}")


if __name__ == "__main__":
    for arms in (2, 3):
        for extra in range(1, 6):
            check(arms, extra)
