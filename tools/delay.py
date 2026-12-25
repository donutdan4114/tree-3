"""Check four layers of strict arms and the local consequences of Delay.md.

A tree is (number of tip children, sorted tuple of other children). At
high degree the first coordinate is kept compressed, including in matches.
"""
from functools import cache
from itertools import combinations_with_replacement


def node(tips, *children):
    return tips, tuple(sorted(children))


def degree(tree):
    return tree[0] + len(tree[1])


@cache
def size(tree):
    return 1 + tree[0] + sum(map(size, tree[1]))


@cache
def embed(tree, target):
    if size(tree) >= size(target):
        return tree == target
    # After matching nonleaf children, all spare children can receive tips.
    return ((degree(tree) <= degree(target) and inject(tree[1], target[1]))
            or any(embed(tree, c) for c in target[1]))


@cache
def inject(left, right):
    return not left or any(
        embed(left[0], u) and inject(left[1:], right[:i] + right[i+1:])
        for i, u in enumerate(right)
    )


@cache
def grow(tree, d):
    tips, children = tree
    choices = {node(0, tree)}
    if degree(tree) < d:
        choices.add(node(tips+1, *children))
    if tips:
        choices.add(node(tips-1, node(1), *children))
    for i, child in enumerate(children):
        for new in grow(child, d):
            choices.add(node(tips, *children[:i], new, *children[i+1:]))
    return choices


def check(b):
    d = b - 2
    y = node(d-1, node(1))
    spike = node(d-2, node(1), node(1))
    marker = node(d-1, node(3))

    def free(x):
        return not embed(spike, x) and not embed(marker, x)

    layer = {y}
    arms = set()
    totals, counts = [], []
    for k in range(1, 5):
        layer = set().union(*(grow(x, d) for x in layer))
        assert all(size(x) == b+k and embed(y, x) for x in layer)
        totals.append(len(layer))
        counts.append(sum(map(free, layer)))
        arms.update(layer)
    assert totals == [4, 12, 37, 108] and counts == [3, 7, 18, 46]
    remaining = [
        pair for pair in combinations_with_replacement(sorted(arms), 2)
        if sum(map(size, pair)) <= 2*b+5 and not inject((spike, spike), pair)
        and not inject((spike, marker), pair)
    ]
    wide = [p for p in remaining if all(not free(x) or size(x) >= b+4 for x in p)]
    third = [p for p in wide if sum(map(size, p)) <= 2*b+4]
    assert third == [(marker, marker)]
    fourth = [p for p in wide if not inject(third[0], p)]
    assert len(remaining) == 968 and len(wide) == 51
    assert set(fourth) == {tuple(sorted((spike, x))) for x in layer if free(x)}
    assert len(fourth) == 46
    assert all(not inject(x, z) for x in fourth for z in fourth if x != z)
    print(f"b={b}, free layers {counts}, third {len(third)}, fourth {len(fourth)}")


if __name__ == "__main__":
    for parameter in (7, 9, 12, 2**48):
        check(parameter)
