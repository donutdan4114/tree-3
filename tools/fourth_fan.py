"""Test the one-arm assertion in Fourth.md, including its small exceptions."""
from functools import cache
from itertools import combinations

from two_moves import prune, shapes


@cache
def size(tree):
    return 1 + sum(map(size, tree))


def unary(tree):
    return (tree,)


def leaf(tree):
    return ((),) + tree


def third(tree):
    if len(tree) == 1:
        child, = tree
        if not child:
            return leaf(tree)
        if len(child) > 1:
            return unary(leaf(child))
        return unary(third(child))
    smallest, *others = sorted(tree, key=size)
    return tuple(sorted([unary(smallest)] + others))


def predecessors(tree, depth):
    seen = frontier = {tree}
    for _ in range(depth):
        frontier = set().union(*(prune(child) for child in frontier))
        seen = seen | frontier
    return seen


def failures(n):
    result = 0
    for tree in shapes(n):
        old = predecessors(tree, 2)
        extensions = (unary(tree), leaf(tree), third(tree))
        assert all(tree in prune(e) and size(e) == n + 1 for e in extensions)
        added = [predecessors(e, 3) - old for e in extensions]
        if any(a & b for a, b in combinations(added, 2)):
            result += 1
    return result


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    for n in range(5, 14):
        bad = failures(n)
        assert bad == {5: 3, 6: 1, 7: 3}.get(n, 0)
        print('size', n, 'trees', len(shapes(n)), 'failures', bad)
