#!/usr/bin/env python3
"""Small finite checks for ResearchProfiles.md. Run with Python 3.10+.

Trees are tuples of canonically sorted children, so () is a leaf.
The capped scheduling search and the operator checks use independent
embedding tests and one-step growth/deletion rules, respectively.
"""
from collections import Counter
from functools import cache
from itertools import permutations, product
from math import factorial, prod


@cache
def trees(n):
    return tuple(forests(n - 1))


def forests(n):
    if n == 0:
        yield ()
        return
    for k in range(1, n + 1):
        for x in trees(k):
            for tail in forests(n - k):
                if not tail or tail[0] >= x:
                    yield (x, *tail)


@cache
def enters(s, t):
    """Meet embedding, with the root allowed to move."""
    if len(s) <= len(t):
        for targets in permutations(t, len(s)):
            if all(enters(x, y) for x, y in zip(s, targets)):
                return True
    return any(enters(s, c) for c in t)


def bits(mask):
    while mask:
        b = mask & -mask
        yield b
        mask ^= b


def name(t):
    return '(' + ''.join(map(name, t)) + ')'


def check_schedule():
    cap = 12
    leaf = ()
    first = (leaf, leaf, leaf)
    second = (((leaf, leaf),),)
    assert not enters(first, second)

    # Excluding the three-leaf star enforces binary branching.
    @cache
    def binary(t):
        return len(t) <= 2 and all(map(binary, t))

    eligible = [(n, t) for n in range(1, cap + 1) for t in trees(n)
                if binary(t) and not enters(second, t)]
    assert len(eligible) == 164
    affordable = [sum(1 << i for i, (k, _) in enumerate(eligible) if k <= j)
                  for j in range(cap + 1)]
    supers = {1 << i: sum(1 << j for j, (l, u) in enumerate(eligible)
                         if k <= l and enters(t, u))
              for i, (k, t) in enumerate(eligible)}

    def maximal(offered):
        # A larger affordable tree can be inserted before a nonmaximal move.
        return (b for b in bits(offered) if supers[b] & offered == b)

    @cache
    def score(turn, mask):
        if turn >= cap:
            return mask.bit_count()  # descending size plays the entire residue
        offered = mask & affordable[turn]
        if not offered:
            return 0
        return 1 + max(score(turn + 1, mask & ~supers[b])
                       for b in maximal(offered))

    six = affordable[6] ^ affordable[5]
    seven = affordable[7] ^ affordable[6]
    assert sum(maximal(affordable[6])) == six
    assert (six.bit_count(), seven.bit_count()) == (7, 11)
    values = sorted((name(t), (supers[1 << i] & seven).bit_count(),
                     3 + score(7, affordable[cap] & ~supers[1 << i]))
                    for i, (k, t) in enumerate(eligible) if k == 6)
    assert [(d, v) for _, d, v in values] == [
        (3, 43), (2, 74), (3, 67), (5, 47), (3, 75), (4, 39), (3, 75)]
    assert 2 + score(6, affordable[cap]) == 75
    print('Fixed opening', name(first), name(second))
    print('Next tree     Lost   Total')
    for tree, lost, total in values:
        print(f'{tree}  {lost:4}   {total:5}')


# Operator checks store the root colour explicitly, as (colour, children).
@cache
def paint(t):
    """All colourings satisfying the D restrictions, including pure 1s."""
    out = set()
    for family in product(*(paint(c) for c in t)):
        out.add((1, tuple(sorted(family))))
    if len(t) <= 1:
        out.add((0, tuple(map(plain, t))))
    return out


@cache
def plain(t):
    return (1, tuple(map(plain, t)))


@cache
def aut(t):
    _, children = t
    return prod(factorial(k) for k in Counter(children).values()) * prod(map(aut, children))


@cache
def grow(t):
    colour, children = t
    out = Counter([(1, (t,))])
    if colour == 1 or not children:
        out[colour, tuple(sorted((*children, (1, ()))))] += 1
    for i, x in enumerate(children):
        for y, w in grow(x).items():
            out[colour, tuple(sorted(children[:i] + (y,) + children[i+1:]))] += w
    return out


@cache
def prune(t):
    colour, children = t
    out = Counter()
    if colour == 1 and len(children) == 1:
        out[children[0]] += 1
    for i, x in enumerate(children):
        if x == (1, ()):
            out[colour, children[:i] + children[i+1:]] += 1
        for y, w in prune(x).items():
            out[colour, tuple(sorted(children[:i] + (y,) + children[i+1:]))] += w
    return out


def correction(t):
    colour, children = t
    if colour == 1:
        local = max(2 - len(children), 0)
    else:
        local = -len(children) - int(children == ((1, ()),))
    return local + sum(map(correction, children))


def test_identity(t, n):
    delta = Counter()
    for y, w in grow(t).items():
        assert w * aut(y) == prune(y)[t] * aut(t)
        for z, k in prune(y).items():
            delta[z] += w * k
    for y, w in prune(t).items():
        for z, k in grow(y).items():
            delta[z] -= w * k
    scalar = 2*n + correction(t)
    assert {z: v for z, v in delta.items() if v} == {t: scalar}
    return scalar


def check_operators():
    single = dual = 0
    for n in range(1, 12):
        for t in trees(n):
            assert test_identity(plain(t), n) >= 3*n + 1
            single += 1
            if n <= 7:
                for decorated in paint(t) - {plain(t)}:
                    assert test_identity(decorated, n) >= 2*n
                    dual += 1
    print('Commutator and adjoint verified on', single, 'one-colour trees and',
          dual, 'trees in D')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O to enable assertions')
    print('Shape counts', [len(trees(n)) for n in range(1, 13)])
    check_schedule()
    check_operators()
