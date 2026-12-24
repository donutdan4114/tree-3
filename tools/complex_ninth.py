#!/usr/bin/env python3
"""Two finite tests on the complex marked game after turn eight.

Run python3 -B tools/complex_ninth.py from the repository root.
Python 3.10 or newer is needed. Each colour-preserving meet tree is
represented up to isomorphism by its colour and sorted tuple of children.

Use F and L for the fourth moves. In each row let z denote the unused
four-vertex tag. Here a complex move is G(z,...) with at least TWO
other children after removing one copy of z. A second copy counts as
one of these children. Everything must avoid the actual opening.

Let A be the pure three-vertex shape under the fourth move. It does not
enter z. Starting with P = G(z,A,G), take every complex tree through
size nine, and all of size ten not containing P. The selected set is a
down-set within the complex game. It can be played from turn nine.
Replacing each copy of z by the other row's tag produces a down-set
that cannot be played from turn nine in ANY order. The reason is that
every affordable first move would forbid a selected size-ten move.

A separate test considers arbitrary fixed substitutions between entire
complex pools through size ten at starting allowance ten, following
row_shift.py. Neither test compares optimal lengths. No exchange that
puts all complex moves first is assumed or proved.
"""
from d_skeleton import forests, node
from row_shift import B, F, G, L, OPENINGS, blue, direct, green, ideal, size, test


def opening(row, z):
    assert {row[0], z} == {F, L}
    return (node(2), blue(B), blue(G, G), *row, green(z, B, G, G))


def pool(prefix, z):
    # The green root and z cost five vertices. The other children are
    # unordered and must themselves avoid the two blue-root prohibitions.
    candidates = {green(z, *xs) for n in range(2, 6) for xs in forests(n)
                  if len(xs) >= 2}
    result = frozenset(t for t in candidates if ideal(t).isdisjoint(prefix))
    assert all(direct(a, t) == (a in ideal(t)) for t in candidates for a in prefix)
    assert all(direct(a, t) == (a in ideal(t)) for a in result for t in result)
    assert len(result) == 59 and sum(size(t) <= 9 for t in result) == 21
    return result


def replace_tag(t, old, new):
    if t == old:
        return new
    colour, children = t
    return node(colour, *(replace_tag(x, old, new) for x in children))


def check_downset(chosen, pool):
    assert chosen <= pool
    assert all(ideal(t).intersection(pool) <= chosen for t in chosen)


def ready(chosen):
    # A necessary condition on the first move. With these two size
    # bands it is also sufficient by playing the rest in decreasing size.
    return {x for x in chosen if size(x) <= 9 and
            all(x == y or not direct(x, y) for y in chosen)}


def verify_source(prefix, first, chosen):
    rest = sorted(chosen - {first}, key=lambda t: (-size(t), t))
    play = (*prefix, first, *rest)
    assert len(prefix) == 8 and len(play) == 8 + len(chosen)
    for i, t in enumerate(play):
        assert size(t) <= i + 1
        assert not any(direct(a, t) for a in play[:i])


def check(name, z, other, prefix, old_pool, new_pool, expected):
    def change(t):
        return replace_tag(t, z, other)

    assert {change(t) for t in old_pool} == new_pool
    assert all(size(change(t)) == size(t) for t in old_pool)
    a, = other[1]
    assert not direct(a, z) and direct(a, other)
    first = green(z, a, G)
    assert first in old_pool and size(first) == 9
    chosen = {t for t in old_pool if size(t) <= 9 or not direct(first, t)}
    assert len(chosen) == 21 + expected
    check_downset(chosen, old_pool)
    assert ready(chosen) == {first}
    verify_source(prefix, first, chosen)

    changed = {change(t) for t in chosen}
    assert len(changed) == len(chosen)
    check_downset(changed, new_pool)
    assert not ready(changed)
    # Give a strictly larger witness against every affordable first choice.
    assert all(any(size(y) == 10 and direct(x, y) for y in changed)
               for x in changed if size(x) <= 9)
    # In particular, the new copy of P can now enter the selected twin.
    twin = green(z, z, G)
    assert twin in chosen and not direct(first, twin)
    assert direct(change(first), change(twin))
    print(f"Row {name}  21 through size nine plus {expected} of size ten")
    print(f"  Verified {len(chosen)} moves after the opening, one legal first choice.")
    print("  After changing tags, every first choice blocks a size-ten move.")


def main():
    tags = (L, F)
    prefixes = tuple(opening(row, z) for row, z in zip(OPENINGS, tags, strict=True))
    pools = tuple(pool(pre, z) for pre, z in zip(prefixes, tags, strict=True))
    for i, name in enumerate(("F", "L")):
        check(name, tags[i], tags[1-i], prefixes[i], pools[i], pools[1-i], (28, 26)[i])
    print("Separate fixed-substitution test at starting allowance ten")
    test(pools, 10, 10, [(12, 7, 8), (14, 6, 5)])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    main()
