"""Exhaustive check of the first three ranks of Three at small starts.

Run from the repository root with python3 -B tools/cross.py
Each tree is the sorted tuple of its child trees. Each shape is the
sorted tuple of its arms. No colours or plane order.
"""
from functools import lru_cache
from two_moves import prune, layer


@lru_cache(None)
def sz(t):
    return 1 + sum(map(sz, t))


@lru_cache(None)
def arm(t):
    # Insert a unary parent or a root leaf, or recurse below the root.
    out = {(t,), tuple(sorted(t + ((),)))}
    for i, c in enumerate(t):
        if i and c == t[i-1]:
            continue
        for u in arm(c):
            out.add(tuple(sorted(t[:i] + (u,) + t[i+1:])))
    return out


@lru_cache(30000)
def ext(A):
    return frozenset(tuple(sorted(A[:i] + (u,) + A[i+1:]))
                     for i, t in enumerate(A) if not i or t != A[i-1]
                     for u in arm(t))


def prev(A):
    return {tuple(sorted(A[:i] + (u,) + A[i+1:]))
            for i, t in enumerate(A) for u in prune(t) if sz(u) >= 3}


def spread(S, op=ext):
    return set().union(*(op(x) for x in S))


def star(n):
    return ((),) * (n-1)


def triple(*args):
    return tuple(sorted(args))


def desc(T):
    if not T:
        return '.'
    if not any(T):
        return 'S' + str(len(T)+1)
    if len(T) == 1:
        return 'U' + desc(T[0])
    return '(' + str(T.count(())) + '+' + ','.join(desc(k) for k in T if k) + ')'


def dn(Z):
    return ' '.join(map(desc, Z))


def bal(m):
    A, B = star(m), star(m+1)
    T = (A,)
    return triple(A, B, B), triple(T, T, T)


def winners(m):
    A, B = star(m), star(m+1)
    return {(triple(C, C, star(3*m-4)), (B,)*3, triple(A, star(m+2), star(m+2)))
            for C in (star(3), (star(2),))}


def losses(X, Y, Z):
    E = ext(X)
    F = spread(E) | ext(Y)
    assert Y not in E and Z not in F
    return len(E), len(F), len(spread(F) | ext(Z))


def scan(t):
    m, j = divmod(t, 3)
    assert j == 2 and m >= 4
    Xs = layer(3, t-9)
    Ys = layer(3, t-8)
    # Begin with an actual legal prefix as incumbent.
    best = sum(losses(*next(iter(winners(m)))))
    winner = set()
    for X in Xs:
        E = ext(X)
        F = spread(E)
        h = len(E) + len(F)
        G = set()
        for U in F:
            G.update(ext(U))
            if len(G) + h > best:
                break
        else:
            for Y in Ys:
                if Y in E:
                    continue
                H2 = F | ext(Y)
                s = len(E) + len(H2)
                if s + len(G) > best:
                    continue
                H3 = G.copy()
                for U in ext(Y):
                    H3.update(ext(U))
                    if s + len(H3) > best:
                        break
                else:
                    # Z outside the parents loses at least six shapes
                    # because cost t+2 forces at least two arm types.
                    K = s + len(H3)
                    pool = spread(H3, prev) if best-K < 6 else set(layer(3, t-7))
                    for Z in pool - H2:
                        q = K + len(ext(Z) - H3)
                        if q < best:
                            winner.clear()
                            best = q
                        if q == best:
                            winner.add((X, Y, Z))
    assert winner == winners(m) and best == 199
    print(t, len(Xs), len(Ys), best, len(winner))
    for X, Y, Z in sorted(winner):
        print(' | '.join(map(dn, (X, Y, Z))), losses(X, Y, Z))


if __name__ == '__main__':
    for t in (14, 17):
        scan(t)
