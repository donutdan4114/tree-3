"""Check finite examples against a direct unordered tree embedding test."""
from itertools import product
from check_opening import embeds

B = (0, ())
G = (1, ())
long = (0, (G,))
guard = (1, (B,))


def green(*children):
    return (1, children)


def body(a, b, payload):
    return green(*(long,)*a, *(B,)*b, payload)


def spine(a, b, payload, counters):
    tree = body(a, b, payload)
    for n in reversed(counters):
        tree = green(*(B,)*n, tree)
    return tree


def check():
    if not __debug__:
        raise RuntimeError("run without -O so assertions are checked")
    payloads = (G, green(G), green(G, G), green(green(G)))
    cases = []
    forks = []
    for a, b, x in product(range(3), range(1, 3), payloads):
        forks.append(green(body(a, b, x), guard))
        for depth in range(3):
            for counts in product(range(3), repeat=depth):
                cases.append((spine(a, b, x, counts), a, b, x, counts))
    hits = 0
    for (s, a, b, x, u), (t, c, d, y, v) in product(cases, repeat=2):
        if not embeds(s, t):
            continue
        hits += 1
        assert a <= c and len(u) <= len(v)
        if len(u) == len(v):
            assert all(i <= j for i, j in zip(u, v))
            assert a + b <= c + d
            if (a, b) == (c, d):
                assert embeds(x, y)
    for s, (t, *_) in product(forks, cases):
        assert not embeds(s, t)
    print(f"Spine checks passed for {len(cases)**2:,} ordered pairs "
          f"({hits:,} embeddings) and {len(cases)*len(forks):,} fork exclusions.")


if __name__ == "__main__":
    check()
