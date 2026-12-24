#!/usr/bin/env python3
"""Render the two possible openings as mathematical tree diagrams.

Run python3 -B tools/draw_eight.py > paper/eight.svg.
The data come from the same unordered trees as the finite experiments.
"""
from d_skeleton import node
from row_shift import B, F, G, L, OPENINGS, blue, direct, green, size

START = (node(2), blue(B), blue(G, G))
ROWS = tuple((*row, green(z, B, G, G)) for row, z in zip(OPENINGS, (L, F), strict=True))


def mark(c, x, y):
    if c == 0:
        return f'<rect x="{x-9}" y="{y-9}" width="18" height="18" rx="2" fill="#245fc4"/>'
    if c == 1:
        return f'<circle cx="{x}" cy="{y}" r="9.5" fill="#007b5a"/>'
    return f'<path d="M{x} {y-12}l12 12 -12 12 -12 -12Z" fill="#d5493d"/>'


def layout(tree, depth=0):
    """Order children by decreasing size and reserve one column per leaf."""
    children = sorted(tree[1], key=size, reverse=True)
    if not children:
        return [(tree[0], 0, depth)], [], 1
    points, edges, roots, width = [], [], [], 0
    for t in children:
        pts, seg, span = layout(t, depth+1)
        first = 1 + len(points)
        points.extend((c, x+width, y) for c, x, y in pts)
        edges.extend((a+first, b+first) for a, b in seg)
        edges.append((0, first))
        roots.append(points[first-1][1])
        width += span
    middle = (roots[0]+roots[-1])/2
    return [(tree[0], middle, depth), *points], edges, width


def draw(tree, x, y):
    pts, edges, span = layout(tree)
    g = [(col, round(x+35*(a-(span-1)/2)), y+31*b) for col, a, b in pts]
    assert len(pts) == size(tree) == len(edges)+1
    for a, b in edges:
        print(f'<path d="M{g[a][1]} {g[a][2]}L{g[b][1]} {g[b][2]}" stroke="#73869b" stroke-width="2.5"/>')
    for c, a, b in g:
        print(mark(c, a, b))


def text(x, y, label, style="label", anchor="middle"):
    print(f'<text class="{style}" x="{x}" y="{y}" text-anchor="{anchor}">{label}</text>')


def main():
    print("""<svg xmlns="http://www.w3.org/2000/svg" width="1100" height="700" viewBox="0 0 1100 700" role="img" aria-labelledby="title desc">
<title id="title">Two possible TREE(3) openings through turn eight</title>
<desc id="desc">The first three trees agree. The choice of a fork or a path on turn four fixes all four subsequent trees. Turn eight has a green root above the unused pattern, a blue leaf and two green leaves.</desc>
<style>
text{font-family:Helvetica,Arial,sans-serif;fill:#17334d}
.title{font-size:27px;font-weight:700}.label{font-size:20px;font-weight:600}
.small{font-size:18px;fill:#415b70}.focus{font-size:20px;font-weight:700;fill:#075846}
</style>
<rect width="1100" height="700" fill="#fff"/>
<rect x="20" y="74" width="1060" height="143" rx="12" fill="#f0f5fa"/>
<rect x="883" y="231" width="197" height="450" rx="12" fill="#e5f7f0"/>
<path d="M20 278H1080M20 480H1080M20 681H1080" fill="none" stroke="#c5d3df" stroke-width="1.5"/>""")
    text(36, 46, "Two possible openings for TREE(3)", "title", "start")
    for x, c, name in [(752, 2, "Red"), (851, 0, "Blue"), (954, 1, "Green")]:
        print(mark(c, x, 37))
        text(x+20, 43, name, "small", "start")
    text(43, 153, "Both rows", "label", "start")
    for i, tree in enumerate(START):
        x = 324 + 284*i
        text(x, 109, f"Turn {i+1}")
        draw(tree, x, 144)
    for i in range(5):
        text(214+192*i, 262, f"Turn {i+4}", "focus" if i == 4 else "label")
    for i, row in enumerate(ROWS):
        y = 311+200*i
        text(40, y+69, ("Fork", "Path")[i], "label", "start")
        for j, tree in enumerate(START+row):
            assert size(tree) == j+1 and not any(direct(t, tree) for t in (START+row)[:j])
        for j, tree in enumerate(row):
            draw(tree, 214+192*j, y)
    print("</svg>")


if __name__ == "__main__":
    main()
