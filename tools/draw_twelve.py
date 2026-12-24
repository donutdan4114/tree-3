#!/usr/bin/env python3
"""Print both optimal openings with a three-leaf star on turn twelve.

Run python3 -B tools/draw_twelve.py > paper/twelve.svg.
"""
from draw_eight import ROWS, START, draw, mark, text
from row_shift import F, G, L, direct, green, size


def main():
    print("""<svg xmlns="http://www.w3.org/2000/svg" width="1780" height="690" viewBox="0 0 1780 690" role="img" aria-labelledby="title desc">
<title id="title">The two optimal openings of TREE(3)</title>
<desc id="desc">The first three turns agree. Playing the fork on turn four gives two paths below a green root on turn nine. Playing the path gives two forks instead. On turn ten one copy remains beside five green leaves. On turn eleven the five leaves give way to two small paths and two leaves. Turn twelve adds a green star beside three leaves and the unchosen pattern. Both openings attain the maximum.</desc>
<style>
text{font-family:Helvetica,Arial,sans-serif;fill:#183650}
.title{font-size:28px;font-weight:700}.label{font-size:20px;font-weight:600}
.small{font-size:18px;fill:#3e566d}.focus{font-size:21px;font-weight:700;fill:#075846}
</style>
<rect width="1780" height="690" fill="white"/>
<rect x="16" y="72" width="1748" height="142" rx="14" fill="#eff4fa"/>
<rect x="1474" y="228" width="290" height="446" rx="14" fill="#dcf6ed"/>
<path d="M16 275H1764M16 475H1764" stroke="#bfd1df" stroke-width="1.5"/>""")
    text(32, 45, "The first twelve turns of a longest game", "title", "start")
    for x, colour, label in [(1398, 2, "Red"), (1508, 0, "Blue"), (1623, 1, "Green")]:
        print(mark(colour, x, 37))
        text(x+20, 43, label, "small", "start")
    text(36, 149, "Both rows", "label", "start")
    for turn, tree in enumerate(START, 1):
        x = 466 + 450*(turn-1)
        text(x, 105, f"Turn {turn}")
        draw(tree, x, 139)
    columns = (153, 292, 431, 574, 729, 908, 1124, 1354, 1619)
    for turn, x in enumerate(columns, 4):
        text(x, 258, f"Turn {turn}", "focus" if turn == 12 else "label")
    for y, label, row, z in zip((302, 502), ("Fork", "Path"), ROWS, (L, F), strict=True):
        text(32, y+69, label, "label", "start")
        full = START + row + (green(z, z), green(z, G, G, G, G, G),
                              green(z, green(G), green(G), G, G),
                              green(z, green(G, G, G), G, G, G))
        for j, tree in enumerate(full):
            assert size(tree) == j+1 and not any(direct(t, tree) for t in full[:j])
        for x, tree in zip(columns, full[3:], strict=True):
            draw(tree, x, y)
    print("</svg>")


if __name__ == "__main__":
    main()
