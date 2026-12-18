"""Recreate the vector diagram for spines.tex with ReportLab 4."""
from pathlib import Path
from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas

c = Canvas(str(Path(__file__).with_name("spine-figure.pdf")),
           pagesize=(472, 126), invariant=True)
c.setTitle("A body, an opening fork and a spine")
c.setAuthor("The tree-3 project")
navy, green, blue, gray = map(HexColor, ("#193145", "#005F56", "#244EC4", "#536779"))


def line(x, y, u, v):
    c.setStrokeColor(gray)
    c.setLineWidth(1.25)
    c.line(x, y, u, v)


def node(x, y, square=False):
    if square:
        c.setFillColor(blue)
        c.rect(x-3.6, y-3.6, 7.2, 7.2, fill=1, stroke=0)
    else:
        c.setFillColor(green)
        c.circle(x, y, 4, fill=1, stroke=0)


def text(x, y, s, size=10, face="Helvetica", ink=navy):
    c.setFillColor(ink)
    c.setFont(face, size)
    c.drawCentredString(x, y, s)


def body(x, y):
    for dx in [-24, 0, 24]:
        line(x, y, x + dx, y-19)
    line(x-24, y-19, x-24, y-38)
    node(x, y)
    node(x-24, y-19, True)
    node(x-24, y-38)
    node(x, y-19, True)
    text(x+29, y-25, "X", 12, "Times-Italic", green)


c.setFillColor(HexColor("#F2F6F6"))
c.roundRect(0, 0, 472, 126, 7, stroke=0, fill=1)
body(70, 90)
text(70, 15, "Body", 10, "Helvetica-Bold")
line(227, 107, 202, 86)
line(227, 107, 252, 86)
line(252, 86, 252, 67)
body(202, 86)
node(227, 107)
node(252, 86)
node(252, 67, True)
text(226, 15, "Opening fork", 10, "Helvetica-Bold")
line(390, 111, 390, 70)
for x in (353, 370):
    line(390, 111, x, 91)
    node(x, 91, True)
node(390, 111)
node(390, 91)
body(390, 70)
text(419, 106, "2 leaves", 8.5, ink=gray)
text(419, 87, "0 leaves", 8.5, ink=gray)
text(389, 15, "Spine with two rows", 10, "Helvetica-Bold")
c.showPage()
c.save()

# A worked example of the same body beneath two different counter vectors.
c = Canvas(str(Path(__file__).with_name("row-example.pdf")),
           pagesize=(472, 116), invariant=True)
c.setTitle("A decrease at the first row rules out a forward embedding")
c.setAuthor("The tree-3 project")
c.setFillColor(HexColor("#F2F6F6"))
c.roundRect(0, 0, 472, 116, 7, stroke=0, fill=1)


def example(x, first, second, label):
    line(x, 93, x, 44)
    for y, count in [(93, first), (68, second)]:
        for i in range(count):
            u = x-22-i*17
            line(x, y, u, y-14)
            node(u, y-14, True)
        node(x, y)
        text(x+29, y-3, str(count) + (" leaf" if count == 1 else " leaves"), 9, ink=gray)
    c.setStrokeColor(green)
    c.setFillColor(HexColor("#FFFFFF"))
    c.roundRect(x-17, 31, 34, 15, 3, fill=1, stroke=1)
    text(x, 35, "body", 9, ink=green)
    text(x, 10, label, 10, "Helvetica-Bold")


example(99, 2, 0, "Earlier tree   (2, 0)")
example(370, 1, 4, "Later tree   (1, 4)")
text(234, 77, "First row", 10, "Helvetica-Bold")
text(234, 60, "Two leaves cannot fit", 10, ink=gray)
text(234, 47, "into one position.", 10, ink=gray)
c.showPage()
c.save()
