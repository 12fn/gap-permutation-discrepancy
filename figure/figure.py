"""Figure 1: for N = 2, ..., 14 gaps, all values that r/(sigma N^(3/2)) can take. Black and white. Standard library only.
Writes range.svg (README) and range.tikz (paper). With the argument "check" it writes nothing and compares."""
import os
import sys
from math import sqrt

here = os.path.dirname(os.path.abspath(__file__))
W, H = 800, 360
c1, c2 = 1 / (3 * sqrt(2)), 4 / 9 * sqrt(2 / 3)
low = lambda n: (1 + 1 / n) * c1
high = lambda n: sqrt(n - 1) * (n + 1) / (3 * n ** 1.5)
assert max(high(n) for n in range(2, 1000)) == high(3) and abs(high(3) - c2) < 1e-15 and abs(low(2) - high(2)) < 1e-15
X = lambda n: 90 + 40 * (n - 2)
Y = lambda v: 300 - (v - 0.22) / 0.16 * 270
svg = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" font-family="Helvetica,Arial,sans-serif" fill="black">',
       "<title>The possible values of the ratio for 2 to 14 gaps</title>", f'<rect width="{W}" height="{H}" fill="white"/>']
tikz = ["% written by figure/figure.py", r"\begin{tikzpicture}[x=0.0185cm,y=-0.0185cm]"]


def line(x, y, a, b, width=0.8, dashed=False):
    svg.append(f'<path d="M{x:.1f},{y:.1f} L{a:.1f},{b:.1f}" stroke="black" stroke-width="{width}"' + (' stroke-dasharray="6 4"' if dashed else "") + "/>")
    tikz.append(rf"\draw[line width={width * 0.5:.2f}pt{',dashed' if dashed else ''}] ({x:.1f},{y:.1f}) -- ({a:.1f},{b:.1f});")


def text(x, y, s, tex, anchor="start"):
    svg.append(f'<text x="{x:.1f}" y="{y + 5:.1f}" font-size="15" text-anchor="{anchor}">{s}</text>')
    side = {"middle": "", "start": ",anchor=west", "end": ",anchor=east"}[anchor]
    tikz.append(rf"\node[inner sep=0pt,font=\small{side}] at ({x:.1f},{y:.1f}) {{{tex}}};")


line(60, Y(0.22), 600, Y(0.22))
line(60, Y(0.22), 60, Y(0.38))
for v in (0.25, 0.30, 0.35):
    line(55, Y(v), 60, Y(v))
    text(50, Y(v), f"{v:.2f}", f"${v:.2f}$", "end")
for v, s, tex in ((c1, "1/(3√2) = 0.2357…", r"$\frac1{3\sqrt2}=0.2357\ldots$"), (c2, "(4/9)√(2/3) = 0.3628…", r"$\frac49\sqrt{\frac23}=0.3628\ldots$")):
    line(60, Y(v), 600, Y(v), 1, True)
    text(608, Y(v), s, tex)
for n in range(2, 15):
    top, bottom = Y(high(n)), Y(low(n))
    if n == 2:                     # one value only
        line(X(n) - 9, top, X(n) + 9, top, 2.6)
    else:
        svg.append(f'<rect x="{X(n) - 8}" y="{top:.1f}" width="16" height="{bottom - top:.1f}" fill="#bbbbbb" stroke="black" stroke-width="1"/>')
        tikz.append(rf"\draw[line width=0.5pt,fill=black!27] ({X(n) - 8},{top:.1f}) rectangle ({X(n) + 8},{bottom:.1f});")
    text(X(n), 316, str(n), f"${n}$", "middle")
text(330, 343, "number N of gaps", r"number $N$ of gaps", "middle")
text(10, 14, "mean / (σ N^(3/2))", r"$\bar r_S/(\sigma_SN^{3/2})$")
svg.append("</svg>")
tikz.append(r"\end{tikzpicture}")
for name, lines in (("range.svg", svg), ("range.tikz", tikz)):
    path, new = os.path.join(here, name), "\n".join(lines) + "\n"
    if sys.argv[1:] == ["check"]:
        if not os.path.isfile(path) or open(path, encoding="utf-8").read() != new:
            sys.exit(f"figure: {name} is missing or differs")
    else:
        open(path, "w", encoding="utf-8").write(new)
print("figure: same files" if sys.argv[1:] == ["check"] else "figure: written")
