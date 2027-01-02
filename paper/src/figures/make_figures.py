# -*- coding: utf-8 -*-
"""Draw the five schematic figures of the paper.

Usage:
    python make_figures.py [--out DIR] [--font-dir DIR]

--out       folder for the PDF files (default: the folder of this file, where they replace the published ones)
--font-dir  folder with the CMU Serif fonts cmunrm.otf, cmunti.otf, cmunbx.otf and cmunbi.otf
            (package cm-unicode of TeX Live). The published figures use these fonts.
            Without this option the figures are drawn in DejaVu Serif, which comes with
            matplotlib; its letters are wider, so a few labels touch the frames around them.

Requirements: Python 3.9 or later and matplotlib (the published figures: matplotlib 3.11.2).
The program takes a few seconds. All coordinates are in inches of the final size.
"""
import argparse
import pathlib
import textwrap

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib import font_manager as fm
from matplotlib.patches import Circle, FancyArrowPatch, FancyBboxPatch, Rectangle
from matplotlib.path import Path

HERE = pathlib.Path(__file__).resolve().parent

# ---------------------------------------------------------------- fonts
def set_fonts(font_dir):
    """Use CMU Serif from font_dir, or DejaVu Serif if no folder is given."""
    name, math = "DejaVu Serif", "dejavuserif"
    if font_dir is not None:
        for f in ("cmunrm", "cmunti", "cmunbx", "cmunbi"):
            fm.fontManager.addfont(str(font_dir / (f + ".otf")))
        name, math = "CMU Serif", "cm"
    plt.rcParams.update(
        {
            "font.family": name,
            "mathtext.fontset": math,
            "pdf.fonttype": 42,
            "axes.unicode_minus": False,
        }
    )


# text width of the paper: a4paper, margin 25 mm -> 160 mm
TW = 160 / 25.4
FS = 9.0      # main text
FS_S = 8.0    # secondary labels
BLK = "#111111"
GRY = "#8c8c8c"
LGR = "#c9c9c9"
ACC = "#b3341d"
ACC_L = "#e8b4a8"
THIN = 0.6
LW = 0.8

NAMES = {
    1: "map",
    2: "grid",
    3: "ensembles",
    4: "substitution",
    5: "homomorphism",
}


# ---------------------------------------------------------------- helpers
def new_fig(w, h):
    fig = plt.figure(figsize=(w, h))
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, w)
    ax.set_ylim(0, h)
    ax.axis("off")
    return fig, ax


def txt(ax, x, y, s, size=FS, ha="center", va="center", color=BLK, z=6, **kw):
    kw.setdefault("linespacing", 1.2)
    return ax.text(x, y, s, fontsize=size, ha=ha, va=va, color=color, zorder=z, **kw)


def box(ax, x, y, w, h, fc="white", ec=BLK, lw=LW, ls="-", r=0.05, z=2):
    p = FancyBboxPatch(
        (x, y), w, h, boxstyle=f"round,pad=0,rounding_size={r}",
        fc=fc, ec=ec, lw=lw, ls=ls, zorder=z,
    )
    ax.add_patch(p)
    return p


def arr(ax, p, q, color=BLK, lw=LW, ls="-", head="-|>", ms=7, rad=0.0, z=3,
        sa=0, sb=0):
    a = FancyArrowPatch(
        p, q, arrowstyle=head, mutation_scale=ms, color=color, lw=lw, ls=ls,
        shrinkA=sa, shrinkB=sb, connectionstyle=f"arc3,rad={rad}", zorder=z,
    )
    ax.add_patch(a)
    return a


def line(ax, pts, color=BLK, lw=LW, ls="-", z=2):
    xs = [p[0] for p in pts]
    ys = [p[1] for p in pts]
    ax.plot(xs, ys, color=color, lw=lw, ls=ls, zorder=z, solid_capstyle="butt")


def elbow(ax, pts, color=BLK, lw=LW, ls="-", ms=7, z=3):
    """Polyline whose last segment ends with an arrow head."""
    if len(pts) > 2:
        line(ax, pts[:-1], color=color, lw=lw, ls=ls, z=z)
    arr(ax, pts[-2], pts[-1], color=color, lw=lw, ls=ls, ms=ms, z=z)


def dot(ax, x, y, r=0.04, fc=BLK, ec=None, z=5):
    ax.add_patch(Circle((x, y), r, fc=fc, ec=ec or fc, lw=0.5, zorder=z))


def vdots(ax, x, y, color=GRY):
    for d in (-0.07, 0.0, 0.07):
        dot(ax, x, y + d, r=0.02, fc=color)


def wrap(s, n):
    return "\n".join(textwrap.wrap(s, n))


def check(fig, ax, name):
    """Report overlapping text boxes and text outside the canvas."""
    fig.canvas.draw()
    rend = fig.canvas.get_renderer()
    items = []
    for t in ax.texts:
        if not t.get_text().strip():
            continue
        bb = t.get_window_extent(rend)
        items.append((t.get_text().replace("\n", " ")[:40], bb))
    W, H = fig.canvas.get_width_height()
    probs = []
    for i, (a, ba) in enumerate(items):
        if ba.x0 < -1 or ba.y0 < -1 or ba.x1 > W + 1 or ba.y1 > H + 1:
            probs.append(f"  OUT   {a!r}")
        for b, bb in items[i + 1:]:
            if ba.overlaps(bb):
                ox = min(ba.x1, bb.x1) - max(ba.x0, bb.x0)
                oy = min(ba.y1, bb.y1) - max(ba.y0, bb.y0)
                if ox > 1.5 and oy > 1.5:
                    probs.append(f"  OVER  {a!r} <-> {b!r}")
    print(name, "OK" if not probs else "")
    for p in probs:
        print(p)


# ---------------------------------------------------------------- figure 1
def fig1():
    W, H = TW, 4.55
    fig, ax = new_fig(W, H)

    def chap(x, y, w, h, num, title, tag=None, n=26):
        box(ax, x, y, w, h)
        ax.add_patch(Circle((x + 0.17, y + h), 0.11, fc="white", ec=BLK, lw=LW, zorder=4))
        txt(ax, x + 0.17, y + h, str(num), size=FS_S, z=7)
        k = tag.count("\n") + 1 if tag else 0
        cy = y + h / 2 + (0.03 + 0.08 * k if tag else 0) - 0.03
        txt(ax, x + w / 2, cy, wrap(title, n), size=FS)
        if tag:
            txt(ax, x + w / 2, y + 0.1 + 0.08 * k, tag, size=FS_S, color=ACC, style="italic")

    T = {
        1: "Mathematical Model of the Abstract Causal Transformer",
        2: "Mathematical Theory of Language: Semantic Patterns, Their Organization, and the Probabilistic Law",
        3: "Invariant Structure of Intermediate Representations of a Causal Transformer",
        4: "Laws of Operation of the Invariant Structures of an Abstract Causal Transformer",
        5: "The Trained Transformer",
        6: "Formation and Reuse of Semantic Units",
        7: "The Invariant Nature of Semantic Units",
        8: "Homomorphism of Linguistic and Internal Semantic Structures",
    }
    tag = {
        3: "classification of invariants\nby symmetries of the computation",
        4: "classification of invariants\nby accessibility to operators",
        7: "classification of\nsemantic invariants",
        8: "language → semantic units →\ninvariants of representations",
    }
    ty, th = 3.22, 1.2
    tw = 1.95
    gap = (W - 0.04 - 3 * tw) / 2
    tx = [0.02 + k * (tw + gap) for k in range(3)]
    for k, c in enumerate((1, 3, 4)):
        chap(tx[k], ty, tw, th, c, T[c], tag.get(c), n=28)
    for k in range(2):
        arr(ax, (tx[k] + tw, ty + th / 2), (tx[k + 1], ty + th / 2))

    my, mh = 1.62, 1.25
    mg = 0.2
    mws = [1.0, 1.5, 1.5, W - 0.04 - 3 * mg - 1.0 - 2 * 1.5]
    mx, acc = [], 0.02
    for w_ in mws:
        mx.append(acc)
        acc += w_ + mg
    for k, c in enumerate((5, 6, 7, 8)):
        chap(mx[k], my, mws[k], mh, c, T[c], tag.get(c), n=(14, 20, 20, 19)[k])
    for k in range(3):
        arr(ax, (mx[k] + mws[k], my + mh / 2), (mx[k + 1], my + mh / 2))
    # 4 -> 5 elbow
    yg = (ty + my + mh) / 2
    elbow(ax, [(tx[2] + 0.5, ty), (tx[2] + 0.5, yg), (mx[0] + mws[0] / 2, yg), (mx[0] + mws[0] / 2, my + mh)])
    # dashed 4 -> 8 comparison
    xd = 5.4
    arr(ax, (xd, ty), (xd, my + mh), color=GRY, ls=(0, (3, 2)), lw=LW)
    txt(ax, xd + 0.07, yg, "matching\nof algebras", size=FS_S,
        ha="left", color=BLK)

    # chapter 2 bar
    by, bh = 0.1, 0.8
    chap(0.02, by, W - 0.04, bh, 2, T[2], tag.get(2), n=78)
    # shift title up a bit within the bar for the tag
    for x, lab, lx, ha in (
        (mx[0] + mws[0] / 2, "language law", None, "left"),
        (mx[2] + 0.3, "semantic unit", None, "left"),
        (mx[3] + 0.3, "semantic algebra", None, "left"),
    ):
        arr(ax, (x, by + bh), (x, my), lw=LW)
        txt(ax, x + 0.07, (by + bh + my) / 2, lab, size=FS_S, ha="left")
    # arrow tail from ch.2 to 5,7,8 is drawn bottom->top: reverse direction
    check(fig, ax, "fig1")
    return fig


# ---------------------------------------------------------------- figure 2
def fig2():
    W, H = TW, 3.95
    fig, ax = new_fig(W, H)
    xs = [0.85 + 0.7 * k for k in range(5)]
    ys = {-1: 0.95, 0: 1.95, 1: 2.95}      # rows: stage l-1, l, l+1
    R = 0.1

    # causal edges (light gray): from position j <= i of row r to position i of row r+1
    for r in (-1, 0):
        for i in range(5):
            for j in range(i + 1):
                line(ax, [(xs[j], ys[r]), (xs[i], ys[r + 1])], color=LGR, lw=0.5, z=1)
    # forbidden edge j > i
    line(ax, [(xs[3], ys[0]), (xs[2], ys[1])], color=GRY, lw=0.6, ls=(0, (2, 2)), z=1)
    mx_, my_ = (xs[3] + xs[2]) / 2, (ys[0] + ys[1]) / 2
    txt(ax, mx_ + 0.02, my_, "×", size=10, color=GRY, z=7)
    # highlighted causal cone of node (l+1, 3)
    for j in range(3):
        arr(ax, (xs[j], ys[0]), (xs[2], ys[1]), color=ACC, lw=1.2, ms=6, sb=R * 72, sa=R * 72, z=3)
        for k in range(j + 1):
            arr(ax, (xs[k], ys[-1]), (xs[j], ys[0]), color=ACC, lw=0.7, ms=5, sb=R * 72, sa=R * 72, z=3)

    # skip connections crossing the cut: bypass branch (curve) and cache (straight)
    x5, y0, y1, ym = xs[4], ys[-1], ys[1], ys[0]
    cx = x5 + 0.72
    path = Path([(x5, y0), (cx, ym), (x5, y1)],
                [Path.MOVETO, Path.CURVE3, Path.CURVE3])
    ax.add_patch(FancyArrowPatch(path=path, arrowstyle="-|>", mutation_scale=6, fc=BLK, ec=BLK, lw=LW,
                                 ls=(0, (3, 2)), zorder=2, shrinkA=0, shrinkB=R * 72))
    bx = 0.5 * x5 + 0.5 * cx
    ax.add_patch(Rectangle((bx - 0.06, ym - 0.06), 0.12, 0.12, fc=BLK, ec=BLK, zorder=5))
    # cache: from position 1 at stage l-1 to position 4 at stage l+1
    p0, p1 = (xs[0] + 0.05, ys[-1] + 0.08), (xs[3] - 0.05, ys[1] - 0.08)
    line(ax, [p0, p1], color=BLK, lw=LW, ls=(0, (1.5, 1.5)), z=2)
    arr(ax, (p1[0] - 0.12, p1[1] - 0.1), p1, lw=LW, ms=6)
    qx = (p0[0] + p1[0]) / 2
    ax.add_patch(Rectangle((qx - 0.06, ym - 0.06), 0.12, 0.12, fc="white", ec=BLK, lw=LW, zorder=5))
    # the cut: dashed band through row l
    ax.add_patch(FancyBboxPatch((xs[0] - 0.4, ys[0] - 0.27), cx - xs[0] + 0.55, 0.54,
                                boxstyle="round,pad=0,rounding_size=0.12",
                                fc="none", ec=ACC, lw=1.2, ls=(0, (4, 2)), zorder=6))
    # nodes
    for r in (-1, 0, 1):
        for i in range(5):
            hl = (r == 1 and i == 2)
            ax.add_patch(Circle((xs[i], ys[r]), R, fc=ACC_L if hl else "white", ec=BLK, lw=LW, zorder=4))
    # row dots (continuation)
    for i in range(5):
        vdots(ax, xs[i], 0.5)
        vdots(ax, xs[i], 3.3)
    # row labels
    for r, lab in ((-1, r"$\ell-1$"), (0, r"$\ell$"), (1, r"$\ell+1$")):
        txt(ax, 0.2, ys[r], lab, ha="center")
    txt(ax, 0.2, 3.7, "step", size=FS_S, color=GRY)
    # position numbers
    for i in range(5):
        txt(ax, xs[i], 3.62, str(i + 1) if i < 4 else "5", size=FS_S, color=BLK)
    txt(ax, (xs[0] + xs[4]) / 2, 3.83, r"position $i$ in a text of length $n$ (here $n=5$)", size=FS_S)
    # node labels
    txt(ax, xs[2] + 0.2, ys[1] + 0.2, r"$x_{\ell+1,3}$", size=FS_S, ha="left")
    txt(ax, xs[1] - 0.2, ys[0] - 0.2, r"$x_{\ell,2}$", size=FS_S, ha="right", z=7)

    # right annotations
    xr = 4.65
    txt(ax, xr, 2.5, r"$x_{\ell+1}=F_{\ell,n}(x_\ell;\theta)$" + "\n" + r"one $\theta$ for all positions",
        size=FS_S, ha="left")
    txt(ax, xr, 2.08, "complete live boundary:", size=FS_S, ha="left", color=ACC)
    txt(ax, xr, 1.82, r"$x_\ell\in X_{\ell,n}=\prod_{i=1}^{n}E_{\ell,i,n}$", size=FS_S, ha="left", color=ACC)
    ly = 1.28
    ax.add_patch(Circle((xr + 0.06, ly), 0.06, fc="white", ec=BLK, lw=LW, zorder=4))
    txt(ax, xr + 0.2, ly, r"$x_{\ell,i}\in E_{\ell,i,n}$:" + "\nlive arguments of\nposition $i$",
        size=FS_S, ha="left")
    ax.add_patch(Rectangle((xr, 0.85), 0.11, 0.11, fc=BLK, ec=BLK, zorder=4))
    txt(ax, xr + 0.2, 0.905, "bypass branch", size=FS_S, ha="left")
    ax.add_patch(Rectangle((xr, 0.65), 0.11, 0.11, fc="white", ec=BLK, lw=LW, zorder=4))
    txt(ax, xr + 0.2, 0.705, "cache (stored value)", size=FS_S, ha="left")
    txt(ax, xr, 0.47, "both belong to the\ncomplete state",
        size=FS_S, ha="left")
    txt(ax, xr, 0.15, r"$\mathcal{J}_{\ell,n}(i)\subseteq\{1,\ldots,i\}$:" + "\nno edges from positions $j>i$",
        size=FS_S, ha="left", va="center")
    check(fig, ax, "fig2")
    return fig


# ---------------------------------------------------------------- figure 3
def fig3():
    W, H = TW, 3.55
    fig, ax = new_fig(W, H)

    # ---- left: ensemble of interpretations
    pi = [0.4, 0.3, 0.2, 0.1]
    lam = [0.1, 0.8, 0.5, 0.0]
    new = [p * l for p, l in zip(pi, lam)]
    z = sum(new)
    new = [v / z for v in new]
    scale = 1.25
    bx0, bdx, bw = 1.0, 0.5, 0.3
    yb1, yb2 = 2.3, 0.62
    txt(ax, 1.35, 3.3, "language: ensemble of interpretations", size=FS)
    for k in range(4):
        x = bx0 + k * bdx
        ax.add_patch(Rectangle((x - bw / 2, yb1), bw, pi[k] * scale, fc=LGR, ec=BLK, lw=LW, zorder=3))
        txt(ax, x, yb1 + pi[k] * scale + 0.11, f"{pi[k]:.2f}", size=FS_S)
        txt(ax, x, yb1 - 0.13, rf"$s_{k + 1}$", size=FS)
        if lam[k] > 0:
            top = yb2 + new[k] * scale + 0.24
            arr(ax, (x, yb1 - 0.28), (x, top), lw=0.4 + 2.2 * lam[k], ms=6 + 3 * lam[k],
                color=BLK if k != 1 else ACC)
            ax.add_patch(Rectangle((x - bw / 2, yb2), bw, new[k] * scale,
                                   fc=ACC_L if k == 1 else LGR, ec=BLK, lw=LW, zorder=3))
            txt(ax, x, yb2 + new[k] * scale + 0.11, f"{new[k]:.2f}", size=FS_S)
        else:
            arr(ax, (x, yb1 - 0.28), (x, yb2 + 0.4), lw=0.5, ms=5, color=GRY, ls=(0, (2, 2)))
            ax.add_patch(Rectangle((x - bw / 2, yb2), bw, 0.0, fc="none", ec=GRY, lw=LW, zorder=3))
            txt(ax, x, yb2 + 0.14, "×", size=11, color=GRY)
        txt(ax, x, yb2 - 0.13, rf"$s_{k + 1}$", size=FS)
    txt(ax, 0.05, yb1 + 0.4, "masses $\\pi$ of\ninterpretations\nof the beginning",
        size=FS_S, ha="left")
    txt(ax, 0.05, 1.82, "continuation $x$,\nkernel $K$",
        size=FS_S, ha="left", color=ACC)
    txt(ax, 0.05, yb2 + 0.38, "after the\ncontinuation", size=FS_S, ha="left")
    txt(ax, 1.4, 0.17, r"$\Phi_K(\pi)=\pi K/(\pi K\mathbf{1})$", size=FS)
    txt(ax, 2.44, 1.3, "dropped", size=FS_S, color=GRY, ha="right")
    # ---- right: functional ensemble
    ax_x = 4.1
    txt(ax, 5.1, 3.3, "network: functional ensemble", size=FS)
    yA = [2.85, 2.4, 1.65, 1.2]
    for k, y in enumerate(yA):
        ax.add_patch(Rectangle((ax_x - 0.19, y - 0.17), 0.38, 0.34, fc=LGR, ec=BLK, lw=LW, zorder=3))
        txt(ax, ax_x, y, rf"$A_{k + 1}$", size=FS)
    yf = [2.9, 2.03, 1.15]
    xf = 6.0
    for k, y in enumerate(yf):
        ax.add_patch(Circle((xf, y), 0.2, fc="white", ec=BLK, lw=LW, zorder=3))
        txt(ax, xf, y, rf"$f_{k + 1}$", size=FS)
    xj = 5.15
    # single participations (gray)
    line(ax, [(ax_x + 0.19, yA[0]), (xf - 0.2, yf[0])], color=GRY, lw=LW)
    line(ax, [(ax_x + 0.19, yA[3]), (xf - 0.2, yf[2])], color=GRY, lw=LW)
    # realization 1 of f2 : A1 & A2 jointly
    ja = (xj, 2.55)
    for y in (yA[0], yA[1]):
        line(ax, [(ax_x + 0.19, y), ja], color=ACC, lw=1.3)
    line(ax, [ja, (xf - 0.19, yf[1] + 0.05)], color=ACC, lw=1.3)
    dot(ax, *ja, r=0.055, fc=ACC)
    # realization 2 of f2 : A3 & A4 jointly (dashed)
    jb = (xj, 1.5)
    for y in (yA[2], yA[3]):
        line(ax, [(ax_x + 0.19, y), jb], color=ACC, lw=1.3, ls=(0, (3, 2)))
    line(ax, [jb, (xf - 0.19, yf[1] - 0.05)], color=ACC, lw=1.3, ls=(0, (3, 2)))
    dot(ax, *jb, r=0.055, fc="white", ec=ACC)
    txt(ax, xj + 0.0, 2.72, r"$R_1$", size=FS_S, color=ACC, ha="center")
    txt(ax, xj + 0.0, 1.33, r"$R_2$", size=FS_S, color=ACC, ha="center")
    txt(ax, 5.0, 0.8, r"$f_2$ is realized jointly by" + "\n" + r"$R_1=\{A_1,A_2\}$ or $R_2=\{A_3,A_4\}$",
        size=FS_S)
    txt(ax, 5.0, 0.3, r"joint reading: $Q_{12}-Q_1-Q_2+Q_\varnothing$", size=FS_S)
    # ---- middle correspondence
    arr(ax, (2.82, 1.95), (3.62, 1.95), color=ACC, lw=1.2, head="<|-|>", ms=8)
    txt(ax, 3.22, 2.12, r"$\Phi$", size=FS + 1, color=ACC)
    txt(ax, 3.22, 1.58, "isomorphism\nof algebras\nof actions",
        size=FS_S, color=BLK)
    txt(ax, 3.22, 0.95, r"$\varphi_j\circ f=\bar F_f\circ\varphi_i$", size=FS_S)
    check(fig, ax, "fig3")
    return fig


# ---------------------------------------------------------------- figure 4
def fig4():
    W, H = TW, 3.55
    fig, ax = new_fig(W, H)
    yd, yr = 2.65, 1.0          # lane centres: donor, receiver
    bh = 0.36                    # half-height of state bars
    xz = 3.05                    # boundary zeta

    # zeta
    line(ax, [(xz, 0.55), (xz, 3.3)], color=ACC, lw=1.2, ls=(0, (4, 2)), z=2)
    txt(ax, xz, 3.42, r"boundary $\zeta$", size=FS, color=ACC)

    def lane(yc, label, prem, flow=True):
        txt(ax, 0.62, yc + 0.62, label, size=FS_S, color=BLK)
        box(ax, 0.02, yc - 0.42, 1.2, 0.84, fc="white")
        txt(ax, 0.62, yc, prem, size=FS_S)
        arr(ax, (1.22, yc), (1.42, yc))
        box(ax, 1.42, yc - 0.3, 0.82, 0.6)
        txt(ax, 1.83, yc, "computation\nbefore $\\zeta$", size=FS_S)
        arr(ax, (2.24, yc), (2.5, yc))

    lane(yd, r"donor: text $y$",
         "premise 1: meaning $s_1'$\npremise 2: meaning $s_2$\ninference rule $f$")
    lane(yr, r"receiver: text $x$",
         "premise 1: meaning $s_1$\npremise 2: meaning $s_2$\ninference rule $f$")

    def bar(x, yc, order, labs, fills, w=0.46, hs=(0.12, 0.3, 0.3)):
        # bands from top to bottom
        y = yc + bh
        for name, hgt in zip(order, hs):
            y -= hgt
            fc = {"z": "white", "R": LGR, "J": ACC_L}[name]
            ec = ACC if name == "J" else BLK
            ax.add_patch(Rectangle((x, y), w, hgt, fc=fc, ec=ec, lw=LW, zorder=4))
            txt(ax, x + w / 2, y + hgt / 2, labs[name], size=7.5, z=7,
                color=ACC if name == "J" else BLK)

    # donor bar (bands top to bottom: z0, R, J)
    bar(2.5, yd, "zRJ", {"z": r"$z_{0,e}$", "R": r"$R_e(y)$", "J": r"$J_e(y)$"}, None)
    # receiver natural bar (J, R, z0)
    bar(2.5, yr, "JRz", {"z": r"$z_{0,e}$", "R": r"$R_e(x)$", "J": r"$J_e(x)$"}, None)
    # receiver patched bar
    bar(3.12, yr, "JRz", {"z": r"$z_{0,e}$", "R": r"$R_e(x)$", "J": r"$J_e(y)$"}, None)
    arr(ax, (2.96, yr), (3.12, yr), lw=LW, ms=6)
    # substitution arrow (donor record -> receiver)
    ytop = yd - bh              # bottom of donor bar (J band bottom)
    ymid = (yd + yr) / 2
    elbow(ax, [(2.73, ytop), (2.73, ymid), (3.35, ymid), (3.35, yr + bh)], color=ACC, lw=1.4, ms=8)
    txt(ax, 3.45, ymid + 0.13, r"record $J_e(y)$", size=FS_S, color=ACC, ha="left")

    # after zeta
    def after(yc, out_text):
        xa = 3.58 if yc == yr else 2.96
        arr(ax, (xa, yc), (3.9, yc))
        box(ax, 3.9, yc - 0.3, 0.8, 0.6)
        txt(ax, 4.3, yc, "computation\nafter $\\zeta$", size=FS_S)
        arr(ax, (4.7, yc), (4.95, yc))
        box(ax, 4.95, yc - 0.38, 1.33, 0.76)
        txt(ax, 5.615, yc, out_text, size=FS_S)

    after(yd, "donor answer $Y(y)$;\nconclusion by the rule\n$\\bar f(s_1',s_2)$")
    after(yr, "answer $Y$ after\nthe substitution")
    # comparison
    arr(ax, (5.615, yd - 0.38), (5.615, yr + 0.38), color=ACC, lw=1.2, head="<|-|>", ms=8)
    txt(ax, 5.7, ymid, r"$=\,?$", size=FS + 1, color=ACC, ha="left")
    # notes
    txt(ax, 3.12 + 0.23, 0.38, r"$z_{0,e}$, $R_e(x)$ and the other live" + "\narguments of the receiver are preserved",
        size=FS_S, ha="center")
    txt(ax, W / 2, 0.06, r"at each port $e$: $z_{0,e}+J_e(x)+R_e(x)\ \mapsto\ z_{0,e}+J_e(y)+R_e(x)$",
        size=FS, va="bottom")
    check(fig, ax, "fig4")
    return fig


# ---------------------------------------------------------------- figure 5
def fig5():
    W, H = TW, 5.2
    fig, ax = new_fig(W, H)

    # ---------------- panel (a): the square
    txt(ax, 0.02, 5.05, "(a)", size=FS, ha="left")
    yt, yb = 4.45, 3.2
    txt(ax, 0.45, 5.05, "semantic units and the operation $\\bar f$",
        size=FS_S, ha="left", color=GRY)
    txt(ax, 0.45, 2.78, "network: computation on invariants at sites",
        size=FS_S, ha="left", color=GRY)
    txt(ax, 1.0, yt, r"$(s_1,\ldots,s_k)$", size=FS)
    txt(ax, 3.6, yt, r"$\bar f(s_1,\ldots,s_k)$", size=FS)
    txt(ax, 1.15, yb, r"$(\varphi_{t,q_1}(s_1),\ldots,\varphi_{t,q_k}(s_k))$", size=FS)
    yb1, yb2 = 3.75, yb
    txt(ax, 3.5, yb1, r"$\varphi_{t,q}(\bar f(s_1,\ldots,s_k))$", size=FS, color=ACC)
    txt(ax, 3.5, yb2, r"$F_{t,f}(\varphi_{t,q_1}(s_1),\ldots)$", size=FS)
    arr(ax, (1.75, yt), (2.95, yt))
    txt(ax, 2.35, yt + 0.16, r"$\bar f$", size=FS)
    arr(ax, (1.0, yt - 0.17), (1.0, yb + 0.2))
    txt(ax, 1.08, (yt + yb) / 2 + 0.02, r"$\varphi_{t,q_i}$:" + "\ninvariants $J_i$\nat sites",
        size=FS_S, ha="left")
    arr(ax, (3.6, yt - 0.17), (3.6, yb1 + 0.17), color=ACC, lw=1.1)
    txt(ax, 3.68, (yt + yb1) / 2 + 0.0, r"$\varphi_{t,q}$", size=FS_S, ha="left")
    arr(ax, (2.12, yb), (2.5, yb))
    txt(ax, 2.31, yb - 0.2, r"$F_{t,f}$", size=FS_S)
    arr(ax, (4.42, yb1 - 0.14), (4.42, yb2 + 0.14), color=ACC, lw=1.2, head="<|-|>", ms=7)
    txt(ax, 4.49, (yb1 + yb2) / 2 + 0.25, r"$d_{t,q}$", size=FS, ha="left", color=ACC)
    txt(ax, 4.49, (yb1 + yb2) / 2 - 0.05, "composition\nerror", size=FS_S, ha="left", color=ACC)
    # claim
    cx0, cw = 5.35, 0.93
    box(ax, 5.2, 3.0, 1.08, 1.75, fc="white", ec=ACC, lw=1.0)
    txt(ax, 5.74, 4.5, "conditions of\naccommodation\nand", size=FS_S)
    txt(ax, 5.74, 3.95, r"$\sum_t a_t\min_h G_t(h)=\infty$", size=FS_S)
    txt(ax, 5.74, 3.62, "imply", size=FS_S)
    txt(ax, 5.74, 3.3, r"$d_{t,q}\to 0$" + "\n" + r"$D_t\to 0$", size=FS_S, color=ACC)
    txt(ax, 0.02, 2.55, "homomorphism defect $D_t=1-\\mathcal{C}_t$; for $d_{t,q}=0$ the diagram commutes (internal homomorphism)",
        size=FS_S, ha="left")

    # ---------------- panel (b): two steps of reasoning
    txt(ax, 0.02, 2.2, "(b)", size=FS, ha="left")
    yl, yn = 1.8, 1.0
    txt(ax, 0.62, yl, r"$s_1,\ s_2$", size=FS, color=GRY)
    txt(ax, 3.03, yl, r"$s_3=\bar f_1(s_1,s_2)$", size=FS, color=GRY)
    txt(ax, 5.45, yl, r"$s_5=\bar f_2(s_3,s_4)$", size=FS, color=GRY)
    arr(ax, (1.05, yl), (2.1, yl), color=GRY, lw=THIN + 0.2)
    txt(ax, 1.58, yl + 0.16, "step 1: $\\bar f_1$", size=FS_S, color=GRY)
    arr(ax, (4.0, yl), (4.7, yl), color=GRY, lw=THIN + 0.2)
    txt(ax, 4.35, yl + 0.16, "step 2: $\\bar f_2$", size=FS_S, color=GRY)
    box(ax, 0.05, yn - 0.25, 1.15, 0.5)
    txt(ax, 0.625, yn, r"$J_i(s_1),\ J_i(s_2)$", size=FS_S)
    arr(ax, (1.2, yn), (1.45, yn))
    box(ax, 1.45, yn - 0.25, 0.8, 0.5)
    txt(ax, 1.85, yn, r"$F_{t,f_1}$", size=FS)
    arr(ax, (2.25, yn), (2.6, yn), color=ACC, lw=1.2)
    box(ax, 2.6, yn - 0.25, 0.85, 0.5, fc=ACC_L, ec=ACC, lw=1.2)
    txt(ax, 3.025, yn, r"$J_j(s_3)$", size=FS)
    arr(ax, (3.45, yn), (3.85, yn), color=ACC, lw=1.2)
    box(ax, 3.85, yn - 0.25, 0.8, 0.5)
    txt(ax, 4.25, yn, r"$F_{t,f_2}$", size=FS)
    arr(ax, (4.65, yn), (4.95, yn))
    box(ax, 4.95, yn - 0.25, 1.0, 0.5)
    txt(ax, 5.45, yn, r"$J_{j'}(s_5)$", size=FS)
    box(ax, 3.55, 0.12, 2.0, 0.34)
    txt(ax, 4.55, 0.29, r"$J_{i'}(s_4)$ and other live data", size=FS_S)
    arr(ax, (4.4, 0.46), (4.4, yn - 0.25))
    for xx in (0.62, 3.03, 5.45):
        line(ax, [(xx, yl - 0.13), (xx, yn + 0.27 if xx != 3.03 else yn + 0.27)], color=GRY, lw=THIN, ls=(0, (1.5, 1.5)))
    txt(ax, 3.03, 0.5, "the representation\nof the conclusion\nis formed here",
        size=FS_S, color=ACC)
    txt(ax, 4.0, 1.42, "step 2 reads it", size=FS_S, color=ACC)
    check(fig, ax, "fig5")
    return fig


# ---------------------------------------------------------------- main
BUILD = {1: fig1, 2: fig2, 3: fig3, 4: fig4, 5: fig5}


def main():
    ap = argparse.ArgumentParser(description="Draw the five schematic figures of the paper.")
    ap.add_argument("--out", type=pathlib.Path, default=HERE)
    ap.add_argument("--font-dir", type=pathlib.Path, default=None)
    args = ap.parse_args()
    set_fonts(args.font_dir)
    args.out.mkdir(parents=True, exist_ok=True)
    for n, fn in BUILD.items():
        fig = fn()
        fig.savefig(args.out / f"fig-{n:02d}-{NAMES[n]}.pdf",
                    metadata={"CreationDate": None, "Creator": None, "Producer": None})
        plt.close(fig)


if __name__ == "__main__":
    main()
