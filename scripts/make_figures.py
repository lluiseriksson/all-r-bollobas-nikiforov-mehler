#!/usr/bin/env python3
"""
Generate 3 publication-grade 300-DPI STIX figures for Cycle #14:
  fig1_all_r_corridor.png       -- All-r upper/lower corridor shattering Cycle #2 exponential tower
  fig2_kernel_convexity.png     -- Exact strict convexity of R_{D,alpha}(s) & R_{inf,beta}^{exp}(s) + c_D ladder
  fig3_gauge_collapse_k1c5.png  -- Single-graph separation on K_1 v C_5 vs global collapse + G(2r+2s-1,r) excess
"""
import math
from math import pi, sin, cos, sqrt, gamma, exp, erfc
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

plt.rcParams.update({
    "font.family": "serif",
    "mathtext.fontset": "stix",
    "font.size": 10,
    "axes.titlesize": 11,
    "axes.labelsize": 10.5,
    "legend.fontsize": 8.8,
    "xtick.labelsize": 9.5,
    "ytick.labelsize": 9.5,
    "figure.dpi": 300,
    "savefig.dpi": 300,
    "axes.grid": True,
    "grid.alpha": 0.28,
    "grid.linestyle": "--",
})

OUT = Path(__file__).resolve().parent.parent / "figures"
OUT.mkdir(parents=True, exist_ok=True)


def fig1_all_r_corridor():
    # Compare 1 - Phi (the Turan spectral gap r*(1 - Phi) on left, and raw Phi_D(r) for r=2..12 on right)
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.35), constrained_layout=True)

    rs = np.arange(2, 13)
    # Cycle #2 inductive Lorentz-KKT contraction recursion:
    # Phi_2 = 0.524479455, Phi_{r} = 2 / (3 - Phi_{r-1}) (with sharpened r=3: 0.7273, r=4: 0.8361, r=5: 0.9111)
    c2_rec = [0.524479455, 0.7273, 0.8361, 0.9111]
    while len(c2_rec) < len(rs):
        c2_rec.append(2.0 / (3.0 - c2_rec[-1]))
    c2_rec = np.array(c2_rec)

    c_inf_0 = (gamma(0.75) ** 2) / sqrt(pi)        # 0.847213
    c_inf_exp = 0.87913825                          # beta* exp kernel
    c_3_poly = 432.0 / 475.0                        # 0.909474 exact rational
    c_2_poly = 0.92952382                           # alpha* poly kernel

    # Lower bound: best circular complement G(2r+2s-1, r)
    lb_circ = []
    for r in rs:
        best = 0.0
        for s in range(1, 6):
            n = 2 * r + 2 * s - 1
            val = 1.0 - 2.0 * (s + 1) / n + sin(2.0 * pi * s / n) / (n * sin(pi / n))
            best = max(best, val)
        lb_circ.append(best)
    lb_circ = np.array(lb_circ)
    turan = 1.0 - 1.0 / rs

    # Panel (a): Spectral Turan value Phi_D(r) vs r = 2..12
    ax1.plot(rs, c2_rec, "k--o", ms=4.5, lw=1.6, label=r"Prior Lorentz--KKT ($\Theta(2^{-r})$ gap)")
    ax1.plot(rs, 1.0 - c_inf_exp / rs, "-s", color="#1b9e77", ms=4.5, lw=1.9, label=r"New $\Phi_\infty(r) \leq 1 - c_\infty^{\mathrm{exp}}/r$")
    ax1.plot(rs, 1.0 - c_3_poly / rs, "-^", color="#2b6cb0", ms=4.5, lw=1.9, label=r"New $\mathbb{C}, U(d)$: $1 - \frac{432}{475r}$")
    ax1.plot(rs, 1.0 - c_2_poly / rs, "-D", color="#d95f02", ms=4.2, lw=1.9, label=r"New $\mathbb{R}, O(d)$: $1 - c_2^*/r$")
    ax1.plot(rs, lb_circ, "-", color="#984ea3", lw=2.0, label=r"Lower bound $C_{2r+2s-1}^{r-1}$")
    ax1.plot(rs, turan, ":", color="#666666", lw=1.4, label=r"Unsigned Turan $1 - 1/r$")
    ax1.set_xlabel(r"Clique bound $r = \omega(G)$")
    ax1.set_ylabel(r"Rank-$2$ spectral ratio $\Phi_D(r)$")
    ax1.set_title(r"(a) Universal All-$r$ Ceilings vs. Prior Exponential Tower")
    ax1.set_xlim(2, 12)
    ax1.set_ylim(0.48, 1.01)
    ax1.legend(loc="lower right", frameon=True, framealpha=0.92)

    # Panel (b): Normalized gap r * (1 - Phi) on log-x scale r = 2..200
    r_big = np.array([2, 3, 4, 5, 6, 8, 10, 15, 20, 30, 50, 100, 200])
    c2_gap = []
    val = 0.524479455
    c2_map = {2: 0.524479455, 3: 0.7273, 4: 0.8361, 5: 0.9111}
    cur = 0.9111
    for rr in range(6, 201):
        cur = 2.0 / (3.0 - cur)
        c2_map[rr] = cur
    for rr in r_big:
        c2_gap.append(rr * (1.0 - c2_map[int(rr)]))
    lb_gap = []
    for rr in r_big:
        best = 0.0
        for s in range(1, max(4, int(2.0 * sqrt(rr)) + 3)):
            n = 2 * int(rr) + 2 * s - 1
            v = 1.0 - 2.0 * (s + 1) / n + sin(2.0 * pi * s / n) / (n * sin(pi / n))
            best = max(best, v)
        lb_gap.append(rr * (1.0 - best))

    ax2.semilogx(r_big, c2_gap, "k--o", ms=4.2, lw=1.6, label=r"Prior Lorentz--KKT ($\to 0$)")
    ax2.axhline(c_inf_0, color="#66a61e", ls="-.", lw=1.5, label=rf"$c_\infty = {c_inf_0:.4f}$ (half-power)")
    ax2.axhline(c_inf_exp, color="#1b9e77", ls="-", lw=1.9, label=rf"$c_\infty^{{\mathrm{{exp}}}} = {c_inf_exp:.4f}$ (exp kernel)")
    ax2.axhline(c_3_poly, color="#2b6cb0", ls="-", lw=1.9, label=rf"$c_3 = 432/475 \approx {c_3_poly:.4f}$")
    ax2.axhline(c_2_poly, color="#d95f02", ls="-", lw=1.9, label=rf"$c_2^* = {c_2_poly:.4f}$ ($\mathbb{{R}}, O(d)$)")
    ax2.semilogx(r_big, lb_gap, "-^", color="#984ea3", ms=4.2, lw=1.9, label=r"$r(1 - L_{s^*}(r))$ (cycle power)")
    ax2.set_xlabel(r"Clique bound $r$ (log scale)")
    ax2.set_ylabel(r"Rescaled Turan gap $r\,(1 - \Phi)$")
    ax2.set_title(r"(b) Rescaled Gap $r(1 - \Phi)$: Sharp $\Theta(1/r)$ Pinch")
    ax2.set_ylim(0.0, 1.05)
    ax2.legend(loc="lower left", frameon=True, framealpha=0.92, fontsize=8.2)

    fig.savefig(OUT / "fig1_all_r_corridor.png", bbox_inches="tight")
    plt.close(fig)


def fig2_kernel_convexity():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.35), constrained_layout=True)

    # Panel (a): Normalized kernel ratio R(s) / R(0) on s = sin((pi-theta)/2) in [0, 1]
    n_a = 80
    xa, wa = np.polynomial.legendre.leggauss(n_a)
    s_grid = np.linspace(0.002, 1.0, 150)

    T1 = np.zeros_like(s_grid)
    T3 = np.zeros_like(s_grid)
    for i, s in enumerate(s_grid):
        phi = 2.0 * math.asin(s)
        a = 0.5 * phi * (xa + 1.0)
        wa_s = 0.5 * phi * wa
        sa = np.sin(a)
        sb = np.sin(phi - a)
        sq = np.sqrt(np.maximum(0.0, sa * sb))
        T1[i] = float(np.sum(wa_s * sq)) / (2.0 * s * s)
        T3[i] = float(np.sum(wa_s * sq * sa * sb)) / (2.0 * s * s)
    T2 = 0.5 * pi * s_grid

    # D = 3 (S^2): m1 = 1/8, m2 = 1/(3*pi), m3 = 3/32
    m1, m2, m3 = 1.0 / 8.0, 1.0 / (3.0 * pi), 3.0 / 32.0
    R0_3 = (pi / 4.0) * m1
    R3_0 = (m1 * T1) / R0_3
    R3_rat = (m1 * T1 - (1.0 / 6.0) * m2 * T2 + (1.0 / 36.0) * m3 * T3) / R0_3
    al3_star = (4.0 - sqrt(16.0 - 4.5 * (4.0 - pi))) / 3.0
    R3_opt = (m1 * T1 - al3_star * m2 * T2 + (al3_star ** 2) * m3 * T3) / R0_3

    # Gaussian exp kernel at beta* = 0.09968073
    nr = 60
    xr, wr = np.polynomial.legendre.leggauss(nr)
    u = 0.5 * (xr + 1.0)
    rg = 3.5 * u / (1.0 - u)
    dr = 3.5 / ((1.0 - u) ** 2) * 0.5 * wr
    w_r = rg * np.exp(-0.5 * rg * rg) * dr
    R0_g = 0.125 * sqrt(0.5 * pi)
    Rg_exp = np.zeros_like(s_grid)
    beta_g = 0.09968073
    for i, s in enumerate(s_grid):
        phi = 2.0 * math.asin(s)
        a = 0.5 * phi * (xa + 1.0)
        wa_s = 0.5 * phi * wa
        t1 = rg[:, None] * np.sin(a)[None, :]
        t2 = rg[:, None] * np.sin(phi - a)[None, :]
        val = float(np.sum(w_r[:, None] * wa_s[None, :] * np.sqrt(np.maximum(0.0, t1 * t2)) * np.exp(-beta_g * (t1 + t2)))) / (2.0 * pi)
        Rg_exp[i] = (val / (2.0 * s * s)) / R0_g

    ax1.plot(s_grid, R3_0, "--", color="#666666", lw=1.7, label=r"Pure half-power $\alpha = 0$ ($R(1)/R(0)=4/\pi$)")
    ax1.plot(s_grid, R3_rat, "-", color="#2b6cb0", lw=2.0, label=r"$S^2$ polynomial $\alpha = 1/6$ ($c_3 = 432/475$)")
    ax1.plot(s_grid, R3_opt, "-", color="#d95f02", lw=2.0, label=r"$S^2$ optimal $\alpha^* \approx 0.1721$ ($R(0)=R(1)$)")
    ax1.plot(s_grid, Rg_exp, "-.", color="#1b9e77", lw=2.0, label=r"Gaussian $\sqrt{t}\,e^{-\beta^* t}$ ($\beta^* \approx 0.0997$)")
    ax1.axhline(1.0, color="#000000", ls=":", lw=1.1, alpha=0.7)
    ax1.set_xlabel(r"Chord parameter $s = \sin\frac{\pi - \theta}{2} \in [0, 1]$")
    ax1.set_ylabel(r"Normalized kernel ratio $R(s) / R(0)$")
    ax1.set_title(r"(a) Unconditional Strict Convexity of $R(s)$ on $[0, 1]$")
    ax1.set_xlim(0.0, 1.0)
    ax1.set_ylim(0.84, 1.30)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92)

    # Panel (b): Constant c_D across Bloch dimension D = 2..15 -> inf
    Ds = np.arange(2, 16)
    c_pure = []
    c_poly = []
    for D in Ds:
        cd = gamma(0.5 * D) * gamma(0.5 * (D + 1)) * (gamma(0.75) ** 2) / (sqrt(pi) * (gamma(0.25 * (2 * D + 1)) ** 2))
        c_pure.append(cd)
        # Optimal polynomial alpha*
        m1d = gamma(0.5 * D) * gamma(1.5) / (2.0 * pi * gamma(0.5 * (D + 1)))
        m2d = gamma(0.5 * D) * gamma(2.0) / (2.0 * pi * gamma(0.5 * (D + 2)))
        m3d = gamma(0.5 * D) * gamma(2.5) / (2.0 * pi * gamma(0.5 * (D + 3)))
        A = (2.0 / 3.0) * m3d
        B = -0.5 * pi * m2d
        C = (1.0 - 0.25 * pi) * m1d
        al = (-B - sqrt(B * B - 4.0 * A * C)) / (2.0 * A)
        mu1 = (gamma(0.5 * D) / (2.0 * sqrt(pi))) * gamma(0.75) / gamma(0.25 * (2 * D + 1))
        mu3 = (gamma(0.5 * D) / (2.0 * sqrt(pi))) * gamma(1.25) / gamma(0.25 * (2 * D + 3))
        c0 = (mu1 - al * mu3) ** 2
        R0 = 0.25 * pi * m1d
        c_poly.append(c0 / R0)

    c_inf_0 = (gamma(0.75) ** 2) / sqrt(pi)
    c_inf_exp = 0.87913825
    ax2.plot(Ds, c_pure, "--o", color="#666666", ms=4.8, lw=1.7, label=r"Pure half-power $c_D$ ($\alpha = 0$)")
    ax2.plot(Ds, c_poly, "-s", color="#2b6cb0", ms=4.8, lw=2.0, label=r"Optimal polynomial $c_D^*$ ($f_{\alpha^*}$)")
    ax2.axhline(c_inf_0, color="#666666", ls=":", lw=1.3, label=rf"Gaussian $c_\infty = {c_inf_0:.4f}$")
    ax2.axhline(c_inf_exp, color="#1b9e77", ls="-.", lw=1.7, label=rf"Gaussian $c_\infty^{{\mathrm{{exp}}}} = {c_inf_exp:.4f}$")
    # Highlight division algebras D=2, 3, 5
    for d_mark, lbl, dy in [(2, r"$\mathbb{R}, O(d)$", 0.005), (3, r"$\mathbb{C}, U(d)$", 0.005), (5, r"$\mathbb{H}, Sp(d)$", 0.005)]:
        idx = d_mark - 2
        ax2.plot(d_mark, c_poly[idx], "D", color="#d95f02", ms=6.5, zorder=5)
        ax2.annotate(lbl, (d_mark, c_poly[idx]), xytext=(d_mark + 0.25, c_poly[idx] + dy), fontsize=8.8, color="#b34700")
    ax2.set_xlabel(r"Bloch-sphere dimension $D$")
    ax2.set_ylabel(r"Universal constant $c_D$")
    ax2.set_title(r"(b) Telescoping Constant Ladder Across Division Algebras")
    ax2.set_xlim(1.6, 15.5)
    ax2.set_ylim(0.84, 0.942)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.92, fontsize=8.4)

    fig.savefig(OUT / "fig2_kernel_convexity.png", bbox_inches="tight")
    plt.close(fig)


def fig3_gauge_collapse_k1c5():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.35), constrained_layout=True)

    # Panel (a): K_1 v C_5 single-graph separation (scalar Phi_inf < 27/40 vs non-abelian ball (85+5sqrt(5))/142)
    x0 = np.linspace(0.01, 0.95, 300)
    alpha_c5 = (3.0 + sqrt(5.0)) / 10.0
    # Ball curve with r_0 = 0: 2*x0*(1-x0) + alpha*(1-x0)^2
    ball_curve = 2.0 * x0 * (1.0 - x0) + alpha_c5 * ((1.0 - x0) ** 2)
    # Sphere equatorial curve (z_0 = north pole, C_5 in equator -> mu = x0 z_0): ball_curve / (1 + x0^2)
    sph_eq = ball_curve / (1.0 + x0 * x0)
    # Sphere aligned clique K_3 curve: (2*x0*(1-x0)*2 + (1-x0)^2) / (1 + 1) = (1-x0)*(1 + 3*x0)/2
    sph_k3 = 0.5 * (1.0 - x0) * (1.0 + 3.0 * x0)

    ax1.plot(x0, ball_curve, "-", color="#d95f02", lw=2.2, label=r"Non-abelian $B^D$ ($r_0 = 0$, $d \geq 2$)")
    ax1.plot(x0, sph_k3, "-", color="#2b6cb0", lw=1.9, label=r"Scalar $S^{D-1}$ aligned $K_3$ ($\max = 2/3$)")
    ax1.plot(x0, sph_eq, "--", color="#1b9e77", lw=1.7, label=r"Scalar $S^{D-1}$ equatorial $C_5^-$")
    ax1.axhline(27.0 / 40.0, color="#000000", ls=":", lw=1.5, label=r"Certified cone ceiling $\Phi_\infty(K_1 \vee H) < 27/40$")
    x_star = (1.0 - alpha_c5) / (2.0 - alpha_c5)
    y_star = (85.0 + 5.0 * sqrt(5.0)) / 142.0
    ax1.plot(x_star, y_star, "o", color="#d95f02", ms=6.5, zorder=5)
    ax1.annotate(r"$\frac{85+5\sqrt{5}}{142} \approx 0.6773$", (x_star, y_star),
                 xytext=(x_star + 0.08, y_star + 0.008), fontsize=8.8, color="#b34700",
                 arrowprops=dict(arrowstyle="->", color="#b34700", lw=0.9))
    ax1.set_xlabel(r"Apex weight $x_0$")
    ax1.set_ylabel(r"Bloch functional ratio on $K_1 \vee C_5$")
    ax1.set_title(r"(a) Single-Graph Non-Abelian Separation on $K_1 \vee C_5$")
    ax1.set_xlim(0.0, 0.85)
    ax1.set_ylim(0.45, 0.71)
    ax1.legend(loc="lower left", frameon=True, framealpha=0.92, fontsize=8.2)

    # Panel (b): Circular-complement excess r^{3/2} * (Phi_2(G(2r+2s-1,r)) - (1 - 1/r)) vs r
    rs = np.arange(3, 121)
    exc_s1 = []
    exc_s2 = []
    exc_opt = []
    for r in rs:
        t = 1.0 - 1.0 / r
        def pc(s):
            n = 2 * r + 2 * s - 1
            return 1.0 - 2.0 * (s + 1) / n + sin(2.0 * pi * s / n) / (n * sin(pi / n))
        p1 = pc(1)
        p2 = pc(2)
        po = max(pc(s) for s in range(1, max(4, int(1.5 * sqrt(r)) + 3)))
        sc = r ** 1.5
        exc_s1.append(sc * (p1 - t))
        exc_s2.append(sc * (p2 - t))
        exc_opt.append(sc * (po - t))
    asymp_c = (2.0 * sqrt(2.0)) / (3.0 * pi)  # 0.300105

    ax2.plot(rs, exc_opt, "-", color="#984ea3", lw=2.1, label=r"Optimal $\arg\max_s L_s(r) \sim \pi^{-1}\sqrt{2r}$")
    ax2.plot(rs, exc_s2, "--", color="#2b6cb0", lw=1.7, label=r"$s = 2$: $C_{2r+3}^{r-1}$ (beats $\overline{C_{2r+1}}$ for $r \geq 8$)")
    ax2.plot(rs, exc_s1, "-.", color="#d95f02", lw=1.7, label=r"$s = 1$: $\overline{C_{2r+1}}$ ($\Theta(r^{-1/2}) \to 0$)")
    ax2.axhline(asymp_c, color="#000000", ls=":", lw=1.4, label=rf"Asymptotic limit $\frac{{2\sqrt{{2}}}}{{3\pi}} \approx {asymp_c:.4f}$")
    ax2.axvline(8, color="#666666", ls=":", lw=1.1, alpha=0.8)
    ax2.annotate(r"$r = 8$", (8, 0.04), xytext=(12, 0.04), fontsize=8.8, color="#444444")
    ax2.set_xlabel(r"Clique bound $r$")
    ax2.set_ylabel(r"Rescaled excess $r^{3/2}(L_s(r) - (1 - 1/r))$")
    ax2.set_title(r"(b) Cycle Powers $C_{2r+2s-1}^{r-1}$: $\Theta(r^{-3/2})$ Law")
    ax2.set_xlim(3, 120)
    ax2.set_ylim(0.0, 0.34)
    ax2.legend(loc="center right", frameon=True, framealpha=0.92, fontsize=8.0)

    fig.savefig(OUT / "fig3_gauge_collapse_k1c5.png", bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    fig1_all_r_corridor()
    fig2_kernel_convexity()
    fig3_gauge_collapse_k1c5()
    print("FIGURES_OK: fig1_all_r_corridor.png, fig2_kernel_convexity.png, fig3_gauge_collapse_k1c5.png")
