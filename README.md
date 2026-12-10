# Exact Non-Abelian Gauge Collapse, Sharp $\Theta(1/r)$ Half-Power Arc-Cosine and Exponential Motzkin–Straus Bounds for All $r$, and Cycle-Power $r^{-3/2}$ Asymptotics in Weighted Spectral Turán Theory

**Author:** Lluis Eriksson (`editor@airr.science`)  
**License:** MIT  
**Companion Preprints:** `ARR-2026-7B03VRC46Q9428DW` ([signed-hermitian-bollobas-nikiforov](https://github.com/lluiseriksson/signed-hermitian-bollobas-nikiforov)), `ARR-2026-5EH1FZPQ0S89GTTT` ([all-r-lorentz-kkt-hamming-turan](https://github.com/lluiseriksson/all-r-lorentz-kkt-hamming-turan)), `ARR-2026-56NFH7FJ7E9NCB4D` ([gaussian-elliptic-wick-spectral-turan](https://github.com/lluiseriksson/gaussian-elliptic-wick-spectral-turan))

## Overview

This repository contains the complete LaTeX manuscript (`paper/main.tex`, `paper/main.pdf`), constructive zero-import Lean 4.36.0 kernel (`52` theorems, `24` axiom-free, `0` `sorry`, `0` `Classical.choice`, `0` `ofReduceBool`), AST-pure zero-float exact-$\mathbb{Q}/\mathbb{Z}$ verifier (`12` SHA-256 certificates `C01–C12`), adversarial `pytest` + 60-digit `mpmath` test suite (`9/9 PASS`), and 300-DPI STIX figure generator for four main theorems:

1. **Theorem 3.1 — Exact Non-Abelian Gauge Collapse at Rank 2 & Strict Single-Graph Separation on $K_1 \vee C_5$:**
   - For every finite simple graph $G$ ($m \ge 1$), every $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}, \mathbb{H}\}$, and every $d \ge 2$, $\beta_2^{M_d(\mathbb{F})}(G) = \Phi_{d_{\mathbb{F}}+1}^{\mathrm{ball}}(G)$ (independent of $d$), and via non-adjacent twin splitting $G \mapsto G^{(2)}$, $\beta_2^{M_d(\mathbb{F})}(r) = \beta_2^{\mathbb{F}}(r) = \Phi_{d_{\mathbb{F}}+1}(r)$ for all $d \ge 1$ and $r \ge 2$.
   - Conversely, on $K_1 \vee C_5$, $\Phi_\infty(K_1 \vee H) < \frac{27}{40} = 0.675$ for every triangle-free graph $H$ (via KKT-of-$(K_1 \vee H)$ Lorentz cancellation and a $4$-box exact-$\mathbb{Q}$ bivariate Bernstein certificate `C02`), whereas $\beta_2^{M_d(\mathbb{F})}(K_1 \vee C_5) \ge \frac{85+5\sqrt{5}}{142} \approx 0.67733$ for all $d \ge 2$.
2. **Theorem 4.2 — Universal $\Theta(1/r)$ Half-Power Arc-Cosine / Mehler Motzkin–Straus Law (All $r \ge 2$, All $D \le \infty$):**
   $$\Phi_D(G) \le 1 - \frac{c_D}{r}, \qquad c_D = \frac{\Gamma(\frac{D}{2})\Gamma(\frac{D+1}{2})\Gamma(\frac{3}{4})^2}{\sqrt{\pi}\,\Gamma(\frac{2D+1}{4})^2}, \qquad c_{D+2} = \left(1 - \frac{1}{(2D+1)^2}\right) c_D,$$
   yielding exact rational ceilings for all odd dimensions ($c_3 = \frac{8}{9}$, $c_5 = \frac{128}{147}$, $c_7 = \frac{5120}{5929}$) and Gauss's lemniscate AGM forms $c_\infty = \mathrm{AGM}(\frac{1}{\sqrt{2}}, 1) \approx 0.847213$, $c_2 = \frac{4}{\pi}\mathrm{AGM}(\frac{1}{\sqrt{2}}, 1)^2 \approx 0.913893$.
3. **Theorem 5.1 & Corollary 5.2 — Unconditional Strict-Convexity Kernel Sharpening ($f_\alpha$ and $f_\beta$) & Classical Bollobás–Nikiforov Approximation:**
   - Exact linear square-root cancellation $T_2(s) \equiv \frac{\pi}{2}s$ for $f_\alpha(t) = \sqrt{t}(1 - \alpha t)$ yields exact rational $c_3(\frac{1}{6}) = \frac{432}{475}$ ($\beta_2^{M_d(\mathbb{C})}(3) \le \frac{331}{475} < 0.70$), $c_5(\frac{21}{100}) = \frac{26035328}{29058225}$, certified $c_2(\frac{29}{200}) > 0.9294$ (numerical optimum $c_2^* \approx 0.92952$), and unconditionally $\lambda_1(G)^2 + \lambda_2^+(G)^2 \le 2(1 - \frac{0.9294}{r})m$ for every unweighted $K_{r+1}$-free graph $G$ ($r \ge 3$).
   - A three-term positivity identity for $f_\beta(t) = \sqrt{t}\,e^{-\beta t}$ proves unconditional strict convexity across all $D \le \infty$, certifying $c_\infty^{\mathrm{exp}}(\frac{1}{10}) > 0.8785$ (numerical optimum $c_\infty^{\mathrm{exp}}(\beta^*) \approx 0.87914$).
4. **Theorem 6.1 — Cycle-Power $C_{2r+2s-1}^{r-1}$ Lower Bounds & $\Theta(r^{-3/2})$ Excess Law:**
   Exact Dirichlet trigonometric bound strictly exceeding the regular $(2r+1)$-gon bound on $\overline{C_{2r+1}}$ for all $r \ge 8$ (`C10`), and at $s = \max(1, \lfloor \pi^{-1}\sqrt{2r} \rfloor)$ improving the excess over $1 - 1/r$ from $\frac{1}{2r^2}$ to $\frac{2\sqrt{2}}{3\pi} r^{-3/2} - O(r^{-2})$.

## Reproducibility

```bash
# 1. AST-pure zero-float exact-Q verification (12 SHA-256 certificates C01-C12)
python3 scripts/verify_zero_float.py

# 2. Constructive Lean 4.36.0 build and axiom audit (52 theorems, 0 bad axioms)
lake build
lake env lean -DwarningAsError=true lean/AuditAxioms.lean

# 3. Independent 60-digit mpmath and adversarial test suite (9/9 PASS)
pytest -v tests/test_adversarial.py

# 4. Regenerate 300-DPI STIX figures
python3 scripts/make_figures.py
```
