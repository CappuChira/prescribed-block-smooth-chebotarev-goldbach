# Verification Suite Guide

This folder contains the standalone 100% pure-standard-library Python verification suite for:

> *Prescribed-Block Short-Interval Smooth Artin–Chebotarev and Dihedral Non-Abelian Frobenius-Class Goldbach*

## Requirements

- **Python 3.10+** (100% pure standard library only — zero third-party packages, zero `PIL`/`numpy`/`scipy`; runs cleanly under `python -I`).
- **Lean 4.36.0** (`lean` on `PATH`) for live kernel verification of `../lean/PrescribedBlockSmoothChebotarevGoldbach.lean`.
- Optional network access for live Crossref DOI verification of every peer-reviewed entry in `../paper/refs.bib` (pass `--offline` to skip network queries while keeping all local algebraic, numerical, high-precision `Decimal`, static, zero-PII, and Lean 4 checks active).

## Running Verification

From the repository root:

```bash
python -I python/verify_prescribed_block_smooth_chebotarev_goldbach.py
```

Or run the Lean 4 kernel certificate directly:

```bash
lean lean/PrescribedBlockSmoothChebotarevGoldbach.lean
```

## Scope and Checks Performed

All checks below verify finite algebraic identities, bounded numerical instances, 50-digit `Decimal` inequality margins in `paper/main.tex`, static integrity, and the finite Lean 4.36.0 kernel certificate. They complement—and do not replace—the infinite analytic proofs in `paper/main.tex`.

1. **Exact $S_3$ Chebotarev Densities & Downward Fractional-Density Saddle Audit**: Classifies all `9,590` unramified primes $p \le 100{,}000$ in $L = \mathbb{Q}(\sqrt[3]{2}, \omega)$ into $\{1\}$, $(123)$, and $(12)$ (empirical densities `0.1626, 0.3363, 0.5011`), computes exact $\Psi_{\mathcal{F}}(150{,}000, y)$ at $y = 400$ and $y = 2000$ across all five nontrivial Frobenius subsets ($\kappa \in \{2/3, 1/2, 1/2, 1/3, 1/6\}$), verifies strict downward saddle shift $\alpha_{\mathcal{F}} < \alpha_1$ (`0.8795 -> 0.7721, 0.7157, 0.7297, 0.6561, 0.5099` at $y = 2000$), confirms `1.29x`–`10.69x` (`13.27x` at $y = 400$) naive fixed-$\alpha_1$ blow-up versus `0.925x`–`1.104x` true fractional-saddle accuracy, and verifies Vinogradov–Korobov Parseval margins (`68.87x`–`52.65x` at $\log X = 10^{12}$ and `621.20x`–`534.63x` at $\log X = 10^{18}$).
2. **Dihedral ($S_3, D_4, D_5$) vs. General Non-Abelian ($A_4, S_4, A_5$) Dichotomy**: Verifies Burnside–Frobenius sums $\sum d_i^2 = |G|$, Montgomery–Vaughan critical-line $L^2$-moment abscissae $\sigma_{\mathrm{MV}}(d) = 1 - \frac{1}{d}$ (`1/2` for dihedral vs. `2/3` for $A_4, S_4$ and `4/5` for $A_5$), and Phase I binary/ternary rational thresholds.
3. **Chebotarev Congruence Locks, Exact $\mathbb{Q}(\sqrt{3})$ $K = 2$ Bias & Forbidden-Prime Euler Products**: Verifies the `100%` binary $N \equiv 2 \pmod 3$ lock (`{0:0, 1:0, 2:900}` for $p, s \le 500$), the `100%` ternary $N \equiv 0 \pmod 3$ lock, the exact $\mathbb{Q}(\sqrt{3})$ $K = 2$ mod-3 bias $1 + \sqrt{3} = 2.73205\times$ (unit mean `1.000000`, vanishing at $\alpha \to 1^-$), and the twin-prime-type forbidden-prime singular-series products $\prod_{p \notin \mathcal{F}} (1 - \frac{1}{(p-1)^2})$ over $5 \le p \le 100{,}000$.
4. **Stark–Lagarias–Odlyzko Artin–Siegel Closure (`p_clear = 5`) & 54 Brute-Force Character Sums**: Verifies exact `Fraction` cutoff $p_{\mathrm{clear}} = 5$ ($B(3) = 3/4 \ge 1/2$, $B(5) = 5/16 < 1/2$), allowed-prime $K = 2$ clearance at $p = 5$, and `54` brute-force binary + ternary character-sum cases (including $p \mid N$) obeying `max_ratio = 1.000000`.
5. **High-Precision 50-Digit `Decimal` Manuscript Audit**: Independently audits every numerical constant, decimal expansion, and inequality in `paper/main.tex` using 50-digit `decimal.Decimal` arithmetic.
6. **Static LaTeX, BibTeX, Live Crossref & Split-Literal Zero-PII Audit**: Verifies `0` undefined refs/cites, `0` unused bib keys, balanced environments, synced citation count (`68`), `100%` live Crossref `200 OK` peer-reviewed DOIs (`0` preprints in `paper/refs.bib`), and `0` raw PII hits across all 9 package files.
7. **Live Lean 4.36.0 Literally Zero-Axiom Kernel Check**: Compiles `lean/PrescribedBlockSmoothChebotarevGoldbach.lean` in `< 15s` and verifies `EXIT=0`, 8/8 theorems, zero forbidden tokens (including `omega`, `rw`, `simp`, `sorry`, `native_decide`, `import`), and literally `does not depend on any axioms` on every theorem.
