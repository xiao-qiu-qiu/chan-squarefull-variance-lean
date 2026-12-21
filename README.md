# The variance of squarefull numbers in short intervals

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![Dependencies](https://img.shields.io/badge/Dependencies-Mathlib-informational.svg)](lean/dependencies.json)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen.svg)](lean/Audit.log)
[![License](https://img.shields.io/badge/License-Apache--2.0-lightgrey.svg)](LICENSE)

[中文说明](README_zh.md) · [English paper](paper/chan_variance.pdf) · [Chinese paper](paper/chan_variance_zh.pdf) · [Verification guide](verify/AGENT_VERIFY_GUIDE.md) · [Project index](https://github.com/xiao-qiu-qiu/lean4-open-problems)

This repository proves **Conjecture 1 of T. H. Chan** unconditionally for every real window length in the conjectured range. The statement quantifies over the actual count, the real integral and the Riemann zeta function. [Lean statement](lean/src/ChanSolution.lean) · [Conjecture 1, p. 2](https://arxiv.org/pdf/2205.12108v2#page=2)

## Statement

Let $Q(y)$ count the positive integers $n\le y$ for which every prime divisor $p$ satisfies $p^2\mid n$. This includes $1$. Put

$$
K=\frac{\zeta(3/2)}{\zeta(3)},\qquad
V=\frac{4\zeta(4/3)}{3\zeta(2)}
\int_0^\infty\left(\frac{\sin(\pi u)}{\pi u}\right)^2 u^{1/3}\,du .
$$

For each fixed $\varepsilon>0$, uniformly for real $X^\varepsilon\le H\le X^{1/4-\varepsilon}$ as $X\to\infty$,

$$
\frac1X\int_X^{2X}\left(Q(x+2\sqrt{x}H+H^2)-Q(x)-KH\right)^2\,dx
\sim V H^{2/3}.
$$

In `Chan.solution` the threshold in $X$ depends only on $\varepsilon$ and the requested relative tolerance. The centering is just $KH$. Separate proofs establish $V>0$ and integrability of both integrands. [Statement](lean/src/ChanSolution.lean) · [Integrability](lean/src/ChanNative.lean)

Chan's second paper proves the asymptotic unconditionally through $H\le X^{189/1046-2\varepsilon}$ in Theorem 2, and proves the full conjecture assuming RH or the Lindelöf hypothesis in Theorem 3. [Chan II](https://arxiv.org/pdf/2311.13463v1#page=2)

## Proof map

The change of variables $t=\sqrt{x}$ turns the curved window into a translation by $H$. The unique representation $n=a^2b^3$ with $b$ squarefree yields a sum of increments of the periodic function $\lfloor v\rfloor-v$.

- For small $b$, truncate the Fourier series in mean square. A gcd constraint and spacing of reduced ratios control distinct frequencies. The diagonal gives $V$ by squarefree density and Parseval. [Fourier analysis](lean/src/ChanFourier.lean) · [Spacing](lean/src/ChanSpacing.lean) · [Diagonal](lean/src/ChanDiagonal.lean)
- For large $b$, remove the continuous density on each dyadic block. On the logarithmic axis a fourfold integral rearranges into a pairing of two ratio counts. Cauchy–Schwarz reduces this to a periodic covariance calculation and a maximal bound over intervals of integers. [Block estimate](lean/src/ChanBlock.lean) · [Ratio estimate](lean/src/ChanRatio.lean) · [Maximal bound](lean/src/ChanMaximal.lean)
- Sum the errors uniformly and transfer the weighted integral back to $x$. [Parameters](lean/src/ChanParameters.lean) · [Asymptotic](lean/src/ChanConjecture.lean) · [Change of variables](lean/src/ChanNative.lean)

## Offline kernel replay

Install official Lean 4.36.0 and Python 3.10 or later. Download the binary-free kernel bundle from the tagged release, check the archive digest and run this command at the extracted root.

```sh
python -I -B verify/replay.py --bin /path/to/lean-4.36.0/bin
```

**[ChanVariance-4.36.0-kernel.zip](https://github.com/xiao-qiu-qiu/chan-squarefull-variance-lean/releases/tag/v1.0.0)** · 65.83 MB · Mathlib

- Archive SHA-256 is `d5f662b266c8357213e909c8b6e3bbec22fd4b13699033f3e0e747dfe0674054`.
- The audit covers 43 local modules and 4 native targets. The export contains 44,506 theorem entries. Its axioms are `Classical.choice, Quot.sound, propext`.
- [Statement and axiom audit](lean/Audit.log) · [Source build](lean/README.md) · [Extracted replay](lean/extracted-replay.log)

The script checks the digest, theorems and axioms and runs `leanchecker --from-export` in an empty working directory with `LEAN_PATH` unset. Successful replay prints `Lean default kernel accepts the solution` and `leanchecker exit 0`.

## Contributions

The new arguments, Lean formalization, manuscripts and verification tooling were developed primarily by AI systems under human direction. The cited results, earlier constructions and imported source code belong to their respective contributors. The verification logs record local runs by this project.
