# Critical moments and order reversals for clocks driven by squared Gaussian fields

## 平方高斯场驱动的随机时钟：临界矩与排序反转

在随机变化的光强下，累计到指定光量的时间与探测到第一个光子的时间有什么联系？本项目研究两个等待时间的高阶矩。英文稿推导了矩的临界阶、整数光滑度下的二重对数修正，以及协方差严格有序时两类矩差的变号与交叉次数。

**研究方向**　应用概率与数学物理。关键词包括平稳高斯过程、二次泛函、Cox 过程、反时钟、谱渐近、光子计数、Lean 4。

**验证范围**　部分形式化。Lean 已检验临界幂次优化、变号推理、复系数抵消、零点稳定性、带条件的交叉次数约束、协方差构造中的积分引理和尾项的符号推理。谱渐近、二重对数展开以及所有允许次数的实现仍依赖书面证明。本文为公开研究稿，未经同行评审。

[英文论文 PDF](paper/critical_moments.pdf) · [中文研究导读](docs/RESULTS.zh-CN.md) · [逐定理验证范围](docs/COVERAGE.md) · [Lean 计数定理](ClockCounts.lean) · [验证记录](docs/verification.txt) · [数学课题目录](https://github.com/yoaxi001-math/math-projects)

## The two clocks

Let $Z_1,\ldots,Z_d$ be independent copies of a centered, unit-variance stationary Gaussian process. Write

$$
A(t)=\frac12\sum_{j=1}^d Z_j(t)^2,\qquad I_t=\int_0^t A(v)\,dv .
$$

One clock stops when $I_t$ first reaches a threshold $x$. The other stops at the first arrival of a Cox process of conditional rate $sA(t)$. Both clocks have the same observation horizon. An independent exponential threshold relates their moments. The manuscript asks how rare paths with unusually little accumulated intensity affect high moments of these clocks.

- In the smooth case the critical orders are $dk^2/2$, subject to spectral rank and moment finiteness. Integer regularity can produce a double logarithm at the last transition.
- At a different order, a coefficient in the difference between two models can vanish. With a specified range of logarithmic harmonics, simple profile zeros and the strict error bounds of Theorem 8, the eventual counts in each prescribed log period are $(2r,2n)$ with $k\le r\le n\le J$. The manuscript gives a construction for every such pair.
- At one boundary of that regime, Theorem 9 identifies a negative offset that can suppress the crossings.

The [25-page draft](paper/critical_moments.pdf) is the source of the problem and the mathematical claims. The [LaTeX sources and numerical checks](paper/README.md) are included. The name of the GitHub account identifies the maintainer. The draft leaves the author line open.

## What Lean checks

The repository contains a **partial formalization**. In particular, [`eventual_band_counts`](ClockCounts.lean) requires convergence of the two profiles and their derivatives, as well as explicit Fourier and multiplicity hypotheses. Its proof combines a real-variable theorem on simple roots with a discrete argument. It does not construct the Gaussian processes.

| Module | Verified step |
|---|---|
| [CriticalOrders](CriticalOrders.lean) | Minimizers of the real exponent family, transition orders, critical plateau and terminal regimes |
| [SignTransfer](SignTransfer.lean) | Transfer of a negative sign through averaging or a zero-area identity and existence of distinct roots under endpoint assumptions |
| [Cancellation](Cancellation.lean) | Coefficient factorization and cancellation, nonvanishing given the right-half-plane hypothesis, and Matérn parameter identities |
| [CrossingCounts](CrossingCounts.lean) | Multiplicity propagation, parity and necessary band bounds given the recurrence and variation inputs |
| [RootStability](RootStability.lean) | Eventual equality of counts and simplicity of the perturbed roots under uniform convergence of functions and first derivatives |
| [ClockCounts](ClockCounts.lean) | Simultaneous necessary counts on every sufficiently late period, conditional on profile data |
| [Covariance](Covariance.lean) | Strict comparison and equality cases for a nonnegative mixing variable with mean one |
| [MomentCorrection](MomentCorrection.lean) | Two compactly supported corrections that preserve mass and first moment for an integrable complex tail with integrable first moment |
| [TailOffset](TailOffset.lean) | Negativity of the coefficient under explicit gamma recurrence, positivity and integrability hypotheses, and eventual suppression of a small oscillation |

See the [coverage map](docs/COVERAGE.md) and [exact hypotheses in Chinese](docs/LEAN.zh-CN.md). The general clock asymptotics, the two-term logarithmic expansion, and the realization direction of the crossing theorem remain outside the formal development.

## Reproduce the checks / 复验

Lean and mathlib are pinned to v4.19.0. With Elan, Git and Python 3.11 or newer, run the following in the repository root. 第一次构建需获取依赖。最后一行按模块重新检查，遇到警告、证明占位符或报告中超出所列范围的公理会失败。

~~~sh
lake exe cache get
lake build
lake env python scripts/verify.py
~~~

The [verification record](docs/verification.txt) lists the compiler version, module hashes and the axioms used by selected declarations. The recorded run invoked the Lean compiler directly with a local mathlib cache. Source hashes use UTF-8 and LF line endings. The checks of named declarations do not establish the physical interpretation of the definitions, priority of the paper or peer review.

For the numerical tests and PDF build, follow [paper/README.md](paper/README.md). See [AI assistance and review status](AI_DISCLOSURE.md).
