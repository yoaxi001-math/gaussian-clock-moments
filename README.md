# Critical moments and order reversals for clocks driven by squared Gaussian fields

## 平方高斯场驱动的随机时钟：临界矩与排序反转

在随机变化的光强下，累计到指定光量的时间与探测到第一个光子的时间有什么联系？本项目研究两个等待时间的高阶矩。英文稿推导了矩的临界阶、整数光滑度下的二重对数修正，以及协方差严格有序时两类矩差的变号与交叉次数。

**研究方向**　应用概率与数学物理。关键词包括平稳高斯过程、二次泛函、Cox 过程、反时钟、谱渐近、光子计数、Lean 4。

**验证范围**　部分形式化。24 个模块通过 Lean 4.19 严格编译，127 个选定声明只依赖标准公理。Lean 已从标准正态边缘与路径条件推出平方场的若干性质，证明封顶首达时钟的矩转移、Gamma 级数的变换、带谱条件的长窗积分判据、二重对数积分、临界阶的极点抵消，以及从变阶展开到均匀分布的弱收敛。交叉计数中的频率上下界和偶性已证明，仍需验证从协方差得到的谱渐近、余项、Gamma 平滑减变性和全部计数对的实现。研究稿未经同行评审。

[英文论文 PDF](paper/critical_moments.pdf) · [中文研究导读](docs/RESULTS.zh-CN.md) · [逐定理验证范围](docs/COVERAGE.md) · [带频率界的计数定理](SturmHurwitz.lean) · [验证记录](docs/verification.txt) · [数学课题目录](https://github.com/yoaxi001-math/math-projects)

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

This is a **partial formalization**. The [theorem-by-theorem map](docs/COVERAGE.md) pairs the checked implications with the remaining mathematical work. The [Chinese notes](docs/LEAN.zh-CN.md) spell out the assumptions and proof strategies.

| Manuscript topic | Proof files | Result and hypotheses |
|---|---|---|
| Finite observation windows | [NormalFields](NormalFields.lean), [ClockIntegrals](ClockIntegrals.lean), [FirstPassage](FirstPassage.lean), [ExponentialClock](ExponentialClock.lean) | Normal marginals give the unit second moment and almost sure nonzero values at each fixed time. For regular paths, the capped hitting time and an independent exponential threshold yield the two moment identities under the prescribed sampling law. |
| Spectral transform | [GammaProduct](GammaProduct.lean), [SpectralLaw](SpectralLaw.lean) | A nonnegative summable spectrum gives almost sure convergence of the Gamma series. Equality in law with that series gives the determinant transform. |
| Long windows | [LongWindow](LongWindow.lean) | Under eigenvalue bounds, the finite-rank flux integral converges exactly for $p<\alpha N$ and diverges logarithmically at equality. A separate growth condition handles infinite rank. |
| Critical orders | [CriticalOrders](CriticalOrders.lean) | Minimizers, transition orders, plateaus and terminal regimes of the candidate exponent family |
| Integer endpoint | [LogEndpoint](LogEndpoint.lean), [MellinLimit](MellinLimit.lean) | Double logarithm and constant from a two-kernel decomposition. Cancellation of the Mellin poles at fixed scale under moment conditions. |
| Critical window | [CriticalWindow](CriticalWindow.lean), [WindowLaw](WindowLaw.lean), [WeightedMeasure](WeightedMeasure.lean) | Given the specified moment expansions, the power-weighted pushforward is eventually a probability law converging weakly to the uniform distribution on $[0,1]$. |
| Change of sign | [SignTransfer](SignTransfer.lean), [ClockIntegrals](ClockIntegrals.lean) | Zero area and continuity from the field assumptions. Existence of distinct roots conditional on signs at the ends and a negative flux difference somewhere. |
| Cancellation and offset | [Cancellation](Cancellation.lean), [GammaFactors](GammaFactors.lean), [TailOffset](TailOffset.lean) | Actual Gamma and Beta factors, a negative tail coefficient given moment and parameter conditions, and suppression under a small oscillation bound |
| Roots on late periods | [RootStability](RootStability.lean), [CrossingCounts](CrossingCounts.lean), [ClockCounts](ClockCounts.lean) | Stability of simple zeros and propagation of multiplicities under specified local recurrence and variation conditions |
| Frequency bounds | [HarmonicBounds](HarmonicBounds.lean), [SturmHurwitz](SturmHurwitz.lean) | Distinct-root upper bound, parity for simple zeros, and the lower bound from vanishing low frequencies. `fourier_band_counts` combines these with profile convergence and the remaining recurrence and variation inputs. |
| Realization ingredients | [Covariance](Covariance.lean), [MomentCorrection](MomentCorrection.lean) | Strict comparison for mixtures, and two corrections preserving mass and first moment |

The main gaps are the spectral representation of the field, the uniform asymptotics and inversion, the Gamma smoothing argument controlling sign changes, and the construction of all allowed crossing pairs. The written draft is the reference for those arguments.

## Reproduce the checks / 复验

Lean and mathlib are pinned to v4.19.0. With Elan, Git and Python 3.11 or newer, run the following in the repository root. 第一次构建需获取依赖。最后一行按模块重新检查，遇到警告、证明占位符或报告中超出所列范围的公理会失败。

~~~sh
lake exe cache get
lake build
lake env python scripts/verify.py
~~~

The [verification record](docs/verification.txt) lists the compiler version, module hashes and the axioms used by selected declarations. The recorded run invoked the Lean compiler directly with a local mathlib cache. Source hashes use UTF-8 and LF line endings. The checks of named declarations do not establish the physical interpretation of the definitions, priority of the paper or peer review.

For the numerical tests and PDF build, follow [paper/README.md](paper/README.md). See [AI assistance and review status](AI_DISCLOSURE.md).
