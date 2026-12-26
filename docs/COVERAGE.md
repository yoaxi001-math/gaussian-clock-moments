# Proof coverage / 逐定理验证索引

[Research draft / 英文论文](../paper/critical_moments.pdf) · [中文研究导读](RESULTS.zh-CN.md) · [形式化命题详解](LEAN.zh-CN.md) · [编译记录](verification.txt)

The numbering follows the 25-page draft. A row with a Lean link identifies a proved subresult or a proved implication. None of these rows certifies an entire numbered theorem about the underlying stochastic processes.

“部分”表示检查了一个子结论或带前提的推论。页码和编号取自仓库中的英文稿。未把一篇论文拆成多个独立的已证主定理来计数。

| Manuscript | Lean declarations / 已核验部分 | Remaining work / 仍依赖书面论证 |
|---|---|---|
| Lemma 1, Sec. 2 | Written proof only / 书面证明 | Gaussian quadratic form, finite moments and Tauberian transfer / 高斯二次泛函、矩有限性、Tauber 型转移 |
| Thm. 2, Sec. 3 | [`minimizer_iff`, `critical_pair`, `unique_scale`, `critical_plateau`, `finite_saturation`](../CriticalOrders.lean) | Determinant asymptotics, errors, integral and constants / 行列式渐近、误差、积分和常数 |
| Thm. 3, Sec. 3 | [`terminal_regimes`, `final_scale`](../CriticalOrders.lean) | Spectral compression and limiting tail determinant / 谱压缩与尾行列式极限 |
| Thm. 4, Sec. 4 | [`integer_endpoint`](../CriticalOrders.lean) | Double logarithm and next constant / 二重对数和次项常数 |
| Thm. 5, Sec. 4 | Written proof only / 书面证明 | Uniform limit in the order / 阶数变化下的一致展开 |
| Cor. 6, Sec. 4 | Written proof only / 书面证明 | Power-weighted limiting distribution / 幂加权极限分布 |
| Thm. 7, Sec. 5 | [`crossings_of_average`, `negative_of_zero_area`, `threshold_roots`](../SignTransfer.lean) | Endpoint signs, continuity and integral identities from the stochastic model / 模型推出端点符号、连续性和积分恒等式 |
| Thm. 8, Sec. 6, equations (6.1)–(6.6) | [`leading_cancel`, `harmonic_nonzero`](../Cancellation.lean) and [`stable_zeros`](../RootStability.lean) | Spectral shifts, sector estimates, inversion, identification of the gamma function / 谱位移、复半平面余项、反演和 Gamma 函数具体性质 |
| Thm. 8, necessity | [`multiplicity_le_variation`, `band_counts`](../CrossingCounts.lean) and [`eventual_band_counts`](../ClockCounts.lean) | Producing the profile data from the clocks, Fourier bounds, variation and local root recurrence / 从时钟得到极限轮廓、频率界、减变和局部根递推 |
| Thm. 8, realization | [`correct_moments`](../MomentCorrection.lean), [`strict_order`](../Covariance.lean), [`simple_of_saturation`](../CrossingCounts.lean) | Tail transforms, positivity of the perturbed density, orthogonal polynomial construction and splitting / 尾变换、密度保正、正交多项式与分裂构造 |
| Thm. 9, Sec. 6.1 | [`coefficient_negative`, `suppression`](../TailOffset.lean) and [`matern_parameters`](../Cancellation.lean) | Two-scale limit, identifying the coefficient and the Matérn determinant / 双尺度极限、偏移系数识别和 Matérn 行列式 |
| Sec. 7 | [Numerical checks / 数值检验](../paper/README.md) | Diagnostic examples, outside the Lean proofs / 示例不计入形式化证明 |

## How the pieces connect / 证明之间的关系

1. [`CriticalOrders`](../CriticalOrders.lean) starts with candidate exponents as real functions. It does not assume which branch minimizes them.
2. [`RootStability`](../RootStability.lean) obtains root brackets using continuity of the derivative at each simple zero. Compactness excludes additional roots off those brackets. The intermediate value theorem and Rolle’s theorem control existence and uniqueness.
3. [`ClockCounts`](../ClockCounts.lean) imports the stability and counting modules. The statement quantifies over periods and produces one pair of counts valid on **all** sufficiently late periods. It takes the profile limits, zero encodings and specified harmonic estimates as inputs.
4. The covariance and moment lemmas verify two steps in the converse construction. They do not establish existence of a stationary Gaussian field with each prescribed crossing pair.

## What was run / 实际复验方式

Lean 4.19.0 and the available mathlib v4.19.0 cache were used on Windows. The [verification script](../scripts/verify.py) compiles all listed modules into a fresh temporary directory, checking local dependencies before the joint theorem. It requests warnings as errors, checks for proof placeholders, and records the selected `#print axioms` results. See the [record](verification.txt) for names, axiom dependencies and LF-normalized source hashes.

本地通过已编译的 mathlib 依赖直接调用 Lean。没有把此记录标成 GitHub 托管运行。标准公理清单只描述声明的逻辑依赖。一个定理可以只用标准公理，同时仍然带有很强的前提。
