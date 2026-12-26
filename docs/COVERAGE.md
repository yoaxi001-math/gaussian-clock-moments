# Proof coverage / 逐定理验证索引

[Research draft / 英文论文](../paper/critical_moments.pdf) · [中文研究导读](RESULTS.zh-CN.md) · [形式化命题详解](LEAN.zh-CN.md) · [编译记录](verification.txt)

The numbering follows the 25-page draft. A row with a Lean link identifies a proved subresult or a proved implication. None of these rows certifies an entire numbered theorem about the underlying stochastic processes.

“部分”表示检查了一个子结论或带前提的推论。页码和编号取自仓库中的英文稿。未把一篇论文拆成多个独立的已证主定理来计数。

| Manuscript | Lean declarations / 已核验部分 | Remaining work / 仍依赖书面论证 |
|---|---|---|
| Sec. 2, spectral transform | [`gamma_laplace`, `finite_laplace`, `spectral_product`](../GammaProduct.lean), [`spectral_summable`, `laplace_of_spectral_law`](../SpectralLaw.lean) | Derive the Gamma series law of $I_t$ from the Gaussian covariance operator / 从高斯协方差算子推出谱级数同分布及迹条件 |
| Sec. 2, finite windows | [`normal_second`, `regular_normal`](../NormalFields.lean), [`clock_moment`](../FirstPassage.lean), [`path_survival`, `arrival_moment`, `cox_threshold_average`](../ExponentialClock.lean) | Power sampling law supplied. The independent exponential construction gives the void formula, a separately specified Cox clock must satisfy it / 给定幂律采时，未从点过程公理建立 Cox 无事件公式与 Palm 恒等式 |
| Lemma 1, Sec. 2 | [`finite_rank_iff`, `finite_rank_critical_log`, `infinite_rank_integrable`](../LongWindow.lean) | Spectral growth from Fourier minors, threshold probability bounds, Tauberian transfer / 从 Fourier 子式推导谱增长、阈值概率界和 Tauber 型转移 |
| Thm. 2, Sec. 3 | [`minimizer_iff`, `critical_pair`, `unique_scale`, `critical_plateau`, `finite_saturation`](../CriticalOrders.lean) | Determinant asymptotics, errors, integral and constants / 行列式渐近、误差、积分和常数 |
| Thm. 3, Sec. 3 | [`terminal_regimes`, `final_scale`](../CriticalOrders.lean) | Spectral compression and limiting tail determinant / 谱压缩与尾行列式极限 |
| Thm. 4, Sec. 4 | [`integer_endpoint`](../CriticalOrders.lean), [`double_log`, `double_log_of_split`](../LogEndpoint.lean) | Obtain the two integral kernels and the small remainder from the field, specialize their logarithmic means / 从原场得到双核分解、余项及对数矩取值 |
| Thm. 5, Sec. 4 | [`moment_derivative`, `endpoint_constant`](../MellinLimit.lean), [`leading_limit`, `clock_multipliers`](../CriticalWindow.lean) | Uniform expansion on compact sets of orders, identification and control of the tail variable / 紧阶区间上一致展开及谱尾随机变量的识别与控制 |
| Cor. 6, Sec. 4 | [`weighted_transform_limit`](../CriticalWindow.lean), [`weak_from_laplace`](../WindowLaw.lean), [`clock_limit`](../WeightedMeasure.lean) | Requires the endpoint expansion and expansions along each fixed nonzero scaled order, with the two regular factors tending to one / 给定端点与各条变阶曲线的展开及归一化因子极限，已推导幂加权分布弱收敛 |
| Thm. 7, Sec. 5 | [`threshold_roots`](../SignTransfer.lean), [`window_zero_area`, `window_atomless`, `field_crossings`](../ClockIntegrals.lean) | Endpoint signs and an intermediate negative flux difference for the specific covariance pair / 对指定协方差对证明端点符号和通量差在某处为负 |
| Thm. 8, Sec. 6, equations (6.1)–(6.6) | [`leading_cancel`](../Cancellation.lean), [`actual_harmonic_nonzero`, `mellin_factor`](../GammaFactors.lean), [`stable_zeros`](../RootStability.lean) | Spectral shifts, sector estimates, inversion and convergence of derivatives / 谱位移、复半平面余项、反演与导数收敛 |
| Thm. 8, necessity | [`band_counts`](../CrossingCounts.lean), [`eventual_band_counts`](../ClockCounts.lean), [`roots_bound`, `even_of_simple`](../HarmonicBounds.lean), [`sturm_hurwitz`, `fourier_band_counts`](../SturmHurwitz.lean) | Profile convergence, the local zero recurrence and variation under Gamma smoothing / 轮廓收敛、局部零点递推和 Gamma 平滑的减变性 |
| Thm. 8, realization | [`correct_moments`](../MomentCorrection.lean), [`strict_order`](../Covariance.lean), [`simple_of_saturation`](../CrossingCounts.lean) | Tail transforms, positivity of the perturbed density, orthogonal polynomial construction and splitting / 尾变换、密度保正、正交多项式与分裂构造 |
| Thm. 9, Sec. 6.1 | [`actual_tail_negative`](../GammaFactors.lean), [`suppression`](../TailOffset.lean), [`matern_parameters`](../Cancellation.lean) | Two-scale limit, identifying the tail law and the Matérn determinant / 双尺度极限、谱尾分布识别和 Matérn 行列式 |
| Sec. 7 | [Numerical checks / 数值检验](../paper/README.md) | Diagnostic examples, outside the Lean proofs / 示例不计入形式化证明 |

## How the pieces connect / 证明之间的关系

1. [`NormalFields`](../NormalFields.lean) supplies the moment and non-atom properties used in [`ClockIntegrals`](../ClockIntegrals.lean). The first-passage and exponential-clock files then work on finite observation windows. The spectral law of the integrated field is a separate input to [`SpectralLaw`](../SpectralLaw.lean).
2. [`CriticalOrders`](../CriticalOrders.lean) optimizes the candidate exponents. For the integer endpoint, [`LogEndpoint`](../LogEndpoint.lean) integrates the split kernels. [`MellinLimit`](../MellinLimit.lean) computes the removable value at fixed scale. Neither argument gives a uniform spectral remainder.
3. [`WeightedMeasure`](../WeightedMeasure.lean) constructs the power-weighted law. It derives eventual integrability and convergence against every bounded continuous real test function from the specified asymptotic expansions. The conclusion does not require a pre-limit support restriction to $[0,1]$.
4. [`SturmHurwitz`](../SturmHurwitz.lean) supplies the frequency bounds used in [`ClockCounts`](../ClockCounts.lean). Its lower bound uses a finite quadrature argument. Under the remaining hypotheses, one pair of counts works on every sufficiently late period. Constructing a Gaussian model for every pair remains open in Lean.

## What was run / 实际复验方式

Lean 4.19.0 and the available mathlib v4.19.0 cache were used on Windows. The [verification script](../scripts/verify.py) compiles all listed modules into a fresh temporary directory, scheduling local imports before their dependents. It requests warnings as errors, checks for proof placeholders, and records the selected `#print axioms` results. See the [record](verification.txt) for names, axiom dependencies and LF-normalized source hashes.

本地通过已编译的 mathlib 依赖直接调用 Lean。没有把此记录标成 GitHub 托管运行。标准公理清单只描述声明的逻辑依赖。一个定理可以只用标准公理，同时仍然带有很强的前提。
