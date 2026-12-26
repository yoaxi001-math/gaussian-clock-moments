# 形式化命题与前提

[中文导读](RESULTS.zh-CN.md) · [完整验证索引](COVERAGE.md) · [源文件与编译记录](verification.txt)

每个小节说明对应的 Lean 声明从什么条件推出什么结论。定理编号沿用[英文稿](../paper/critical_moments.pdf)。这里的数值与书面证明分开记录。

## 第 2 节的高斯边缘与谱级数

[`NormalFields.lean`](../NormalFields.lean) 使用 mathlib 的 `gaussianReal 0 1`。`normal_second` 先用标准正态矩母函数 $e^{t^2/2}$ 的非零性得到指数矩可积，再对零点求二阶导数得到 $\mathbb E X^2=1$。`normal_nonzero` 用对 Lebesgue 测度的绝对连续性排除零点原子。若 $d>0$，每个坐标联合可测、几乎必然路径连续、每一时刻边缘为标准正态，则 `normalFields` 生成下文的 `UnitFields`，`regular_normal` 得到强度路径的正则性。此处只用单时刻边缘。不同时间的相关结构对完整的谱表示依然关键。

[`GammaProduct.lean`](../GammaProduct.lean) 和 [`SpectralLaw.lean`](../SpectralLaw.lean) 的命名空间为 `GaussianClocks.GammaProduct`。

1. `gamma_laplace`、`gamma_mean` 从单位速率 Gamma 分布的密度积分得到 $\mathbb E e^{-cY}=(1+c)^{-a}$ 与 $\mathbb E Y=a$，其中 $a>0,c\ge0$。`finite_laplace` 用独立性给出的乘积测度和有限维 Fubini 公式求和的变换。
2. 对非负可求和权重 $w_i$，`spectral_summable` 由 $\sum_i\mathbb E|w_iY_i|=a\sum_i w_i<\infty$ 得到随机级数几乎处处绝对收敛。`spectral_product` 用 $\log(1+s w_i)\le s w_i$ 证明乘积收敛至正数。
3. `series_laplace` 用支配收敛交换极限和期望。`laplace_of_spectral_law` 只要求 $X$ 与这个独立 Gamma 级数同分布，可定义在不同概率空间上。对每个固定的 $s\ge0$ 得到

$$
\mathbb E e^{-sX}=\left(\prod_i(1+s w_i)\right)^{-a}.
$$

还需从协方差算子的特征展开推出 $I_t$ 与对应的级数同分布。这里没有假设各个 $t$ 下的级数共享一组坐标。

## 引理 1，长窗积分判据

[`LongWindow.lean`](../LongWindow.lean) 的命名空间为 `GaussianClocks.LongWindow`。

* `tail_iff`、`small_integrable` 与 `window_iff` 证明，对于可测的 $w$，若 $0\le w(t)\le1$ 对所有 $t>0$ 成立，并且 $Lt^{-q}\le w(t)\le Ut^{-q}$ 对 $t\ge1$ 成立且 $L>0$，则对 $p>0$，$pt^{p-1}w(t)$ 在 $(0,\infty)$ 可积当且仅当 $p<q$。`critical_log` 给出临界阶截断积分的显式对数双边界。
* `Spectrum` 假设 $N$ 个可测特征值函数在 $t>0$ 满足 $0\le\lambda_i(t)\le t$，且在 $t\ge1$ 满足 $\prod_i\lambda_i(t)\ge ct^N,\ c>0$。`determinant_bounds` 和 `inverse_bounds` 从有限乘积 $D(t)=\prod_i(1+s\lambda_i(t))$ 推出 $s^Nct^N\le D(t)\le(1+s)^Nt^N$ 及其负幂界，$s,\alpha>0$。
* `finite_rank_iff` 将 $w=D^{-\alpha}$ 代入得到充要条件 $p<\alpha N$。`finite_rank_critical_log` 和 `finite_rank_critical_diverges` 证明 $N>0,\ p=\alpha N,\ T\ge1$ 时

  $$
  p(1+s)^{-\alpha N}\log T
  \le \int_1^T pt^{p-1}D(t)^{-\alpha}\,dt
  \le p(s^Nc)^{-\alpha}\log T,
  $$

  并证明该积分随 $T\to\infty$ 趋于正无穷。
* `infinite_rank_integrable` 假设可测 $D$ 在正半轴满足 $D\ge1$，且对每个自然数 $j$ 都有常数 $L_j>0$ 使得 $t\ge1$ 时 $D(t)\ge L_jt^j$。选取 $j>p/\alpha$ 后推出对任意正阶 $p$ 均可积。

尚需独立建立从平稳高斯场到这些谱假设的推导、平方场的谱表示，以及严格阈值概率的双边估计。本模块没有验证 Karamata 定理或精确渐近常数。

## 第 2 节与定理 7 的随机时钟恒等式

文件 [`ClockIntegrals.lean`](../ClockIntegrals.lean)，命名空间 `GaussianClocks.ClockIntegrals`。复用 [`SignTransfer.lean`](../SignTransfer.lean) 的中值定理与符号引理。Lean 4.19.0 和 mathlib 4.19.0 在 `-DwarningAsError=true` 下通过，九项 `#print axioms` 仅列出 `propext`、`Classical.choice`、`Quot.sound`。

### 从随机变量到积分恒等式

令 $X,Y$ 是可定义在不同概率空间上的非负可积实随机变量，$M_X(x)=\Pr(X<x)$ 且 $F_X(s)=\mathbb E e^{-sX}$。严格小于号与论文相同。事件的补集为 $X\ge x$，因此这一步允许分布包含原子。

* `tail_integrable`、`threshold_area` 和 `zero_area` 用层蛋糕公式证明 $M_X-M_Y$ 在正半轴绝对可积，且

$$
\int_0^\infty (M_X(x)-M_Y(x))\,dx=\mathbb E Y-\mathbb E X.
$$

  等均值时右端为零。计算先改写为两个可积尾函数之差，避免分别积分两个不衰减的分布函数。
* `flux_as_average` 对另一概率空间上的可测变量 $U$ 假设 $\Pr(U>u)=e^{-u}$ 对 $u\ge0$ 成立。用独立乘积空间上的事件 $X<U/s$ 和 Fubini 定理得到 $F_X(s)=\mathbb E M_X(U/s)$，其中 $s>0$。
* `threshold_continuous` 在正阈值处没有原子的条件下，用示性函数的支配收敛证明 $M_X$ 在正半轴连续。`flux_continuous` 从非负性证明 $F_X$ 在正半轴连续。

### 从平方场到有限观测窗

`UnitFields` 的输入为 $d$ 个联合可测实场 $Z_i(t,\omega)$，每个坐标几乎必然路径连续，每个固定时刻的二阶矩为 1，并有一个坐标在每个固定时刻几乎必然非零。最后一项允许例外路径依赖于时刻。这些条件不要求独立或高斯性。代码给出

$$
A(t,\omega)=\tfrac12\sum_{i=1}^d Z_i(t,\omega)^2,\qquad I_t(\omega)=\int_{(0,t]} A(u,\omega)\,du.
$$

1. `UnitFields.rate` 推出 $A$ 非负且各时刻均值为 $d/2$。`window_measurable`、`product_mean`、`window_fiber` 和 `window_mean` 验证联合可测性和可积性，再用 Fubini 得到 $\mathbb E I_t=dt/2$ 与 $\mathbb E I_V=d\,\mathbb E V/2$。$V$ 为非负可积的独立采样时间。
2. `window_zero_area` 对两个具有相同时刻平均强度、采用相同独立采时分布的过程，推出 $I_V$ 的两条严格分布函数之差绝对可积且积分为零。
3. `UnitFields.regular`、`window_strict`、`window_atomless` 和 `window_threshold_continuous` 交换“几乎处处时刻”和“几乎必然路径”的量词，证明 $I_t$ 几乎必然随 $t\ge0$ 严格增加。一条这样的路径每个水平至多命中一次。无原子采时律使 $I_V$ 无原子，因而分布函数连续。
4. `threshold_as_time_average` 与 `flux_as_time_average` 将乘积测度下的变换拆成每一时刻的分布函数和拉普拉斯变换，再对采时律积分。
5. `field_crossings` 直接连接 `SignTransfer`。两组同维平方场共用一个有界非负、无原子的独立采时律。若阈值差在正半轴两端均为正，通量差在某个正参数为负且充分大时为正，则阈值差有两个不同正根且中间某处为负，通量差有一个正根。积分为零及两个变换的连续性均由上述条件推出。

### 与原始时钟矩的关系

对论文使用的独立采时律 $\kappa$，给定 $\kappa([0,T))=1$ 且 $\kappa(( -\infty,u))=u^p/T^p$ 对 $0\le u\le T$ 成立。`sampled_survival` 证明对任意可测且取值于 $[0,T]$ 的随机时钟 $D$ 有

$$
\int \Pr(t<D)\,d\kappa(t)=\frac{\mathbb E D^p}{T^p}.
$$

`threshold_moment` 采用 $t<T$ 时的首达事件 $t<\tau_x\iff I_t<x$。`flux_moment` 采用 $t<T$ 时的无事件概率 $\Pr(t<W_s)=\mathbb E e^{-sI_t}$。由此得到严格分布函数和拉普拉斯变换等于论文两种时钟矩除以 $T^p$，允许时钟本身在 $T$ 处有原子。

### 从首达时刻的下确界推出事件公式

另一个文件 [`FirstPassage.lean`](../FirstPassage.lean) 消除了首达事件和时钟可测性作为前提的需要。命名空间为 `GaussianClocks.FirstPassage`，三项公理检查也只列出标准三公理。

* `first_spec` 以 $\inf(\{T\}\cup\{u\in[0,T]\mid g(u)\ge x\})$ 定义首达时刻。将 $T$ 加入候选集，未命中的路径也给出 $T$。对连续非降的 $g$，候选集为非空闭集，下确界属于其中。由此得到对一切 $0\le t<T$，首达时刻大于 $t$ 当且仅当 $g(t)<x$。
* `clock_spec` 在前述场条件下将 $g(t)=I_t(\omega)$ 代入，几乎必然地对所有 $t<T$ 同时成立。`clock_moment` 从每条路径上的采时积分出发，证明 $\tau_x^p$ 可积以及 $\mathbb E\tau_x^p/T^p=\Pr(I_V<x)$。该声明没有将 $\tau_x$ 的可测性或事件等价放进假设。

采时律的具体构造、一般 Cox 过程的生存公式以及定理 7 的端点符号仍需论证。代码没有从条件强度构造 Poisson 到达过程。零面积论证只需两个混合均值相等，没有进一步计算幂律采时的均值闭式。未断言根孤立、唯一或简单。

## 指数随机阈值、Cox 无事件概率及矩转移

[`ExponentialClock.lean`](../ExponentialClock.lean) 使用 [`FirstPassage.lean`](../FirstPassage.lean) 定义的封顶首达时刻，命名空间为 `GaussianClocks.ExponentialClock`。设 $s>0$、$T>0$，强度路径满足 `Regular`。在独立乘积空间上取可测的单位指数变量 $U$，其分布通过对每个 $u\ge 0$ 的生存概率 $\Pr(U>u)=e^{-u}$ 指定。代码构造

$$
W_s^*(\omega,\xi)=\tau_{U(\xi)/s}(\omega).
$$

* `all_levels` 取得不依赖于阈值的共同概率一事件。`path_survival` 对几乎每条路径同时给出所有 $0\le t<T$ 上的条件生存概率 $\Pr_\xi(W_s^*>t)=e^{-sI_t(\omega)}$。`survival` 对路径再积分得到无条件生存概率。
* `arrival_moment` 以 $[0,T)$ 上的独立采时律 $\Pr(V<u)=u^p/T^p$ 为输入，证明 $(W_s^*)^p$ 可积且 $\mathbb E[(W_s^*)^p]/T^p=\mathbb E[e^{-sI_V}]$。允许等待时间在 $T$ 有集中质量，生存公式只用于 $t<T$。
* `same_moment_of_survival` 另取一般概率空间上的可测封顶时钟 $W_s$，假设 $\Pr(W_s>t)=\mathbb E[e^{-sI_t}]$ 对 $0\le t<T$ 成立，证明两种等待时间的 $p$ 阶矩相同。`cox_threshold_average` 再用 Fubini 得到 $\mathbb E[W_s^p]=\mathbb E_\xi[\mathbb E_\omega(\tau_{U(\xi)/s}^p)]$。

对构造的 $W_s^*$，无事件公式是结论。对另取的时钟，无事件公式是前提。代码没有从点过程公理构造整条 Cox 计数过程，也没有讨论后续到达间隔。

## 二重对数与变阶窗长

[`LogEndpoint.lean`](../LogEndpoint.lean) 的命名空间为 `GaussianClocks.LogEndpoint`，处理正文第 4 节双核分解在 $r=0$ 的积分。对正可测随机变量 $U,V$，只要求 $\mathbb E|\log U|,\mathbb E|\log V|<\infty$，可以定义在不同概率空间上，也无需密度或独立性。

* `slice_integral` 通过微积分基本定理计算 $\int_{[a,b)}dy/y=\max(\log b-\log a,0)$，`average_slice` 用绝对可积性证明 Fubini 换序。
* `low_identity` 和 `high_identity` 给出
$$
\int_0^1\mathbb P\{U\le \kappa y\}\,\frac{dy}{y}=\mathbb E(\log\kappa-\log U)_+,\qquad
\int_0^\infty[\mathbb P\{y<V\}-\mathbf1_{y<1}]\,\frac{dy}{y}=\mathbb E\log V .
$$
* `low_limit` 使用 $|\log U|$ 控制截断余项。`double_log` 对任意 $A>0$，取 $\kappa=A\log\rho$，证明两积分之和减去 $\log\log\rho$ 收敛至 $\log A-\mathbb E\log U+\mathbb E\log V$。
* `double_log_of_split` 将结果转移到具有上述双核分解、余项趋于零的任一归一化时钟矩。双核分解仍是这个转移定理的显式输入。此文件没有把具体高斯场的谱估计、Gamma 与 Beta 随机变量的构造或特定对数矩的求值当作已证明步骤。

### 幂加权窗长的拉普拉斯变换

[`CriticalWindow.lean`](../CriticalWindow.lean) 的命名空间为 `GaussianClocks.CriticalWindow`。令 $L=\log\log\rho,\ r=\delta/L$。本文件直接使用式 (4.8) 两项构成的函数 `leading`。

* `inverse_moment_limit` 从 $Z>0$ 几乎处处且 $Z,Z^{-1}$ 可积推出 $\mathbb E Z^{-r}\to1$，用 $Z+Z^{-1}$ 支配。
* `remove_poles` 用 Gamma 递推和 $(A\log\rho)^{-r}=A^{-r}e^{-\delta}$ 消去发散的两个因子。`leading_limit` 对固定非零 $\delta$ 证明两项之和除以 $L$ 趋于 $\Phi(\delta)=(1-e^{-\delta})/\delta$。`phi_nonzero` 与 `phi_zero` 将它识别为 $\int_0^1 e^{-\delta u}\,du$，含零点连续取值。
* `weighted_ratio` 从实际积分出发，用幂加权平均得到变阶矩比。`weighted_transform_limit` 对每个实数 $\delta$ 证明
$$
\frac{\mathbb E\!\left[W^{p_*}\exp\left(-\delta\frac{-\log(\rho W^m)}{L}\right)\right]}{\mathbb E W^{p_*}}\longrightarrow\Phi(\delta).
$$
条件是正的窗长、非零共同归一化因子、零点的二重对数展开及每条非零变阶曲线上的两项展开与加性余项趋零。具体地，`scaled` 表示 $D(\rho)\rho^r\mathbb E W^{p_*+mr}$，首达矩取 $D=\rho^\beta(\log\rho)^\alpha/H$，阈值矩再乘 $\Gamma(1+\beta)$。`clock_multipliers` 证明解开式 (4.7) 归一化所需的两个因子在 $r\to0$ 时均趋于 1。使用 `weightedLT` 作为概率平均时，需要矩有限及加权分母正。下文单独证明由变换得到依分布收敛的步骤。

### 式 (4.8) 的可去奇点

[`MellinLimit.lean`](../MellinLimit.lean) 的 `moment_derivative` 采用 $Z>0$ 几乎处处以及 $Z,Z^{-1}$ 可积这组充分条件。在 $|r|<1/2$ 中，导数的绝对值由 $2(Z+Z^{-1})$ 控制。由积分号下求导得 $M'(0)=-\mathbb E\log Z$，其中 $M(r)=\mathbb E Z^{-r}$。`regular_eq` 先将两项之和乘以 $r$ 消去极点，`regular_deriv` 再使用 $\Gamma'(1)=-\gamma_{\rm E}$。对固定正数 $\alpha,A,S$，`endpoint_constant` 得到

$$
\lim_{r\to 0}\left[\Gamma(r)M(r)+(AS)^{-r}\frac{\Gamma(\alpha+r)\Gamma(-r)}{\Gamma(\alpha)}\right]
=\log S+\log A-2\gamma_{\rm E}-\frac{\Gamma'(\alpha)}{\Gamma(\alpha)}-\mathbb E\log Z .
$$

这是固定 $S$ 下关于 $r$ 的双侧极限。它与 `double_log` 的积分论证互补。两者都没有给出 $S\to\infty$ 且 $r$ 随之变化时原始时钟余项的一致估计。

## 由变换收敛推出均匀分布的弱收敛

[`WindowLaw.lean`](../WindowLaw.lean) 的命名空间为 `GaussianClocks.WindowLaw`，依赖 [`CriticalWindow.lean`](../CriticalWindow.lean)。已证明针对任意实数测度族 $\mu_t$ 的判据。若对每个固定实数 $d$，指数测试函数在充分大的 $t$ 可积且
$$
\int_{\mathbb R}e^{-dx}\,d\mu_t(x)\longrightarrow\Phi(d)=\int_0^1 e^{-du}\,du,
$$
则对每个有界连续实函数 $f$，都有
$$
\int_{\mathbb R} f(x)\,d\mu_t(x)\longrightarrow\int_0^1 f(u)\,du.
$$
这一结论由 `weak_from_laplace` 给出。它不要求 $\mu_t$ 在极限之前具有紧支集。

1. `polynomial_test` 用有限次线性运算得到任意 $p(e^{-x})$ 的积分收敛。
2. `growth` 和 `approximation` 用 Weierstrass 定理在 $[e^{-1},1]$ 上逼近 $y\mapsto f(-\log y)$。区间外的误差由 $C(e^{-nx}+e^{n(x-1)})$ 控制，先固定多项式再选足够大的 $n>0$。
3. `tail_bound` 证明这两个指数项对均匀分布的积分之和至多 $2/n$。`weak_uniform` 将逼近误差传到整个实轴。
4. `weighted_law` 具体调用 `CriticalWindow.weighted_transform_limit`。它把幂加权时钟的变阶展开和表示该分布的指数积分等式作为输入，直接给出所有有界连续测试函数的收敛。尚待形式化的部分包括从高斯协方差推出时钟的变阶展开，以及验证该展开中的常数。下一模块补上对加权测度的构造。

## 幂加权概率测度和实际窗长分布

[`WeightedMeasure.lean`](../WeightedMeasure.lean) 使用命名空间 `GaussianClocks.WeightedMeasure`。给定概率空间 $(\Omega,\nu)$，窗长 $W_\rho$ 可测且几乎处处正。定义
$$
X_\rho=-\frac{\log(\rho W_\rho^m)}{\log\log\rho},\qquad
P_\rho=(X_\rho)_*\left(\frac{W_\rho^{p_*}}{\mathbb E_\nu W_\rho^{p_*}}\,\nu\right).
$$
这是 Lean 中 `withDensity` 和 `Measure.map` 的实际组合。

* `Admissible.moment_pos` 证明有限的归一化矩严格为正。`law_probability` 证明 $P_\rho$ 的总质量为 1。`law_integral` 给出可测实测试函数的积分恒等式。
* `law_transform` 把 $P_\rho$ 的指数积分识别为先前定义的幂加权拉普拉斯变换。`transform_integrable` 根据变阶矩的有限性证明该积分可积。
* `weak_weighted_law` 直接调用 `WindowLaw.weighted_law`，从而不再需要将推前测度与幂加权积分的对应作为前提。假定归一化矩在零点及每个固定非零 $\delta$ 的 $r=\delta/\log\log\rho$ 曲线上有论文给出的展开，则对每个有界连续实函数 $f$，有 $\int f\,dP_\rho\to\int_0^1 f(u)\,du$。

* `clock_limit` 进一步证明，无需另外假定每个所用变阶矩最终可积。归一化比值的极限严格为正，而 Lean 的 Bochner 积分在不可积时定义为零，因此在这些渐近展开的条件下可推出最终可积。该定理同时给出推前测度最终为概率测度以及全部有界连续测试函数的收敛。

高斯场的归一化矩展开仍是显式前提。对具体场尚须从协方差出发建立相关谱估计和一致余项。

## 临界阶与幂次选择

文件为 [`CriticalOrders.lean`](../CriticalOrders.lean)，命名空间为 `GaussianClocks.Orders`。对应论文光滑、分数与整数正则性三种情形的主幂次比较。

令 $a=\alpha>0$，$p\ge0$ 可为任意实数。定义 $C_k=ak^2$，候选幂次为
$$
 E_k(p)=ak+\frac{p-C_k}{2k+1}.
$$
相邻幂次的差恰为
$$
 E_k-E_{k+1}=\left(\frac1{2k+1}-\frac1{2k+3}\right)(p-C_{k+1}).
$$
由此可逐段比较所有更早与更晚的幂次。

- `branch_exists` 给出半开区间覆盖。`adjacent_tie_iff` 证明相邻候选相等恰在 $p=C_{k+1}$。
- `minimizer_iff` 证明 $E_k$ 在所有自然数指标中取得最小值，当且仅当 $C_k\le p\le C_{k+1}$。`unique_interior` 处理开区间内的唯一极小值。`critical_pair` 证明 $p=C_{k+1}$ 时恰有 $k,k+1$ 两个最小指标，最小值是 $a(k+1)$。
- `terminal_regimes` 对 $N=k+1$ 的末段 $aN+w(p-C_N)$ 处理 $w<1/(2N-1)$ 的情形。低于临界点时末段高于最后一条光滑段，等于临界点时恰与之并列，超过后严格低于所有 $j<N$ 的光滑段。`finite_saturation` 对应 $w=0$，`final_scale` 对应 $w=1/m,\ m>2N-1$。
- `integer_endpoint` 在 $m=2n+1$ 时证明 $b=(p-C_n)/m$ 与 $a$ 的大小关系完全由 $p$ 与 $C_{n+1}$ 决定，在等号处 $E_n=a(n+1)$。

还有一层从对数窗长到候选幂次的优化。令 $t=s^{-u}$，把行列式的第 $j$ 个单项式近似为 $s^{j-uj^2}$。连同矩的权重，每个单项式对应一条直线
$$
 L_j(u)=aj+(p-aj^2)u.
$$
`Bounds a p u q` 表示任意自然数 $j$ 都满足 $L_j(u)\le q$。`mode_dominates` 证明只要近邻的两个条件成立，第 $k$ 项就支配所有项。`bound_at_scale`、`envelope_lower` 和 `unique_scale` 证明，在 $C_k<p<C_{k+1}$ 时所有直线的上包络仅在 $u=1/(2k+1)$ 取得最小值 $E_k(p)$。`critical_plateau` 证明在 $p=C_{k+1}$ 时最小值 $a(k+1)$ 对应的所有尺度恰好构成闭区间 $[1/(2k+3),1/(2k+1)]$。

本模块的输入是幂次的具体实数表达式。应用到原始时钟还需从高斯协方差推出行列式各阶的幂次、积分支配、极限交换、首项常数以及临界处所需的积分分解。幂次并列本身不能推出对数修正。

## 定理 7 的符号传递与零点存在性

文件 [`SignTransfer.lean`](../SignTransfer.lean)。命名空间 `GaussianClocks.SignTransfer`。记 $M=\Delta M$，$F=\Delta F$。

* `negative_of_zero_area` 采用正文的面积论证。假设 $M$ 在正半轴可积、积分为零，且在 $(0,d)$ 严格为正，其中 $d>0$。若 $M$ 在正半轴处处非负，其支集包含一个正长度区间，积分便严格为正。因此存在 $x>0$ 使 $M(x)<0$。
* `negative_of_average` 给出独立论证。假设 $U>0$ 几乎处处，在某个 $s>0$ 有 $F(s)=\int M(U/s)\,d\mu<0$。若 $M$ 处处非负，平均值也非负，产生矛盾。该步骤适用于一般正测度。指数随机阈值是满足平均恒等式时的一种应用。
* `threshold_roots` 在 $M$ 正半轴连续、两端严格为正、中间某点严格为负时，给出 $0<a<x<b$，其中 $M(a)=M(b)=0$ 且 $M(x)<0$。`flux_root` 从 $F$ 在正半轴连续、某个 $s>0$ 处为负且充分大时为正，推出 $s$ 右侧存在零点。`crossings_of_average` 合并平均法和上述两条零点结论。

上文的 `ClockIntegrals` 与 `NormalFields` 给出了连续性、均值和零面积恒等式的充分条件。端点符号仍需单独证明。结论包含有序正负号见证及不同零点的存在性，没有断言零点孤立、简单或唯一。

## 抵消阶系数与复谐波

文件 [`Cancellation.lean`](../Cancellation.lean)，命名空间 `GaussianClocks.Cancellation`。对应式 (5.3)、(6.1)、(6.4) 前的系数计算、式 (6.6) 和第 6.1 节的 Matérn 示例。

* `bracket_factor` 证明把 $p=p_c$ 代入后，括号 $b_z k_z-A_z(\alpha-k_z)$ 等于

$$
\frac{A_z(z-m)((z-1)(m-1)+4\alpha)}{(m-1)(z+3)} .
$$

* `leading_cancel` 对 $m>3$ 和任意前置函数证明 $K_m=0$。`bracket_ne_zero` 则证明在 $\operatorname{Re}z>m>3$、$\alpha>0$、$c_z\ne0$ 时，括号严格非零。
* `gap_formula`、`eps_lt_gap`、`k_strip` 推出 $0<\operatorname{Re}k_{z_j}<\alpha$。只需 $0<\varepsilon\le\omega(m-3)/m$ 便足以证明这一步代数结论，允许等号并不意味着定理 8 的交叉分类可延伸到边界。
* `harmonic_nonzero` 对所有自然数 $j$ 和实数 $\beta$，在 $\alpha>0,m>3,p_c>0,a>0$ 及上述 $\varepsilon$ 条件下，证明非零 $c_{z_j}$ 对应的通量、阈值系数均非零。取 $c_{z_j}=1$ 即得 $D_j$ 与 $D_j/\Gamma(\alpha+k_{z_j})$ 的非零性。**显式前提**为函数 $\Gamma$ 在开右半平面无零点。Beta 因子按 Gamma 商定义，实部条件及复幂的非零性均由 Lean 检查。
* `matern_parameters` 在 $d=6,m=4$、$c=1/2,C=1/3$ 下核算 $p_c=6,a_2=1/12,\omega=2,\varepsilon_*=1/2,\lambda=3/2,Q_*=9/2$ 及尾迹表达式的值 $1/105$。

[`GammaFactors.lean`](../GammaFactors.lean) 的 `actual_harmonic_nonzero` 已经直接调用复 Gamma 函数在右半平面的非零性。`beta_factor` 和 `beta_factor_nonzero` 验证了 Beta 积分、Gamma 商及其非零性。`mellin_factor` 给出谐波所用的 Gamma 积分。谱迹识别、Matérn 协方差展开及负偏移渐近式仍待验证。

## 定理 8 中有限计数部分的 Lean 验证

文件 [`CrossingCounts.lean`](../CrossingCounts.lean)，命名空间 `GaussianClocks.Crossings`。仅导入 `Std`。使用 Lean 4.19.0 运行 `lean -DwarningAsError=true CrossingCounts.lean` 通过。

**表示。** 一个列表对应一个圆周上的全部不同零点，每项 $m$ 表示该零点的重数为 $m+1$。列表长度是不同零点数 $D$，`total` 求总重数 $Z$，`variation` 求奇重零点数 $V$。`across` 从给定符号经过各个零点，遇奇重根便翻转。`cyclic_even` 由走完一圈后符号不变证明 $V$ 为偶数。

**局部前提。** 对 $y_h=S_{A+h}P$，`Step` 约定下一层零点可以分为三类。第一类是上一层每个重根减一阶后保留的根，第二类是各条相邻零点间开弧上的根，每条开弧的根会使符号翻转，第三类允许有额外根。给出的是不交分解，最后允许置换。当上一层没有根时可以将全部新根列为额外根。将该前提应用于实际函数须依靠论文中伽马递推和泰勒展开。

**验证的推理。** 用 $C_d$ 表示每个重数截断到 $d+1$ 后的总数。代码证明 $C_{d+1}(y_h)\le C_d(y_{h+1})$，并对层数归纳。每个声明的输入与结论如下。

| 声明 | 输入与结论 |
|---|---|
| `multiplicity_chain` | 给定逐步 `Step` 及 $Z(y_0)\le d+1$，推出 $Z(y_0)\le D(y_d)\le V(y_{d+1})$。文稿可用 $d=2J$。 |
| `multiplicity_le_variation` | 给定逐步 `Step` 和所有 $h\ge1$ 时 $V(y_h)\le V(P)$，推出 $Z(y_0)\le V(P)$。这里深度由初始列表计算，无需预先给定次数上界。 |
| `simple_of_saturation` | 再给定 $V(P)\le V(y_0)$，推出 $y_0$ 的每一个零点均简单。这是文稿中分裂输入重根前的推理。 |
| `band_counts` | 给定逐步 `Step`、后续层的减变、两轮廓符号闭合与简单性、$2k\le V(y_0)$ 和 $Z(P)\le2J$，得到 $D(y_0)=2r$、$D(P)=2n$ 及 $k\le r\le n\le J$。 |

这个模块仍假设了角向零点编码、减变和给定频带下的变号界。零点稳定性与部分系数推导在其他模块中单独证明。

四项 `#print axioms` 均只使用 Lean 标准逻辑公理。前两项列出 `propext` 和 `Quot.sound`，后两项另有 `Classical.choice`。

## 定理 8 中混合协方差的严格排序

文件 [`Covariance.lean`](../Covariance.lean)，命名空间 `GaussianClocks.Covariance`。Lean 4.19.0 与 mathlib 4.19.0 编译通过。

对实数轴上支撑于非负半轴、坐标可积且均值为 1 的任意概率测度 $\mu$，令 $R_M(h)=\int \exp(-h^2u/2)\,d\mu(u)$。定理 `mixture_comparison` 证明 $e^{-h^2/2}\le R_M(h)$，且等号成立当且仅当 $h=0$ 或 $u=1$ 几乎处处成立。定理 `strict_order` 对非零间隔和非退化混合给出论文所需的 $0<e^{-h^2/2}<R_M(h)$。证明直接使用指数函数的切线、等号条件、积分的保序和相等判据。混合密度的非负性、归一化、谱渐近等仍须由构造另行保证。两个声明的 `#print axioms` 均仅用 `propext`、`Classical.choice`、`Quot.sound`。

## 定理 8 中保持质量和一阶矩的扰动

文件 [`MomentCorrection.lean`](../MomentCorrection.lean)，命名空间 `GaussianClocks.MomentCorrection`。Lean 4.19.0 与 mathlib 4.19.0 编译通过。

给定复值函数 $g$，假设 $g$ 和 $u g(u)$ 在实轴上 Lebesgue 可积，记它们的两个积分为 $A,B$。定理 `correct_moments` 证明

$$
\tilde g(u)=g(u)+(B-5A/2)\mathbf 1_{[1,2)}(u)+(3A/2-B)\mathbf 1_{[2,3)}(u)
$$

满足 $\tilde g$ 和 $u\tilde g(u)$ 均可积且两个积分为零。`block_mass` 与 `block_moment` 证明两段常值补偿的积分与一阶矩，包括从微积分基本定理求得的坐标积分。因此这部分可用于任意截断位置的实、复谐波。论文特定幂尾的可积性及 $A,B$ 的具体闭式尚未形式化。这些声明的 `#print axioms` 结果仅包含 `propext`、`Classical.choice`、`Quot.sound`。

## 从简单零点到真实函数的零点

[RootStability.lean](../RootStability.lean) 中的 `GaussianClocks.Stability.stable_zeros` 是一般实分析定理。在闭区间上，令 $f$ 连续、导函数连续，零点有限，所有零点都在内部且导数非零。给定一族最终连续的函数 $g_i$，若 $g_i$ 和它的一阶导数分别一致收敛到 $f$ 和 $f'$，则最终 $g_i$ 与 $f$ 的零点个数完全相同，且 $g_i$ 的零点均在内部且简单。零点集合可以为空。

Lean 从导数连续性和非零性构造每个根的异号端点区间。若两个对应于不同轮廓根的区间重叠，它们之间会有一段覆盖两个根、导数处处非零的区间，与 Rolle 定理矛盾。紧集上远离零的正下界排除扰动后新增的根。介值定理与 Rolle 定理给出每段恰有一根。

[ClockCounts.lean](../ClockCounts.lean) 中的 `GaussianClocks.eventual_band_counts` 连接连续分析和有限计数。输入包括两个轮廓与函数族在同一周期上的 `Profile` 数据、列表递推、减变、最低频率变号下界和次数上界。输出给出与期数无关的 $r,n$，满足 $k\le r\le n\le J$。从某一期开始，每一期的两组函数均只有内部简单零点，个数分别为 $2r$ 和 $2n$。

这些前提没有由高斯协方差自动生成。第 6 节中的谱渐近、阈值反演和全部次数对的构造目前仍需阅读论文。

## 定理 8 的谐波上下界

[`HarmonicBounds.lean`](../HarmonicBounds.lean) 和 [`SturmHurwitz.lean`](../SturmHurwitz.lean) 的命名空间均为 `GaussianClocks.HarmonicBounds`。取 $\beta>0$，考察实值轮廓

$$
f(t)=\sum_{j=0}^J\operatorname{Re}\!\left(c_j e^{-ij\beta t}\right),
\qquad a\le t\le a+2\pi/\beta,\quad f(a)\ne0.
$$

以下结论使用精确的复指数、实数导数和有限求和。

* `roots_bound` 证明零点集有限，互异零点数至多 $2J$。令 $z=e^{i\beta t}$，则 $2z^J f(t)$ 可写成次数至多 $2J$ 的非零复多项式。去掉非零左端点后，$t\mapsto z$ 在剩余区间单射。此上界允许重根，但只数互异点。
* `even_of_simple` 对两端值相同、零点有限且都在内部的实 $C^1$ 函数证明简单零点数为偶数。证明依次隔离最左零点，利用非零导数保证函数值异号穿越和区间上的介值性质归纳追踪符号。`makeProfile` 对上述实三角多项式构造 `ClockCounts` 所需的数据，导出连续可微性、零点有限性、端点条件及符号闭合。
* `sturm_hurwitz` 证明若所有根简单且 $j<k$ 时 $c_j=0$，则互异零点数至少为 $2k$。记零点集为 $S$，构造 $Q(t)=\prod_{x\in S}\sin(\beta(x-t)/2)$。在一周期内，$f(a)f(t)Q(t)$ 非负，且在 $a$ 严格为正。若 $|S|<2k$，将每个正弦因子分解为两个半频指数项后，$fQ$ 中每个可能出现的频率都非零，绝对值小于 $N=J+|S|+1$ 倍基频。因此对从 $a$ 开始的 $N$ 个等距点求和，由几何级数公式必得零，与符号矛盾。这是连续正交积分之外的一条有限求和证明。
* `fourier_band_counts` 将两端估计接入实际零点稳定性定理，导出充分靠后每周期的交叉次数 $(2r,2n)$ 和 $k\le r\le n\le J$。输入保留两组 `Converges` 数据（起点非零、极限轮廓根简单、实际函数最终连续且函数与导数一致收敛）、通量轮廓低频系数为零、Gamma 递推的局部零点条件 `Step` 及后续轮廓的减变条件 `diminish`。无需另设交叉次数的频率上下界或偶数性。

这些声明没有从高斯协方差推导一致渐近式，也未完成 Gamma 平滑的减变证明、重根总重数的多项式上界或每对允许计数的协方差构造。

## 定理 9 的负偏移与振荡消失

[TailOffset.lean](../TailOffset.lean) 的 `reflected_positive` 从正半轴上的正性和 Gamma 递推两次推出 $1<\lambda<2$ 时 $\Gamma(-\lambda)>0$。[`GammaFactors.lean`](../GammaFactors.lean) 的 `actual_tail_negative` 用真实的 `Real.Gamma` 解除这两项假设。`exponent_strip` 从参数条件导出指数位于 $(1,2)$，`intermediate_moment` 从非负性、可测性和二阶矩有限推出所需的分数阶可积性。

`moment_positive` 对几乎处处非负、均值为正且所求幂可积的随机变量证明幂矩为正。`coefficient_negative` 合并这两步，证明在 $p,m,a>0$ 等条件下

$$
-\frac{p}{m}a^{-\alpha}\Gamma(-\lambda)\mathbb E Z^\lambda <0 .
$$

`suppression` 证明当 $f_i=K+w_i+o(1)$ 且最终 $|w_i|\le A<-K$ 时，最终 $f_i<0$。未形式化该展开从谱尾产生的过程，也未认证行列式积分给出的十进制数值。
