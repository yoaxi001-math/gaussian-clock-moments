# 形式化命题与前提

[中文导读](RESULTS.zh-CN.md) · [完整验证索引](COVERAGE.md) · [源文件与编译记录](verification.txt)

每个小节说明对应的 Lean 声明从什么条件推出什么结论。定理编号沿用[英文稿](../paper/critical_moments.pdf)。这里的数值与书面证明分开记录。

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

已验证的输入是幂次的具体实数表达式。尚需独立证明的分析步骤包括从高斯协方差推出行列式各阶的幂次、积分支配、极限交换、首项常数以及临界处的对数与二重对数因子。幂次并列本身不能推出对数修正。

## 定理 7 的符号传递与零点存在性

文件 [`SignTransfer.lean`](../SignTransfer.lean)。命名空间 `GaussianClocks.SignTransfer`。记 $M=\Delta M$，$F=\Delta F$。

* `negative_of_zero_area` 采用正文的面积论证。假设 $M$ 在正半轴可积、积分为零，且在 $(0,d)$ 严格为正，其中 $d>0$。若 $M$ 在正半轴处处非负，其支集包含一个正长度区间，积分便严格为正。因此存在 $x>0$ 使 $M(x)<0$。
* `negative_of_average` 给出独立论证。假设 $U>0$ 几乎处处，在某个 $s>0$ 有 $F(s)=\int M(U/s)\,d\mu<0$。若 $M$ 处处非负，平均值也非负，产生矛盾。该步骤适用于一般正测度。指数随机阈值是满足平均恒等式时的一种应用。
* `threshold_roots` 在 $M$ 正半轴连续、两端严格为正、中间某点严格为负时，给出 $0<a<x<b$，其中 $M(a)=M(b)=0$ 且 $M(x)<0$。`flux_root` 从 $F$ 在正半轴连续、某个 $s>0$ 处为负且充分大时为正，推出 $s$ 右侧存在零点。`crossings_of_average` 合并平均法和上述两条零点结论。

Lean 没有由高斯谱模型推出端点渐近、连续性、均值恒等式或零面积恒等式。这些是不同证明路线各自的输入。结论包含有序正负号见证及不同零点的存在性，没有断言零点孤立、简单或唯一。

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

这里没有形式化积分求值、解析延拓、Gamma 函数的零点理论、谱算子的迹与该表达式相等、Matérn 协方差展开或定理 9 的负偏移渐近式。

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

满足 $\tilde g$ 和 $u\tilde g(u)$ 均可积且两个积分为零。`block_mass` 与 `block_moment` 证明两段常值补偿的积分与一阶矩，包括从微积分基本定理求得的坐标积分。因此这部分可用于任意截断位置的实、复谐波。论文特定幂尾的可积性及 $A,B$ 的具体闭式尚未形式化。定理 `#print axioms` 仅用 `propext`、`Classical.choice`、`Quot.sound`。

## 从简单零点到真实函数的零点

[RootStability.lean](../RootStability.lean) 中的 `GaussianClocks.Stability.stable_zeros` 是一般实分析定理。在闭区间上，令 $f$ 连续、导函数连续，零点有限，所有零点都在内部且导数非零。给定一族最终连续的函数 $g_i$，若 $g_i$ 和它的一阶导数分别一致收敛到 $f$ 和 $f'$，则最终 $g_i$ 与 $f$ 的零点个数完全相同，且 $g_i$ 的零点均在内部且简单。零点集合可以为空。

Lean 从导数连续性和非零性构造每个根的异号端点区间。若两个对应于不同轮廓根的区间重叠，它们之间会有一段覆盖两个根、导数处处非零的区间，与 Rolle 定理矛盾。紧集上远离零的正下界排除扰动后新增的根。介值定理与 Rolle 定理给出每段恰有一根。

[ClockCounts.lean](../ClockCounts.lean) 中的 `GaussianClocks.eventual_band_counts` 连接连续分析和有限计数。输入包括两个轮廓与函数族在同一周期上的 `Profile` 数据、列表递推、减变、最低频率变号下界和次数上界。输出给出与期数无关的 $r,n$，满足 $k\le r\le n\le J$。从某一期开始，每一期的两组函数均只有内部简单零点，个数分别为 $2r$ 和 $2n$。

这些前提没有由高斯协方差自动生成。第 6 节中的谱渐近、阈值反演和全部次数对的构造目前仍需阅读论文。

## 定理 9 的负偏移与振荡消失

[TailOffset.lean](../TailOffset.lean) 的 `reflected_positive` 从正半轴上的正性和 Gamma 递推两次推出 $1<\lambda<2$ 时 $\Gamma(-\lambda)>0$。这里对满足这两条性质的函数证明推论，没有重新证明 Gamma 函数满足这些性质。

`moment_positive` 对几乎处处非负、均值为正且所求幂可积的随机变量证明幂矩为正。`coefficient_negative` 合并这两步，证明在 $p,m,a>0$ 等条件下

$$
-\frac{p}{m}a^{-\alpha}\Gamma(-\lambda)\mathbb E Z^\lambda <0 .
$$

`suppression` 证明当 $f_i=K+w_i+o(1)$ 且最终 $|w_i|\le A<-K$ 时，最终 $f_i<0$。未形式化该展开从谱尾产生的过程，也未认证行列式积分给出的十进制数值。
