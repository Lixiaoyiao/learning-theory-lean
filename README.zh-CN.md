<div align="center">

# 机器学习理论开放问题与 Lean 4 形式化

[![Lean 4.29.1](https://img.shields.io/badge/Lean-4.29.1-3b82f6?style=flat-square)](lean-toolchain)
[![Theorems Audited](https://img.shields.io/badge/Theorems_Audited-17%2C621_%C2%B7_0_sorry-10b981?style=flat-square)](docs/AUDIT_MAIN.txt)
[![Preprints](https://img.shields.io/badge/Preprints-9_Papers-6366f1?style=flat-square)](papers/)
[![License](https://img.shields.io/badge/License-MIT_%2F_CC--BY--4.0-64748b?style=flat-square)](LICENSES/README.md)

[English](README.md) · **简体中文** · [公开门面](PublicInterface/) · [覆盖范围与边界](docs/COVERAGE.md) · [勘误与对齐](docs/ERRATA.md)

</div>

---

**九篇 AI 辅助完成的机器学习理论预印本，其中两篇 COLT 官方开放问题已通过 Lean 4 机器验真（`17,621` 条定理，`0 sorryAx`）。**

两篇主打论文直接面向 **COLT 2008**（悬置 18 年的半空间学习问题）与 **COLT 2024**（学习理论直和七问），核心证明已在 Lean 4.29.1 中端到端验真。其余七篇以 PDF 预印本发布，分别回应 **COLT 2003**（Blum 均匀分布 Junta 难题）、**COLT 2022**（决策树恰当学习开放问题）、**COLT 2026**、**NeurIPS 2026** 以及确定性扩散采样、重尾优化与深层平均场 Transformer 中的前沿难题。

### 九篇结果一览

| # | 论文与源流 | 一句话看清结果 | 状态 |
| :---: | --- | --- | :---: |
| **1** | **[学习理论中的直和问题](papers/01_direct_sums_learning_theory.pdf)**<br><sub>COLT 2024 开放问题（Hanneke–Moran–Waknine）</sub> | **扫平直和七问，用 5 个点推翻 DS 次加性，并将 ZFC 独立性搬进 Lean。** 单任务 DS 维数为 `2`，合体平方升至 `5`（同时推翻原短文两条命题）；固定边际省样本问题经 Flypitch 证明独立于 ZFC。 | **Lean 4 已验真** |
| **2** | **[低秩割与不可知学习](papers/02_agnostic_low_rank_cuts.pdf)**<br><sub>COLT 2008 开放问题（Gopalan–Kalai–Klivans）</sub> | **终结 18 年指数瓶颈：半空间不可知学习压进 `poly(n, 1/ε)`，推理零查询。** 用前缀–后缀低秩矩阵链替代多项式回归与傅里叶搜索，并对有界读取 DNF 将精度从项数指数中剥离。 | **Lean 4 已验真** |
| **3** | **[确定性扩散采样何时可靠](papers/03_deterministic_diffusion_sampling.pdf)**<br><sub>DDIM / 概率流 ODE · Mirafzali & Marinescu (2026) 问题 III.3</sub> | **无需控制分数雅可比矩阵，一条 ReLU 路径预算拿下脱离环境维数的 `W₂` 收敛率。** 先证仅靠分数误差在圆周上必失效（覆盖 DDIM 与 PF-ODE），再在 `L = 1` 处刻画尖锐相变。 | PDF 预印本 |
| **4** | **[永不收敛方向的镜像流](papers/04_winding_mirror_flow.pdf)**<br><sub>隐式偏置 · Jacobs & Montúfar (NeurIPS 2026)</sub> | **损失归零、间隔收敛，权重方向却沿圆周旋转不止。** 在 `1 < p < 2` 证全员 KKT 驻点，却在 `p = 4/3` 的 33 维构造光滑严格凸可定义镜像势，打破“可定义即方向收敛”的经典图景。 | PDF 预印本 |
| **5** | **[重尾噪声下的 AdamW 速率分离](papers/05_adamw_heavy_tail_separation.pdf)**<br><sub>大模型优化 · Yu 等人 (2026) 开放问题</sub> | **重尾噪声下，AdamW 结构性慢于 SignSGD / Lion——以纯独立 IID 噪声将 Kim–Fan 速率缺口翻倍。** 单一共享稳定项 `ε_t` 无法兼顾多尺度噪声，常规动量下将速率下界下确界由 `(p − 1)/(2p)` 压至 `2(p − 1)²/[p(3p − 2)]`，即使看完梯度再调参仍成立。 | PDF 预印本 |
| **6** | **[ReLU 表示容量与 SGD 可达性](papers/06_relu_sgd_reachability.pdf)**<br><sub>COLT 2026 特邀开放问题 Q1（Feldman–Kamath–Srebro）</sub> | **网络装得下与 SGD 跑得到之间，横着 `2^{n/4}` 倍指数鸿沟。** 宽网络下正面证实低维线性表示猜想；同时证明同一小型 ReLU 网络能静态装下整族函数，而精确实数 SGD 无论取何步长均需指数算力。 | PDF 预印本 |
| **7** | **[深层平均场 Transformer 的训练陷阱](papers/07_mean_field_transformers_traps.pdf)**<br><sub>平均场动力学 · Herty & Liu (2026)</sub> | **共享权重的深层 Transformer，连扩散退火也洗不掉局部极小。** 构造正初始 NTK 光滑初值落入 Softmax 陷阱、旋转鞍点封死光滑逐头凸化，以及在任意固定扩散水平 `β ≥ 0` 下犹存的严格 `W₂` 局部极小值。 | PDF 预印本 |
| **8** | **[学习 Junta 中的独立性代价](papers/08_price_of_independence_juntas.pdf)**<br><sub>COLT 2003（Blum）· FOCS 2003（Bshouty 等人）· Vardi (2026)</sub> | **标准亚指数 LWE 下，`log n`-Junta 在均匀分布上依然难学——将独立样本与随机游走彻底分离。** 用 2 的幂次精确仿射传输把 9 个带噪 LWE 方程压成 1 个无噪均匀样本，并在稀疏奇偶性假设下刻画精确样本–时间与 `Θ((log n)²)` 成员查询阈值。 | PDF 预印本 |
| **9** | **[均匀分布下返回显式决策树的代价](papers/09_cost_of_returning_decision_tree.pdf)**<br><sub>COLT 2022 开放问题（Blanc–Lange–Qiao–Tan）</sub> | **即便允许均匀分布成员查询，交出一棵显式决策树在条件下依然困难。** 多项式时间恰当学习器将把 `k × k` 方格团压至 `2^{O(k)}` 并将任意宽度 SAT 压至次指数时间；同时刻画锐维数边界 `n = O(D)`、给出 `2^{O(D^{3/2})}` 新算法并封死自适应贪心路线。 | PDF 预印本 |

> [!NOTE]
> **AI 披露、机器审计与陈述审阅**
>
> 仓库中的九篇论文与两项 Lean 4 证明均产出于 AI 辅助科研与形式化流程（各 PDF 均附明确披露声明，排版为正式署名预印本）。
> - **审计数据：** **Lean 4.29.1 + mathlib v4.29.1** · **4,533 项 Lake 任务** · **17,621 条已审计声明，`0 sorryAx`** · **51 条公开陈述**已逐一打印公理依赖（[AUDIT_MAIN.txt](docs/AUDIT_MAIN.txt) · [AUDIT_A4.txt](docs/AUDIT_A4.txt)）。独立的 A.4 证明仅用 Lean 三条标准公理；有限 DS 证书使用的 `native_decide` 与位向量核验均已登记。
> - **形式化抓出的真实细节：** 迁移进 Lean 的过程暴露出若干微妙的测度论与谱边界问题（例如标签单点可测并不自动保证“标签相等”事件可测），全部整理于 [docs/ERRATA.md](docs/ERRATA.md)。
> - **欢迎审阅陈述本身：** Lean 保证证明相对已编码假设严密成立。欢迎通过 Issues 与 PR 对照论文和原题核查假设与陈述——从两份简短的 [`PublicInterface/`](PublicInterface/) 和 [docs/COVERAGE.md](docs/COVERAGE.md) 入手最快。

<details>
<summary>查看封版基线与发布验证的构建明细</summary>

- **封版基线：** 主工程 759 个 Lean 源文件 / 3,871 项 Lake 任务（11,800 条定理）+ 独立 624 模块 A.4 Flypitch 核验（5,821 条定理）= **17,621 条定理，`0 sorryAx`**。
- **完整发布验证（`scripts/verify.sh` / `verify.ps1`）：** 共 4,533 项 Lake 任务，覆盖基线、随库依赖、A.4 以及两份 `PublicInterface/` 公开门面（51 条导出陈述）。

</details>

---

## 1. 已通过 Lean 4 验真的两篇主打论文

### 论文 1 — When Learning Tasks Meet: Direct Sums for Risk, List Width, and Dimension

[预印本 PDF](papers/01_direct_sums_learning_theory.pdf) · [Lean 公开门面](PublicInterface/DirectSumsMain.lean) · [COLT 2024 原开放问题短文](https://proceedings.mlr.press/v247/hanneke24c/hanneke24c.pdf)

**完整打通 COLT 2024 直和七问并经 Lean 4 验真——包括 5 点上的 `DS(F) = 2 → DS(F ⊗ F) = 5` 超加性反例，以及经 Flypitch 核验的 ZFC 独立性。**

同时解决 `r` 个独立任务，总代价是线性相加，还是暗藏捷径或放大？这类直和问题是复杂性理论的经典母题。**COLT 2024** 上，Hanneke、Moran 与 Waknine 将其系统引入统计学习理论，提出七项开放问题。我们的 Lean 核验给出了两个打破直觉的结论：其一，普通 DS 维数严格超加——仅 **5 个输入点**（三个交叠二分六环、108 个函数）就令单任务维数 `2` 在独立平方中升至 `5`，并顺带推翻了原短文命题 2 与命题 3(2)；其二，固定边际下联合学习能否省样本**独立于 ZFC**，这一独立性本身也在 Lean 中完成机器核验（5,821 条定理，仅用三条标准公理）。

<p align="center">
  <img src="assets/ds_cycles.png" alt="五个输入点上三个二分六环与正重叠表实现 DS(F)=2 且 DS(F⊗F)=5" width="88%" />
  <br />
  <sub><em>5 点 108 函数的普通 DS 超加性构造（定理 7.1）：三个重叠二分六环将单任务维数按在 <code>DS(F) = 2</code>，而独立平方升至 <code>DS(F ⊗ F) = 5</code>，已由 Lean 4 核验。</em></sub>
</p>

| COLT 2024 条目 | 已核验结果与精确边界 |
| --- | --- |
| **§3.1** · 可实现风险 | **精确线性截断标度 `R_{H^r}(n) ≍ min(1, r R_H(n))`（定理 2.1）**，涵盖有限与无限 DS。<br><sub>*边界：* 独立因子整向量损失，训练行 IID（行内允许相关），允许有限样本几乎必然可实现。离散模型自动满足可容许性；一般可测假设可测单包含与单样本识别规则。</sub> |
| **Q1** · 固定输入边际 | **ZFC 下的联合省样本实例 + 正式 ZFC 独立性证明（定理 2.2、附录 A）。** 逐目标与联合 Borel 均给出渐近节省；固定边际 IID 分离陈述独立于 ZFC（随机实数标记圆 vs. CH 坍缩）。<br><sub>*边界：* 两种预测约定分别陈述；A.4 针对显式一阶 ZFC 闭句（可数分离生成族），仅用 Lean 三条标准公理。</sub> |
| **Q2** · 一致收敛 | **乘积图维数的锐对数增长 `Θ(rd log(2r))`（定理 4.1）**——在 `d = 1` 即达到——并匹配锐下端点 `max(d, r(d − 1))`。<br><sub>*边界：* 有限迹组合界无条件成立；一般测度一致偏差界假设损失可测且具可数逐点损失核心。</sub> |
| **Q3** · 不可知风险 | **无对数多类极小极大界 `min(1, DS(H)/n + √(Ndim(H)/n))` 与锐放大率 `min(r, √n)`（定理 3.1–3.2、推论 3.3）。** 单任务曲线一致的概念类可在乘积中分叉；最坏 Cayley 标架见证已在 Lean 内构造。<br><sub>*边界：* 一般可测风险界假设可测单包含与有限迹选择；放大率上界假设概念类及其幂满足可容许性。</sub> |
| **Q4** · PAC 列宽 | **精确乘法定律 `K(⊗ Hᵢ) = ∏ K(Hᵢ)`（定理 5.1(a)）**，覆盖任意有限个独立非退化异质因子。<br><sub>*边界：* 离散 PMF PAC 模型。</sub> |
| **Q5** · 压缩 → PAC | **精确谱刻画 `{ij : 1 ≤ i ≤ a, 1 ≤ j ≤ b}`（定理 5.1(b)）**，由边际压缩宽度 `a, b` 完全决定。<br><sub>*边界：* 离散 PMF 模型；见证为可数离散空间上的全定义类。</sub> |
| **Q6** · 四种维数 | **双因子线性缩放、`(2, 2) → 5` 超加性、精确极值 `M(1,b)=b+1`, `M(2,b)=b+3` 与跨秩阈值 `q = kℓ`（定理 4.1、命题 4.2、定理 6.1–6.2、7.1–7.2）。** 推翻 COLT 2024 命题 2 与 3(2)，给出锚定 Natarajan / Littlestone 精确式及高秩可加区。<br><sub>*边界：* 有限组合证书使用 `native_decide` 与位向量核验，见 [AUDIT_MAIN.txt](docs/AUDIT_MAIN.txt)。</sub> |

*保留的开放边界：* [COLT 2024 配套论文](https://proceedings.mlr.press/v247/hanneke24b/hanneke24b.pdf#page=27)附录 C 第 6 问独立**压缩宽度** `(2, 2) → 3`（一般端点已证锐），以及精确值 `M(3, 3) ∈ {7, 8}`。

---

### 论文 2 — Agnostic Learning Through Low-Rank Cuts: Halfspaces and Bounded-Read DNF

[预印本 PDF](papers/02_agnostic_low_rank_cuts.pdf) · [Lean 公开门面](PublicInterface/LowRankCutsMain.lean) · [COLT 2008 原开放问题短文](https://www.cs.utexas.edu/~klivans/q3a.pdf)

**终结悬置 18 年的 COLT 2008 半空间开放问题：在均匀布尔立方体上实现 `poly(n, 1/ε)` 不可知学习，推理阶段零查询。**

在任意标签噪声下逼近最优半空间，是计算学习理论自 Kearns–Schapire–Sellie (1994) 与 Kalai–Klivans–Mansour–Servedio (2008) 以来的标志性基准。**COLT 2008** 上，Gopalan、Kalai 与 Klivans 追问：允许成员查询后，半空间能否在 `poly(n, 1/ε)` 时间内完成不可知学习。18 年间，从经典 `L₁` 回归（`n^{O(ε⁻² log(1/ε))}`）到 De 等人（2026）的最新恰当学习器（`2^{O(ε⁻¹⁴ log(1/ε))}`），关于 `1/ε` 的指数项始终挥之不去。我们改从前缀–后缀割的矩阵几何切入：半空间真值表在每一刀割上都**近似低秩**，用两个随机前缀配同一共享后缀即可无偏估计局部协方差，将成员查询化为经典矩阵链 SVD 扫描，正面解决该问题并输出零查询独立预测器。

<p align="center">
  <img src="assets/low_rank_cuts.png" alt="共享后缀两查询协方差估计、保留前 K 个主方向与存储矩阵链独立预测器" width="88%" />
  <br />
  <sub><em>低秩割扫描流程（图 2）：(a) 两前缀共享一后缀，单位方差估计小协方差；(b) 保留前 <code>K</code> 个谱方向，跳过指数真值表；(c) 存储正交映射链，推理阶段零查询独立求值。</em></sub>
</p>

| 稿件条目 | 已核验结果与精确边界 |
| --- | --- |
| **定理 1.1** · 半空间不可知学习 | **以 `poly(n, 1/ε)` 串行时间解决 COLT 2008 半空间问题。** 对任意布尔目标以至少 `2/3` 概率达到 `OPT + ε`，**推理阶段零查询**。<br><sub>*边界：* 核验串行查询、随机位与位运算的渐近联合多项式结论；正文式 (8) 的具体常数指数不在本次发布的逐式对齐范围内（见 [ERRATA.md](docs/ERRATA.md)）。</sub> |
| **注记 3.2** · 半空间组合 | **推广至任意固定个数 `b` 个半空间的任意布尔组合**，保持联合 `poly(n, 1/ε)`。<br><sub>*边界：* 固定常量 `b` 端到端核验。</sub> |
| **定理 1.2** · 有界读取 DNF | **将 `1/ε` 从项数 `s` 的指数上剥离：** 未知至多 `k` 个坐标外读取至多 `r` 次的 `s` 项 DNF，代价为 `poly_r(n, s, 2^k) exp(O_r((1 + log(1/ε))²))`（复单位根标记 + 倾斜 `L⁴` 树求和）。<br><sub>*边界：* 计入规格化二进有理精度位长，覆盖零维常量情形。</sub> |
| **定理 2.2** · 通用框架 | **将逐割低秩封装为均匀立方体上的通用不可知学习原语**，结合 Feldman 固定边际提升。<br><sub>*边界：* 给定变量顺序与逐割秩-`R` 的 `L²` 逼近条件。</sub> |

*保留的开放边界：* COLT 2008 主问题（**一般多项式规模 DNF**）以及半空间的**恰当**联合多项式时间不可知学习仍然开放。

---

## 2. 其余七篇 AI 辅助预印本（仅 PDF）

> [!IMPORTANT]
> **当前状态：** 论文 3–9 目前仅提供 **PDF 预印本**，尚未经过 Lean 4 形式化或外部同行评议。以下摘要转述各自稿件的结论，欢迎独立检验与指正。

---

### 论文 3 — When Score Values Suffice for Deterministic Diffusion Sampling
[PDF（25 页）](papers/03_deterministic_diffusion_sampling.pdf) · *DDIM / 概率流 ODE · Mirafzali & Marinescu (2026) 问题 III.3*

**光靠分数误差小，确定性扩散采样仍会失真；加一条 ReLU 路径预算，即可绕开雅可比矩阵，拿到与环境维数无关的收敛率。**

- **历史背景：** 自 DDIM 与概率流 ODE（Song et al., ICLR 2021）成为快速扩散生成的主流以来，理论界一直卡在一个落差上：随机 DDPM 靠逐步加噪兜底，只需分数 `L²` 误差就能收敛；确定性采样沿自身轨迹外推，已有理论往往被迫假设分数雅可比矩阵同样准确（Mirafzali & Marinescu 2026 综述列为问题 III.3）。
- **核心结果：** 在固定圆周上，分数误差任意小仍会让任意 `N ≥ 2` 步 DDIM（定理 2）与光滑概率流 ODE（任意有限 `L^q` 误差归零、干净 `W₁ > 0.3169`，定理 3）产生常数级偏移。引入等距不变的 ReLU 路径预算 `B(f)` 后，内在覆盖指数为 `k` 的单位球数据达到**脱离环境维数**的 `W₂` 误差 `Õ_K(√(1 + k)(N⁻¹/⁶ + δ¹/¹⁰))`（定理 1、6，推论 7；另给免权重预算的匹配高斯平均采样器）。此外，纯 Lipschitz 控制受限于锐壁垒 `1/√log(1/δ)`（定理 8），而物理非扩张常数 `r Lip(f_r) ≤ L` 在 **`L = 1`** 处呈尖锐相变。
- **关键手法：** 高斯轨道 BV 斜率插值 + 无需对数凹的加权散度恒等式（`−∇² log p_r ⪯ I`），避开指数级 Lipschitz 乘积。

---

### 论文 4 — When Mirror Flow Keeps Turning: Hard-Margin Stationarity Without a Directional Limit
[PDF（31 页）](papers/04_winding_mirror_flow.pdf) · *隐式偏置 · Jacobs & Montúfar (NeurIPS 2026)*

**在亚二次镜像流中，损失可以归零、间隔可以收敛，参数方向却能沿着圆周永远旋转，不收敛到任何极限。**

- **历史背景：** 过参数化网络为何自然倾向最大间隔，是深度学习理论的核心命题。Soudry et al. (2018)、Lyu & Li (ICLR 2020) 与 Ji & Telgarsky (NeurIPS 2020) 确立了欧氏梯度流的经典结论：光滑可定义模型在指数损失下不仅逼近 KKT 点，而且收敛到唯一方向（呼应 Thom 梯度猜想）。**Jacobs & Montúfar（NeurIPS 2026）** 将其推至 `p ≥ 2` 的齐次镜像流，留下亚二次区间 `1 < p < 2` 待解。
- **核心结果：** 整个 `1 < p < 2` 区间内，归一化间隔收敛与所有聚点的 KKT 驻点性质依然成立（定理 2.1）；但方向收敛不再成立——在 `p = 4/3` 的 **ℝ³³** 中，存在全局光滑严格凸（`∇²R ≻ 0`）、o-minimal 可定义（非可分）的镜像势，使轨迹在双指数时钟（`log log t = 3 c^(-κ) + O(1)`）上沿嵌入圆周永不收口（定理 1.1）。同时划清方向收敛恢复的全部区间：固定二次正则、精确幂势、全部二维可定义平面流、一般线性倾斜与强凸范数打分。*（可分亚二次可定义镜像仍开放。）*
- **关键手法：** 紧致对偶单位球归约（命题 3.1）+ 四块 8 维球面 4-设计 + 精确 SDP 矩提升（`c¹⁰⁰ log det` 壁垒）+ Fenchel 共轭。

<p align="center">
  <img src="assets/winding_mirror_flow.png" alt="主块轨迹持续绕嵌入圆周旋转且时钟缩放距离收敛到 3^{1/p}" width="88%" />
  <br />
  <sub><em>没有方向极限的光滑可定义镜像流（论文 4，图 1）：(a) 在 <code>p = 4/3</code> 处，主块轨道在辅助块衰减归零的同时沿 KKT 嵌入圆周持续旋转；(b) 时钟缩放 <code>ℓ_p</code> 距离收敛至 <code>3^{1/p}</code>。</em></sub>
</p>

---

### 论文 5 — One Stabilizer, Two Noise Scales: Heavy-Tail Rate Separation for AdamW
[PDF（26 页）](papers/05_adamw_heavy_tail_separation.pdf) · *大模型优化 · Yu, Tao, Wan, Luo, & Zhang (2026) 开放问题*

**重尾噪声下，AdamW 结构性慢于 SignSGD 与 Lion——用逐坐标独立的 IID 噪声严格收紧 Kim & Fan (2026) 的下界，在全部 `1 < p < 2` 上将极限指数缺口翻倍。**

- **历史背景：** **AdamW**（Loshchilov & Hutter, ICLR 2019）是大语言模型预训练的默认优化器，而实证研究表明 LLM 训练梯度普遍服从重尾分布（仅具 `1 < p < 2` 阶矩，Zhang et al., NeurIPS 2020）。SignSGD 与 Lion 已在该设定下取得维数无关速率 `O(T^{-(p-1)/(3p-2)})`，Yu 等人（2026）由此追问 AdamW 能否通过调参追平；近期 Kim & Fan（2026）用共享符号的成对坐标给出了共享稳定项的 `Ω(T^{-(p-1)/(2p)})` 障碍。
- **核心结果：** 在批大小为 1、零权重衰减时，即便 `(γ_t, E_t)` 在观测当步随机梯度后自适应选取，差距依然显著扩大。在常规有序动量区 `0 ≤ β₁ ≤ β₂ < 1`，`O(T⁴)` 维下的单一固定目标与**逐坐标独立 IID** 加性噪声即可把下界指数下确界进一步压至 **`s_IID(p) = 2(p − 1)² / [p(3p − 2)]`**（定理 3.1）——在全区间将相对 SignSGD/Lion 的极限指数缺口翻倍（例如 `p = 3/2` 时将下界从 `T⁻¹/⁶` 收紧至 `T⁻²/¹⁵`，对照符号法 `T⁻¹/⁵` 缺口达 `1/15`；`p ↓ 1` 时按 `2(p − 1)²` 二次退化）。对反向动量 `β₁ > β₂`，借助守卫条件预言机在 `O(T⁷)` 维把 `(p − 1)/(2p)` 障碍推广到全部固定 `(β₁, β₂) ∈ [0, 1)²`（定理 3.2），且两条定理均推广至无限条件方差（推论 H.1）。
- **关键手法：** 固定总曲率与噪声预算（`Δ = 2, ‖L₀‖₁ = 3, ‖σ₀‖₁ = 2`）下的解耦三尺度分块复制（`D ≫ N ≫ 1`, `u₁ = 1 + δ`），令单一共享标量稳定项 `E_t` 无法兼顾不同尺度的坐标块。

---

### 论文 6 — What ReLU Networks Can Represent and What SGD Can Reach
[PDF（31 页）](papers/06_relu_sgd_reachability.pdf) · *COLT 2026 特邀开放问题 Q1（Feldman, Kamath, & Srebro）*

**宽网络下，分布无关 SGD 确实受限于低维线性表示；但静态表达容量与 SGD 可达预算之间，横着 `2^{n/4} / poly(n)` 倍的指数落差。**

- **历史背景：** 深度学习经 SGD 训练究竟在何种意义上超越线性模型，是核心理论难题。**Feldman、Kamath 与 Srebro（COLT 2026 特邀开放问题）** 指出已知分离均依赖特定输入分布，并在第 1 问中追问：分布无关的 ReLU SGD 学习是否必然蕴含 `dc(ℋ) ≲ ST`。
- **核心结果：** 固定深度 `d ≥ 8`、宽度 `m ≥ C_d(B⁴ + nB)`（`B = η m T`）时，答案肯定——分布无关 SGD 必导出维数 `O_d(nB) ≤ O'_d(ST)` 的精确共享线性表示，且区间非空（可学 `{±x_i}`，定理 4.1、命题 4.2）。另一面，`2^{⌊3n/4⌋}` 张布尔真值表可静态装入同一个 `S = O(n² 2^{n/2})` 权重的 ReLU 架构（静态仅需 `O_ε(n)` 样本），而精确实数 SGD 无论选何正常数步长 `η > 0`，均需 `ST = Ω(2^{3n/4} n^{1/4})`（定理 3.1、命题 3.2）；另附简洁 `TC⁰` 目标（命题 3.4）与有限状态奇偶舍入界（定理 5.1）。*（一般窄网络 Q1 仍开放。）*
- **关键手法：** 多项式符号模式计数 + 跨步长轴 `η ∈ (0, ∞)` 的单变量 Pfaffian 零点界。

---

### 论文 7 — Reachable Targets, Failed Training in Deep Mean-Field Transformers
[PDF（22 页）](papers/07_mean_field_transformers_traps.pdf) · *平均场理论 · Herty & Liu (2026) 第 10 节与注记 8.8*

**单层平均场注意力的全局收敛无法延续到共享权重的深层 Transformer——其中一道 `W₂` 局部极小，连任意固定强度的扩散退火也无法抹平。**

- **历史背景：** 平均场理论（Chizat & Bach, NeurIPS 2018；Mei–Montanari–Nguyen, PNAS 2018）揭示了宽浅层网络的全局收敛；Herty & Liu（2026）将其推进至单层平均场注意力，但在跨深度共享注意力头分布的连续深度 Transformer 上仅得局部结果，全局收敛由此成谜。
- **核心结果：** 以三种独立机制给出否定回答：（1）仅两个质量不等的标量 Token，活跃 Softmax 即令一片 `W_∞`-开集光滑初值（初始 NTK 严格为正）在存在零风险目标时仍收敛至正风险陷阱（定理 3）；（2）三维 `2π` 共振旋转导向次优鞍点，并严格排除任意光滑可逆逐头重参数化实现全局凸化（定理 5、推论 6）；（3）小权重衰减下存在严格非全局 `W₂` 局部极小值，在**每个固定扩散水平 `β ≥ 0`** 下持续存在（定理 7）。同时刻画全局收敛回归的两类条件：单调标量读出与大权重衰减主导曲率（命题 8、10，定理 9）。
- **关键手法：** 活跃 Softmax 二次响应抵消 + 均值与 Ornstein–Uhlenbeck 自由能精确解耦 + 累积方向核二次标度。

---

### 论文 8 — The Price of Independence in Learning Juntas
[PDF（27 页）](papers/08_price_of_independence_juntas.pdf) · *均匀分布困难性 · Blum (COLT 2003) · Bshouty 等人 (FOCS 2003) · Vardi (2026)*

**把均匀随机游走换成独立均匀样本，学习 `log n`-Junta 与决策树就在标准亚指数 LWE 假设下从多项式时间堕入计算不可行。**

- **历史背景：** Bshouty 等人（FOCS 2003）证明多项式规模决策树与 DNF 可由均匀随机游走高效学会；同年 **Blum（COLT 2003）** 提出著名开放问题：从独立均匀样本出发能否高效学习 `log n`- 或 `log log n`-Junta。Vardi（2026）在分布无关设定下给出了 LWE 困难性，但推进到独立无偏的均匀布尔立方体悬置了 23 年。
- **核心结果：** 在标准亚指数 LWE 假设（`H_β`, `β > 1/2`）下，不存在多项式时间学习器（即便允许非恰当学习）能从独立均匀样本学会 `⌊log n⌋`-Junta、`n` 叶决策树或 `n` 项 DNF；在 `H₁` 下连 `n^{o(log n / (log log n)²)}` 时间亦被排除，且成对相关性 `ρ = 2^{-⌊r^α⌋}` 呈现几乎贴合的 `2^{O(r^{1+α})}` 上界与 `2^{Ω(r^{1+α}/(log r)²)}` 下界（定理 2.1–2.2）。在另一条低噪稀疏奇偶性假设（`S`）下，`⌊log log n⌋`-Junta 与任意缓慢增长的决策树/DNF 均不可多项式时间学习；多项式样本外需且仅需 `Θ((log n)²)` 次成员查询（定理 4.1、推论 4.2）；不相交奇偶多数类在 `nˢ` 样本预算下的紧时间指数恰为 `max{√r, r/s}`（定理 3.1）。第 5 节进一步在二元 LPN 与平均情形交错伴随式译码猜想（`I`）下将一般 Junta 与 `n^{o(r)}` 时间关联。
- **关键手法：** 基于 `det = 1` 二次推入映射与随机剪切的 2 的幂次精确仿射传输（将 9 个带噪 LWE 方程压为 1 个无噪均匀样本，附录 C）、保多数二元基与 Neumann 级数平衡（第 3.1 节），以及解释算术构造为何止步于次线性指数的傅里叶见证壁垒（附录 E）。

---

### 论文 9 — The Cost of Returning a Decision Tree under the Uniform Distribution
[PDF（78 页）](papers/09_cost_of_returning_decision_tree.pdf) · *COLT 2022 开放问题（Blanc, Lange, Qiao, & Tan）*

**在均匀分布成员查询下预测一棵决策树只需多项式时间，但要求交出一棵显式决策树——即便允许输出规模任意多项式放大——也会把 `k × k` 方格团压到 `2^{O(k)}` 并把任意宽度 SAT 压到次指数时间。**

- **历史背景：** Kushilevitz & Mansour（1993）给出了均匀分布下带成员查询的决策树多项式时间*非恰当*学习算法；Blanc 等人（FOCS 2021）将恰当学习推进到近多项式时间 `n^{O(log log n)}` 并在 **COLT 2022** 正式提出开放问题：是否存在 `poly(n, s, 1/ε)` 时间的恰当学习器。此前困难性结果（Koch 等人, 2023, 2024）仅适用于分布无关模型。
- **核心结果：** 若存在多项式时间恰当学习器（允许输出树规模任意多项式增长），将直接导出 `k × k` 方格团的单侧随机 `2^{O(k)}` 搜索、二元 CSP 的 `2^{O(v log(2q)/log(2+v))}` 搜索以及带 `2^{o(N)}` 条任意宽度子句 SAT 的 `2^{o(N)}` 搜索，完全绕开固定宽度 ETH（定理 1.1）。在随机方格团假设（RGCH）下，平凡维数区间 `n = O(D)`（`D = log₂ s`）在误差 `1/s` 处对任意无界放大 `n ≤ D g(D)` 均严格尖锐（匹配 `2^{Θ(D log(2+n/D))}`，定理 1.2），且即使允许分支程序与共享状态，多项式时间学习器也无法同时保证误差 `1/s` 与 `O(D(log D)^C)` 期望输入探针数（推论 2.2）。算法侧通过相对少数质量剪枝在误差 `1/s` 下给出 `poly(n) 2^{O(D^{3/2})}` 恰当学习器（改进自 `2^{O(D²)}`），并在变量复现度 `r(T) = O(D/log D)` 时实现多项式时间（定理 1.3）。附录 K–S 以紧界 `Θ_β(D² u)`（一般）/ `Θ_β((Du)^{3/2})`（单调）及影响力加短证书联合下界封死了自适应贪心路线（定理 4.1、S.1）。*（固定常数误差 `ε₀` 在定理 D.1 中导出近似 CSP 后果；固定误差下能否直接推出方格团仍开放。）*
- **关键手法：** 无需对 DNF 项做联合界的单路径见证提取（引理 2.1）、纠删码批量恢复 + 互信息种子计数 + 淘汰赛败者标记计费（附录 B–E），以及多轮相对误差树拼接（附录 F–I）。

---

## 快速本地复现（Lean 4）

安装 [elan](https://lean-lang.org/lean4/doc/quickstart.html)、Git 和 Python 3.10+ 后，在仓库根目录运行验证脚本：

```bash
git clone https://github.com/Lixiaoyiao/learning-theory-lean.git
cd learning-theory-lean
bash scripts/verify.sh                     # Linux / macOS
pwsh -NoProfile -File ./scripts/verify.ps1 # Windows
```

首轮缓存就绪后可加 `--offline` 离线复跑。脚本会自动按 SHA-256 无损重组四分片 LRAT 证明证书、构建主工程与 A.4 独立核验、校对冻结哈希并打印 51 条公开陈述的公理依赖；内存紧张可先设 `LEAN_NUM_THREADS=2`。

## 仓库导航

| 路径 | 内容说明 |
| --- | --- |
| [`papers/`](papers/) | 全部 9 篇预印本 PDF（论文 1–9） |
| [`PublicInterface/`](PublicInterface/) | 2 份简明 Lean 4 公开门面（51 条导出陈述） |
| [`LeanPapers/`](LeanPapers/) | 封版主形式化 Lean 4 源码与有限证书 |
| [`verification/`](verification/) | 独立 A.4 ZFC 独立性证明（锁定 Flypitch） |
| [`docs/`](docs/) | [`COVERAGE.md`](docs/COVERAGE.md) · [`ERRATA.md`](docs/ERRATA.md) · [`AUDIT_MAIN.txt`](docs/AUDIT_MAIN.txt) · [`AUDIT_A4.txt`](docs/AUDIT_A4.txt) |
| [`scripts/`](scripts/) & [`assets/`](assets/) | 验证脚本、冻结哈希与 README 配图 |

## 引用与许可

引用本形式化归档仓库请用 [CITATION.cff](CITATION.cff)；引用具体数学结果请注明对应预印本 PDF、定理编号与核验所用的仓库版本。原创代码与 Lean 证明采用 [MIT](LICENSE) 许可证，原创文档与预印本采用 CC BY 4.0，锁定版本的 Flypitch 依赖保留 Apache-2.0（详见 [LICENSES/README.md](LICENSES/README.md)）。
