<div align="center">

# 机器学习理论开放问题与 Lean 4 形式化

[![Lean 4.29.1](https://img.shields.io/badge/Lean-4.29.1-3b82f6?style=flat-square)](lean-toolchain)
[![Theorems Audited](https://img.shields.io/badge/Theorems_Audited-17%2C621_%C2%B7_0_sorry-10b981?style=flat-square)](docs/AUDIT_MAIN.txt)
[![Preprints](https://img.shields.io/badge/Preprints-7_Papers-6366f1?style=flat-square)](papers/)
[![License](https://img.shields.io/badge/License-MIT_%2F_CC--BY--4.0-64748b?style=flat-square)](LICENSES/README.md)

[English](README.md) · **简体中文** · [公开门面](PublicInterface/) · [覆盖范围与边界](docs/COVERAGE.md) · [勘误与对齐](docs/ERRATA.md)

</div>

---

本仓库收录了 **7 篇 AI 辅助完成的机器学习理论预印本**，覆盖统计学习理论、计算学习理论、扩散生成模型、深度学习隐式偏置、重尾优化与平均场 Transformer 动力学等方向上的公开难题。

其中两篇主打论文直接面向 **COLT 官方开放问题短文**——一道悬置 18 年的 **COLT 2008** 半空间学习问题，以及 **COLT 2024** 的学习理论直和七问——其核心定理已在 **Lean 4.29.1** 中完成端到端机器形式化核验（`17,621` 条已审计声明，`0 sorryAx`）。其余五篇目前以 PDF 预印本形式发布，分别回应 **NeurIPS 2026**、**COLT 2026** 以及扩散采样、大模型优化与平均场 Transformer 理论中提出的前沿开放问题。

### 七篇论文一览

| # | 论文与问题源流 | 核心结论 | 当前状态 |
| :---: | --- | --- | :---: |
| **1** | **[学习理论中的直和问题](papers/01_direct_sums_learning_theory.pdf)**<br><sub>COLT 2024 开放问题（Hanneke–Moran–Waknine）</sub> | 完整回应 COLT 2024 短文的全部七项问题：证明 PAC 列宽精确相乘与无对数多类不可知界，给出 5 点上的普通 DS 维数超加性反例（`DS(F) = 2`, `DS(F ⊗ F) = 5`）并修正原短文两条命题，借助 Flypitch 形式化证明固定边际联合节省独立于 ZFC。 | **Lean 4 已核验** |
| **2** | **[低秩割与不可知学习](papers/02_agnostic_low_rank_cuts.pdf)**<br><sub>COLT 2008 开放问题（Gopalan–Kalai–Klivans）</sub> | 解决悬置 18 年的均匀布尔立方体半空间成员查询问题，借助矩阵链 SVD 扫描给出联合多项式时间 `poly(n, 1/ε)` 算法且预测阶段零查询；并对有界读取 DNF 将精度 `1/ε` 从项数指数中分离。 | **Lean 4 已核验** |
| **3** | **[确定性扩散采样何时可靠](papers/03_deterministic_diffusion_sampling.pdf)**<br><sub>DDIM / 概率流 ODE 理论 · Mirafzali & Marinescu (2026) 问题 III.3</sub> | 证明仅靠分数函数误差小不足以保证确定性采样收敛（在圆周上对任意 DDIM 网格和光滑概率流 ODE 均给出常数 `W₁` 反例）；引入 ReLU 路径预算后恢复与环境维数无关的 `W₂` 收敛率，并刻画 `L = 1` 处的锐相变。 | PDF 预印本 |
| **4** | **[永不收敛方向的镜像流](papers/04_winding_mirror_flow.pdf)**<br><sub>隐式偏置理论 · Jacobs & Montúfar (NeurIPS 2026)</sub> | 证明亚二次视界 `1 < p < 2` 下所有方向聚点仍满足 KKT 驻点条件，但在 `p = 4/3` 的 ℝ³³ 中构造出光滑严格凸的可定义镜像势，使归一化权重在损失归零的同时沿嵌入圆周无限旋转，不收敛到任何单一方向。 | PDF 预印本 |
| **5** | **[重尾噪声下的 AdamW 速率分离](papers/05_adamw_heavy_tail_separation.pdf)**<br><sub>大模型优化 · Yu 等人 (2026) 开放问题</sub> | 否定回答 AdamW 能否在重尾噪声下追平 SignSGD / Lion：由于单一全局标量稳定项 `ε_t` 无法同时调节不兼容尺度的噪声，即便学习率与 `ε_t` 在观测当步梯度后自适应调整，AdamW 仍存在严格的多项式速率缺口。 | PDF 预印本 |
| **6** | **[ReLU 表示容量与 SGD 可达性](papers/06_relu_sgd_reachability.pdf)**<br><sub>COLT 2026 特邀开放问题 Q1（Feldman–Kamath–Srebro）</sub> | 在宽且固定深度的 ReLU 网络中正面证明所猜想的低维线性表示界；同时证明静态网络规模与精确 SGD 预算之间存在 `2^{n/4} / poly(n)` 的指数分离，且对任意正步长 `η > 0` 均成立。 | PDF 预印本 |
| **7** | **[深层平均场 Transformer 的训练陷阱](papers/07_mean_field_transformers_traps.pdf)**<br><sub>平均场动力学 · Herty & Liu (2026)</sub> | 证明单层平均场注意力的全局收敛不能推广至跨深度共享权重的连续深度模型：构造正初始 NTK 的活跃 Softmax 陷阱、阻断光滑逐头凸化的旋转鞍点，以及在任意固定扩散水平 `β ≥ 0` 下均持续存在的严格 `W₂` 局部极小值。 | PDF 预印本 |

> [!NOTE]
> **AI 使用披露、机器审计与开放审阅**
>
> 本仓库的全部七篇稿件与 Lean 4 形式化均通过 AI 辅助科研与形式化流程完成（各 PDF 均附明确披露声明，并排版为正式署名预印本）。
> - **核验概览：** 基于 **Lean 4.29.1 + mathlib v4.29.1** 完成 **4,533 项 Lake 构建任务**，累计审计 **17,621 条定理声明，`0 sorryAx`**，并打印了 **51 项公开门面定理**的公理依赖（[AUDIT_MAIN.txt](docs/AUDIT_MAIN.txt) · [AUDIT_A4.txt](docs/AUDIT_A4.txt)）。独立的 A.4 证明仅使用 Lean 三个标准公理；有限 DS 组合证书使用了 `native_decide` 与位向量核验，均已记录在主审计日志中。
> - **形式化发现的细节问题：** 将证明搬入 Lean 的过程暴露出若干真实的测度论与谱分析边界条件（例如标签单点可测并不自动保证“标签相等”事件可测），已整理于 [docs/ERRATA.md](docs/ERRATA.md)。
> - **欢迎独立审阅陈述本身：** Lean 保证证明相对已编码假设严格成立。欢迎通过 GitHub Issues 与 PR 对照论文和原题核查定理陈述及前提条件，建议从两份简短的 [`PublicInterface/`](PublicInterface/) 和 [docs/COVERAGE.md](docs/COVERAGE.md) 入手。

<details>
<summary>查看封版基线与发布验证的构建明细</summary>

- **封版基线：** 主工程 759 个 Lean 源文件 / 3,871 项 Lake 任务（11,800 条定理）+ 独立 624 模块 A.4 Flypitch 核验（5,821 条定理）= **17,621 条定理，`0 sorryAx`**。
- **完整发布验证（`scripts/verify.sh` / `verify.ps1`）：** 共 4,533 项 Lake 任务，覆盖基线、随库依赖、A.4 以及两份 `PublicInterface/` 公开门面（51 条导出陈述）。

</details>

---

## 1. 已通过 Lean 4 核验的两篇主打预印本

### 论文 1 — When Learning Tasks Meet: Direct Sums for Risk, List Width, and Dimension

[预印本 PDF](papers/01_direct_sums_learning_theory.pdf) · [Lean 公开门面](PublicInterface/DirectSumsMain.lean) · [COLT 2024 原开放问题短文](https://proceedings.mlr.press/v247/hanneke24c/hanneke24c.pdf)

**问题渊源：** “同时处理 `r` 个独立任务时，所需资源是按线性叠加，还是存在联合捷径或额外放大？”这类直和（Direct Sum）问题是计算复杂性与通信复杂性中的经典母题。**COLT 2024** 上，Hanneke、Moran 与 Waknine 将这一体系完整引入统计学习理论，系统提出了涵盖风险曲线、列表 PAC、样本压缩与组合维数的七项开放问题。

**核心进展：** 我们在 Lean 4 中系统回应了全部七项问题。其中两点尤为出乎既有直觉：其一，普通 Daniely–Shalev-Shwartz（DS）维数并不满足次加性——仅用 5 个输入点、三个交叠二分六环拼出的 108 函数概念类即可实现 `DS(F) = 2` 而 `DS(F ⊗ F) = 5`（同时推翻了 COLT 2024 原短文的命题 2 与命题 3(2)）；其二，固定输入边际下联合学习能否省样本这一问题**独立于 ZFC 公理体系**，这一结论也在 Lean 中通过锁定版本的 Flypitch 完成了形式化核验（5,821 条定理，仅用三条标准公理）。

<p align="center">
  <img src="assets/ds_cycles.png" alt="五个输入点上三个二分六环与正重叠表实现 DS(F)=2 且 DS(F⊗F)=5" width="88%" />
  <br />
  <sub><em>5 点 108 函数的普通 DS 超加性构造（定理 7.1）：三个重叠二分六环将单任务维数限制在 <code>DS(F) = 2</code>，而其独立平方达到 <code>DS(F ⊗ F) = 5</code>，已由 Lean 4 机器核验。</em></sub>
</p>

| COLT 2024 条目 | 已核验结论与适用边界 |
| --- | --- |
| **§3.1** · 可实现风险 | **线性截断标度 `R_{H^r}(n) ≍ min(1, r R_H(n))`（定理 2.1）**，涵盖有限与无限 DS 情形。<br><sub>*范围：* 独立因子与整向量损失，训练行 IID（行内允许相关），允许有限样本几乎必然可实现。可数离散模型自动满足可容许性；一般可测模型假设相应的可测单包含与单样本识别规则。</sub> |
| **Q1** · 固定输入边际 | **ZFC 下的联合节省实例与 ZFC 独立性证明（定理 2.2、附录 A）。** 逐目标与联合 Borel 模型均给出渐近节省；固定边际 IID 分离陈述独立于 ZFC（随机实数标记圆模型 vs. CH 坍缩模型）。<br><sub>*范围：* 两种预测约定分别陈述；A.4 针对一条显式一阶 ZFC 闭句（可数分离生成族），仅依赖 Lean 三个标准公理。</sub> |
| **Q2** · 一致收敛 | **乘积图维数的锐对数增长 `Θ(rd log(2r))`（定理 4.1）**——在 `d = 1` 即可达到——并匹配锐下端点 `max(d, r(d − 1))`。<br><sub>*范围：* 组合界在有限迹层面无条件成立；一般测度空间上的一致偏差界假设损失可测并具有可数逐点损失核心。</sub> |
| **Q3** · 不可知风险 | **无对数多类极小极大界 `min(1, DS(H)/n + √(Ndim(H)/n))` 与锐放大率 `min(r, √n)`（定理 3.1–3.2、推论 3.3）。** 单任务曲线完全相同的概念类可在乘积中分叉；最坏见证通过 Cayley 标架在 Lean 内显式构造。<br><sub>*范围：* 一般可测风险界假设可测单包含与有限迹选择；放大率上界比较假设概念类及其幂满足可容许性。</sub> |
| **Q4** · PAC 列宽 | **精确乘积公式 `K(⊗ Hᵢ) = ∏ K(Hᵢ)`（定理 5.1(a)）**，适用于任意有限个独立非退化异质因子。<br><sub>*范围：* 离散 PMF PAC 模型。</sub> |
| **Q5** · 压缩宽度到 PAC 列宽 | **精确谱刻画 `{ij : 1 ≤ i ≤ a, 1 ≤ j ≤ b}`（定理 5.1(b)）**，由边际压缩宽度 `a, b` 完全决定。<br><sub>*范围：* 离散 PMF 模型；实现构造采用可数离散域与标签集上的全定义类。</sub> |
| **Q6** · 四种组合维数 | **双因子线性缩放、`(2, 2) → 5` 超加性、精确极值 `M(1,b)=b+1`, `M(2,b)=b+3` 及跨秩阈值 `q = kℓ`（定理 4.1、命题 4.2、定理 6.1–6.2、7.1–7.2）。** 推翻 COLT 2024 命题 2 与命题 3(2)，给出锚定 Natarajan 与 Littlestone 精确式以及高秩可加区。<br><sub>*范围：* 有限组合证书使用 `native_decide` 与位向量核验，全部记录在 [AUDIT_MAIN.txt](docs/AUDIT_MAIN.txt)。</sub> |

*保留的开放问题：* [COLT 2024 配套论文](https://proceedings.mlr.press/v247/hanneke24b/hanneke24b.pdf#page=27)附录 C 第 6 问中，乘积**压缩宽度**的一般端点已证锐，但独立 `(2, 2) → 3` 压缩仍开放；普通 DS 维数极值 `M(3, 3)` 已缩小至 `{7, 8}`，精确值尚未确定。

---

### 论文 2 — Agnostic Learning Through Low-Rank Cuts: Halfspaces and Bounded-Read DNF

[预印本 PDF](papers/02_agnostic_low_rank_cuts.pdf) · [Lean 公开门面](PublicInterface/LowRankCutsMain.lean) · [COLT 2008 原开放问题短文](https://www.cs.utexas.edu/~klivans/q3a.pdf)

**问题渊源：** 不可知学习半空间——在标签允许任意噪声的前提下，找到误差逼近最优线性分类器的预测器——是计算学习理论自 Kearns–Schapire–Sellie (1994) 与 Kalai–Klivans–Mansour–Servedio (2008) 以来的标志性难题。**COLT 2008** 上，Gopalan、Kalai 和 Klivans 提出：在均匀布尔立方体上引入成员查询后，能否在联合多项式时间 `poly(n, 1/ε)` 内完成半空间的不可知学习。此后 18 年间，从经典 `L₁` 多项式回归（`n^{O(ε⁻² log(1/ε))}`）到 De、Mossel、Nadimpalli 与 Neeman（2026）最新的恰当学习器（`2^{O(ε⁻¹⁴ log(1/ε))}`），始终存在关于 `1/ε` 的指数壁垒。

**核心进展：** 本工作绕开多项式回归与重傅里叶搜索，转而利用前缀–后缀割的矩阵几何结构：按任意变量切分 `(x, y)` 展开时，半空间真值表在每一刀割上都近似低秩。通过抽取两个独立前缀配同一个共享随机后缀，我们构造出无偏且二阶矩有界的局部协方差估计量，把成员查询转化为经典张量列车 / 矩阵链 SVD 扫描，从而在 `poly(n, 1/ε)` 时间内正面解决 COLT 2008 半空间问题，且训练得到的预测器在推理阶段**无需再发起查询**。

<p align="center">
  <img src="assets/low_rank_cuts.png" alt="共享后缀两查询协方差估计、保留前 K 个主方向与存储矩阵链独立预测器" width="88%" />
  <br />
  <sub><em>低秩割扫描流程（图 2）：(a) 两个前缀共享一个随机后缀，以单位二阶矩估计小规模协方差；(b) 保留前 <code>K</code> 个谱方向，避免遍历指数规模真值表；(c) 保存正交转移映射链，支持零查询独立预测。</em></sub>
</p>

| 稿件条目 | 已核验结论与适用边界 |
| --- | --- |
| **定理 1.1** · 半空间不可知学习 | **以 `poly(n, 1/ε)` 串行时间解决 COLT 2008 半空间问题。** 对均匀立方体上任意布尔目标以至少 `2/3` 概率达到误差 `OPT + ε`，推理阶段零查询。<br><sub>*范围：* 核验串行查询、随机位与位运算的渐近联合多项式结论；正文式 (8) 给出的具体常数指数不在本次发布的逐式对齐范围内（见 [ERRATA.md](docs/ERRATA.md)）。</sub> |
| **注记 3.2** · 半空间布尔组合 | **推广至任意固定个数 `b` 个半空间的任意布尔组合**，保持联合 `poly(n, 1/ε)` 时间。<br><sub>*范围：* 对固定常量 `b` 端到端核验。</sub> |
| **定理 1.2** · 有界读取 DNF | **将 `1/ε` 从项数 `s` 的指数上分离：** 对未知至多 `k` 个枢纽坐标外读取至多 `r` 次的 `s` 项 DNF，给出 `poly_r(n, s, 2^k) exp(O_r((1 + log(1/ε))²))` 串行算法（结合复单位根标记与倾斜 `L⁴` 树求和）。<br><sub>*范围：* 串行模型计入规格化二进有理精度编码位长，并覆盖零维常量情形。</sub> |
| **定理 2.2** · 通用低秩割框架 | **将逐割低秩可逼近性封装为均匀立方体上的通用不可知学习框架**，结合 Feldman 固定边际提升给出统计与串行代价保证。<br><sub>*范围：* 给定变量顺序与逐割秩-`R` 的 `L²` 逼近条件。</sub> |

*保留的开放问题：* COLT 2008 短文的主问题——**一般多项式规模 DNF** 的联合多项式时间成员查询不可知学习——以及半空间的**恰当**联合多项式时间不可知学习仍然开放。

---

## 2. 其余五篇 AI 辅助预印本（仅 PDF）

> [!IMPORTANT]
> **当前状态：** 论文 3–7 目前仅提供 **PDF 预印本**，尚未经过 Lean 4 形式化或外部同行评议。以下摘要转述各稿件自身报告的结论，欢迎独立检验与指正。

---

### 论文 3 — When Score Values Suffice for Deterministic Diffusion Sampling
[PDF（25 页）](papers/03_deterministic_diffusion_sampling.pdf) · *扩散采样理论 · Mirafzali & Marinescu (2026) 问题 III.3*

- **问题背景：** 自 DDIM（Song et al., ICLR 2021）与概率流 ODE（Song et al., ICLR 2021）以来，确定性采样器因为免除了逐步噪声注入、大幅减少采样步数，已成为现代图像与视频扩散生成的主流方案。但理论收敛分析长期落后于随机 DDPM：缺少每步随机噪声提供的 Girsanov 机制后，已有确定性收敛界大多需要额外假设分数函数的雅可比矩阵也足够准确——这一核心理论缺口被 Mirafzali & Marinescu 在 2026 年的流与扩散模型综述中列为问题 III.3。
- **主要结论：** 论文首先证明，仅凭分数函数值误差小无法保证收敛：在固定圆周上，分数误差任意小仍可在任意步数 `N ≥ 2` 的 DDIM 网格（定理 2）以及光滑连续时间概率流 ODE“移动墙”（任意有限 `L^q` 误差趋零而干净 `W₁ > 0.3169`，定理 3）中产生常数级偏差。随后引入等距不变的 ReLU 权重路径预算 `B(f)`，对内在覆盖指数为 `k` 的单位球数据给出**与环境维数无关**的干净 `W₂` 收敛率 `Õ_K(√(1 + k)(N⁻¹/⁶ + δ¹/¹⁰))`（定理 1、6 与推论 7）；同时证明纯 Lipschitz 约束存在锐 `1/√log(1/δ)` 壁垒（定理 8），而物理非扩张条件 `r Lip(f_r) ≤ L` 在 `L = 1` 处呈现锐相变。
- **核心工具：** 高斯轨道上的有界变差（BV）斜率插值，配合不依赖对数凹假设的加权散度恒等式（`−∇² log p_r ⪯ I`），避免了指数级 Lipschitz 乘积累积。

---

### 论文 4 — When Mirror Flow Keeps Turning: Hard-Margin Stationarity Without a Directional Limit
[PDF（31 页）](papers/04_winding_mirror_flow.pdf) · *隐式偏置理论 · Jacobs & Montúfar (NeurIPS 2026)*

- **问题背景：** 过参数化神经网络为何在没有显式正则化时依然泛化良好，是深度学习理论的核心问题之一。自 Soudry et al. (2018)、Lyu & Li (ICLR 2020) 与 Ji & Telgarsky (NeurIPS 2020) 以来（并呼应实代数几何中的 Thom 梯度猜想），学界建立了欧氏梯度流在指数损失下的经典图景：只要模型光滑且 o-minimal 可定义，归一化参数不仅趋近硬间隔 KKT 集，而且收敛到唯一极限方向。**Jacobs & Montúfar（NeurIPS 2026）** 将这一结果推广至视界次数 `p ≥ 2` 的齐次镜像流，并留下亚二次区间 `1 < p < 2` 作为开放问题。
- **主要结论：** 论文证明在整个 `1 < p < 2` 区间内，归一化间隔收敛与方向聚点的 `ℓ_p` 硬间隔 Clarke KKT 驻点性质依然成立（定理 2.1）。但方向收敛本身不再成立：在 `p = 4/3` 的 **ℝ³³** 中，存在全局光滑严格凸（`∇²R ≻ 0`）、o-minimal 可定义（非可分）的镜像势与单一齐次打分函数，其指数损失轨迹在损失趋零的同时，归一化方向在双指数时间尺度（`log log t = 3 c^(-κ) + O(1)`）上沿嵌入圆周无限旋转（定理 1.1）。与此同时，论文补全了方向收敛恢复的完整边界——包括加入固定二次项、精确幂势、全部二维可定义平面流、一般位置线性倾斜与强凸范数打分函数。*（可分亚二次可定义镜像仍开放。）*
- **核心工具：** 紧致对偶单位球归约（命题 3.1）、四块 8 维球面 4-设计、精确 SDP 矩提升与 `c¹⁰⁰ log det` 光滑壁垒，以及 Fenchel 共轭。

<p align="center">
  <img src="assets/winding_mirror_flow.png" alt="主块轨迹持续绕嵌入圆周旋转且时钟缩放距离收敛到 3^{1/p}" width="88%" />
  <br />
  <sub><em>没有方向极限的光滑可定义镜像流（论文 4，图 1）：(a) 在 <code>p = 4/3</code> 处，主块轨道在辅助块衰减归零的同时沿 KKT 嵌入圆周持续旋转；(b) 时钟缩放 <code>ℓ_p</code> 距离收敛至 <code>3^{1/p}</code>。</em></sub>
</p>

---

### 论文 5 — One Stabilizer, Two Noise Scales: Heavy-Tail Rate Separation for AdamW
[PDF（25 页）](papers/05_adamw_heavy_tail_separation.pdf) · *大模型优化 · Yu, Tao, Wan, Luo, & Zhang (2026) 开放问题*

- **问题背景：** AdamW（Loshchilov & Hutter, ICLR 2019）是大语言模型预训练的默认优化器，而实证研究表明语言模型训练中的随机梯度常服从重尾分布，仅具备 `1 < p < 2` 阶有限矩（Zhang et al., NeurIPS 2020）。在同样重尾条件下，SignSGD、Lion 等符号法能够达到与维数无关的期望平均 `ℓ₁` 梯度范数速率 `O(T^{-(p-1)/(3p-2)})`。Yu 等人（2026）专门撰文提出开放问题：AdamW 能否通过调节学习率与分母稳定项 `ε_t` 达到相同速率。
- **主要结论：** 论文在批大小为 1、权重衰减为零的设定下给出否定回答。对任意 `1 < p < 2` 和任意固定动量 `(β₁, β₂) ∈ [0, 1)²`，AdamW 存在严格的多项式速率缺口——期望平均梯度范数下界为 `Ω(T⁻ˢ)`，覆盖下确界低至 `(p − 1)/(2p)` 的开区间（例如 `p = 3/2` 时覆盖任意 `1/6 < s < 1/5`，严格慢于符号法的 `1/5`），而且即使每一步的两个标量控制 `(γ_t, E_t)` 允许在观测当步随机梯度后自适应选取，该缺口依然成立（定理 3.1）。在常规有序动量区 `0 ≤ β₁ ≤ β₂ < 1` 中，`O(T⁴)` 维上的单一固定 IID 加性噪声分布即可实现同样分离（推论 3.2、命题 3.3）。
- **核心工具：** 在固定总曲率与总噪声预算（`Δ = 2, ‖L₀‖₁ = 3, ‖σ₀‖₁ = 2`）下构造三尺度分块复制（`D ≫ N ≫ 1`），使共享标量稳定项 `E_t` 无法同时适配不同尺度的坐标块。

---

### 论文 6 — What ReLU Networks Can Represent and What SGD Can Reach
[PDF（31 页）](papers/06_relu_sgd_reachability.pdf) · *COLT 2026 特邀开放问题 Q1（Feldman, Kamath, & Srebro）*

- **问题背景：** 经过 SGD 训练的深度神经网络究竟在什么意义上超越了固定线性特征模型。在 **COLT 2026 特邀开放问题**中，Feldman、Kamath 与 Srebro 指出目前已知的分离结果均依赖特定输入分布，并正式提出第 1 问：在分布无关设定下，由 `S` 参数全连接 ReLU 网络经 `T` 步 SGD 学成的概念类 `ℋ`，是否必然具有不超过 `O(ST)` 的共享线性表示维数复杂度 `dc(ℋ)`。
- **主要结论：** 在宽且固定深度的区间内（`d ≥ 8`，宽度 `m ≥ C_d(B⁴ + nB)`，`B = η m T`），论文正面证实了该蕴含：分布无关 SGD 学习必导出维数为 `O_d(nB) ≤ O'_d(ST)` 的精确共享线性表示，且该区间非空洞（可学习带符号坐标函数族 `{±x_i}`，定理 4.1、命题 4.2）。与此同时，论文揭示了静态表达能力与 SGD 可达性之间的指数分离：一族 `2^{⌊3n/4⌋}` 张布尔真值表可静态装入同一个仅含 `S = O(n² 2^{n/2})` 个权重的 ReLU 架构（静态学习仅需 `O_ε(n)` 样本），而精确实数 SGD 在任意正常数步长 `η > 0` 下均需要 `ST = Ω(2^{3n/4} n^{1/4})`，差距达 `2^{n/4} / poly(n)`（定理 3.1、命题 3.2）；并补充了简洁 `TC⁰` 目标（命题 3.4）与有限状态奇偶舍入边界（定理 5.1）。*（一般窄网络下的 COLT 2026 第 1 问仍开放。）*
- **核心工具：** 将多项式符号模式计数与步长连续统 `η ∈ (0, ∞)` 上的单变量 Pfaffian 零点界相结合。

---

### 论文 7 — Reachable Targets, Failed Training in Deep Mean-Field Transformers
[PDF（22 页）](papers/07_mean_field_transformers_traps.pdf) · *平均场理论 · Herty & Liu (2026) 第 10 节与注记 8.8*

- **问题背景：** 平均场分析（Chizat & Bach, NeurIPS 2018；Mei, Montanari, & Nguyen, PNAS 2018）揭示了宽浅层神经网络在梯度流下的全局收敛机理。Herty & Liu（2026）将全局收敛推广到单层平均场注意力模型，但在进入跨深度共享注意力头分布的连续深度 Transformer 后仅获得局部收敛结果，留下了无约束全局收敛是否成立的开放问题。
- **主要结论：** 论文通过三类机制否定回答了无约束全局收敛问题：（1）仅需两个质量不等的标量 Token，活跃非均匀 Softmax 即可在存在零风险目标的情况下产生一个 `W_∞`-开集的光滑密度盆地（初始 NTK 严格为正），收敛至正风险陷阱（定理 3）；（2）三维共振 `2π` 旋转导致有界轨迹收敛至次优鞍点，并严格排除任意光滑可逆逐头重参数化使景观全局凸化的可能（定理 5、推论 6）；（3）小权重衰减下存在严格非全局 `W₂` 局部极小值，且在每一个固定扩散水平 `β ≥ 0` 下持续存在（定理 7）。论文同时刻画了全局收敛恢复的两类条件：单调标量读出与大权重衰减主导曲率（命题 8、10，定理 9）。
- **核心工具：** 活跃 Softmax 二次响应抵消、均值与 Ornstein–Uhlenbeck 自由能的精确解耦，以及累积方向核的二次标度分析。

---

## 快速本地复现（Lean 4）

安装 [elan](https://lean-lang.org/lean4/doc/quickstart.html)、Git 和 Python 3.10+ 后，在仓库根目录运行验证脚本：

```bash
git clone https://github.com/Lixiaoyiao/learning-theory-lean.git
cd learning-theory-lean
bash scripts/verify.sh                     # Linux / macOS
pwsh -NoProfile -File ./scripts/verify.ps1 # Windows
```

首轮缓存就绪后可传入 `--offline` 跳过联网拉取。脚本会自动按 SHA-256 校验并无损重组四分片 LRAT 证明证书、构建主工程与 A.4 独立核验、检查冻结文件哈希并输出 51 项公开陈述的公理依赖。内存受限时，可先设置 `LEAN_NUM_THREADS=2`。

## 仓库导航

| 路径 | 内容说明 |
| --- | --- |
| [`papers/`](papers/) | 全部 7 篇预印本 PDF（论文 1–7） |
| [`PublicInterface/`](PublicInterface/) | 2 份简明 Lean 4 公开门面（51 项导出陈述） |
| [`LeanPapers/`](LeanPapers/) | 封版主形式化 Lean 4 源码与有限证书 |
| [`verification/`](verification/) | 独立 A.4 ZFC 独立性证明（锁定 Flypitch） |
| [`docs/`](docs/) | [`COVERAGE.md`](docs/COVERAGE.md) · [`ERRATA.md`](docs/ERRATA.md) · [`AUDIT_MAIN.txt`](docs/AUDIT_MAIN.txt) · [`AUDIT_A4.txt`](docs/AUDIT_A4.txt) |
| [`scripts/`](scripts/) & [`assets/`](assets/) | 验证脚本、冻结哈希与 README 配图 |

## 引用与许可

引用本形式化归档仓库请使用 [CITATION.cff](CITATION.cff)；引用具体数学结果请注明对应预印本 PDF、定理编号与核验所用的仓库版本。原创代码与 Lean 证明采用 [MIT](LICENSE) 许可证，原创文档与预印本采用 CC BY 4.0，锁定版本的 Flypitch 依赖保留 Apache-2.0（详见 [LICENSES/README.md](LICENSES/README.md)）。
