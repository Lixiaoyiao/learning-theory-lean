<div align="center">

# 机器学习理论开放问题与 Lean 4 形式化

[![Lean 4.29.1](https://img.shields.io/badge/Lean-4.29.1-3b82f6?style=flat-square)](lean-toolchain)
[![Theorems Audited](https://img.shields.io/badge/Theorems_Audited-17%2C621_%C2%B7_0_sorry-10b981?style=flat-square)](docs/AUDIT_MAIN.txt)
[![Preprints](https://img.shields.io/badge/Preprints-7_Papers-6366f1?style=flat-square)](papers/)
[![License](https://img.shields.io/badge/License-MIT_%2F_CC--BY--4.0-64748b?style=flat-square)](LICENSES/README.md)

[English](README.md) · **简体中文** · [公开门面](PublicInterface/) · [覆盖范围与边界](docs/COVERAGE.md) · [勘误与对齐](docs/ERRATA.md)

</div>

---

**7 篇 AI 辅助完成的硬核理论预印本，专攻机器学习理论里 7 条公认的难啃开放问题——其中两篇直取 COLT 官方开放问题，已通过 Lean 4 机器全量验真（`17,621` 条定理，`0 sorry`）。**

两篇主打论文直接瞄准 **COLT 官方开放问题短文**：一条是悬了 **18 年** 的 COLT 2008 半空间学习难题，一条是 COLT 2024 的学习理论直和（Direct Sums）**七连问**，核心定理已全部在 **Lean 4.29.1** 中端到端跑通。同仓库还释出另外 **5 篇 PDF 预印本**，分别打穿扩散模型采样、镜像流隐式偏置、重尾 AdamW、ReLU vs. SGD 可达性与深层平均场 Transformer 的 2026 前沿公开问题。

### 七篇战绩一图看懂

| # | 瞄准的公开难题 | 一句话看懂核心战果 | 当前状态 |
| :---: | --- | --- | :---: |
| **1** | **[COLT 2024 直和七连问](papers/01_direct_sums_learning_theory.pdf)**<br><sub>Hanneke–Moran–Waknine（7 问全覆盖）</sub> | **七问全扫平，而且 `2 + 2` 居然能炸出 `5`！** 不仅打通全部七问、推翻原短文两条命题，更用区区 **5 个点**造出单个任务维数为 2、两任务合体维数直接飙到 5 的反例，还顺手在 Lean 里证出其中一问直接**独立于 ZFC 公理体系**。 | **Lean 4 已验真** |
| **2** | **[COLT 2008 半空间难题](papers/02_agnostic_low_rank_cuts.pdf)**<br><sub>Gopalan–Kalai–Klivans（悬案 18 年）</sub> | **终结 18 年 `poly(n, 1/ε)` 悬案。** 以前在带噪数据上追高精度，时间总要炸进指数；我们证明只要允许主动提问（成员查询），用低秩矩阵链一刀扫过就能压进联合多项式时间，且训完后**推理阶段 0 查询**。 | **Lean 4 已验真** |
| **3** | **[确定性扩散采样](papers/03_deterministic_diffusion_sampling.pdf)**<br><sub>Mirafzali & Marinescu (2026) 问题 III.3</sub> | **揭开 DDIM“分数很准却照样采歪”的底牌。** 证明只控分数误差在圆周上必翻车（离散、连续全军覆没）；只需加一个 ReLU 路径预算，立刻打出**彻底摆脱环境维数**的 `W₂` 收敛率，并在 `L = 1` 揪出尖锐相变。 | PDF 预印本 |
| **4** | **[亚二次镜像流](papers/04_winding_mirror_flow.pdf)**<br><sub>Jacobs & Montúfar (2026) 第 6 节</sub> | **损失归零、间隔收敛，参数却永远在原地转圈。** 证明 `1 < p < 2` 下所有聚点都是 KKT 最优方向，却反手在 ℝ³³ 造出全局光滑、严格凸且规矩（可定义）的镜像优化器（`p = 4/3`），让权重沿着圆周**永不收敛地转下去**。 | PDF 预印本 |
| **5** | **[重尾噪声下的 AdamW](papers/05_adamw_heavy_tail_separation.pdf)**<br><sub>Yu 等人 (2026) 开放问题</sub> | **一刀点破 AdamW 在重尾噪声下为何天生跑不过 SignSGD / Lion。** 哪怕每步都让 AdamW **先偷看梯度再动态调学习率和 `ε_t`**，速率照样被甩开一道多项式鸿沟——一根共享稳定项 `ε_t` 根本护不住两套尺度的噪声。 | PDF 预印本 |
| **6** | **[ReLU 表达 vs. SGD 可达性](papers/06_relu_sgd_reachability.pdf)**<br><sub>Feldman–Kamath–Srebro，COLT 2026 Q1</sub> | **网络明明装得下，SGD 就是跑不到——中间隔着 `2^{n/4}` 倍指数天堑。** 宽网络下正面证出猜想的低维线性结构；同时证明同一小型 ReLU 网络能静态装下一整族函数，但标准 SGD **无论选什么步长**都要付出指数级算力。 | PDF 预印本 |
| **7** | **[深层平均场 Transformer](papers/07_mean_field_transformers_traps.pdf)**<br><sub>Herty & Liu (2026) 第 10 节</sub> | **共享权重的深层 Transformer，连开扩散退火都洗不掉局部死胡同。** 构造正初始 NTK 光滑初值掉进 Softmax 陷阱、共振旋转彻底封死逐头凸化，更造出在**任意固定扩散强度 `β ≥ 0` 下都不消失**的严格 `W₂` 局部极小值。 | PDF 预印本 |

> [!NOTE]
> **AI 披露、机器验真与开放挑刺**
>
> 本仓库全部 7 篇稿件与 Lean 4 证明均产出于 AI 辅助科研与形式化流程（每篇 PDF 内附明确披露，已排版为正式署名预印本）。
> - **审计数据：** **Lean 4.29.1 + mathlib v4.29.1** · **4,533 项 Lake 任务** · **17,621 条已审计定理，`0 sorryAx`** · **51 条公开门面定理**已逐一打印公理依赖（[AUDIT_MAIN.txt](docs/AUDIT_MAIN.txt) · [AUDIT_A4.txt](docs/AUDIT_A4.txt)）。A.4 独立性仅用 Lean 三条标准公理；有限组合证书的 `native_decide` / 位向量核验已全部登记。
> - **形式化真挖出了坑：** 写 Lean 不只是走过场——它帮我们抓出多处极隐蔽的测度与谱边界漏洞（例如标签单点可测并不自动推出“标签相等”可测），全数公开在 [docs/ERRATA.md](docs/ERRATA.md)。
> - **欢迎审阅“陈述本身”：** Lean 保证推理零漏洞，但不替读者核对假设有没有写偏。欢迎通过 Issues / PR 对照原题挑刺——直接从两份简短的 [`PublicInterface/`](PublicInterface/) 和 [docs/COVERAGE.md](docs/COVERAGE.md) 入手最快。

<details>
<summary>查看封版基线与发布验证的构建细分数据</summary>

- **封版基线：** 主工程 759 个 Lean 文件 / 3,871 项 Lake 任务（11,800 条定理）+ 独立 624 模块 A.4 Flypitch 核验（5,821 条定理）= **17,621 条定理，`0 sorryAx`**。
- **发布全量验证（`scripts/verify.sh` / `verify.ps1`）：** 4,533 项 Lake 任务，覆盖基线、随库依赖、A.4 与两份 `PublicInterface/`（51 条公开陈述）。

</details>

---

## 1. 已通过 Lean 4 机器验真的两篇主打论文

### 论文 1 — When Learning Tasks Meet: Direct Sums for Risk, List Width, and Dimension

[预印本 PDF](papers/01_direct_sums_learning_theory.pdf) · [Lean 公开门面](PublicInterface/DirectSumsMain.lean) · [COLT 2024 原开放问题短文](https://proceedings.mlr.press/v247/hanneke24c/hanneke24c.pdf)

**要解决什么：** 把 `r` 个互不相关的学习任务捆在一起考，必须**整条向量全答对**才算过。难度是老老实实翻倍，还是会冒出省样本捷径、甚至反向爆炸？

**狠在哪里：** 我们在 Lean 4 里把 Hanneke–Moran–Waknine（COLT 2024）的 **7 个问题一口气全部扫平**，顺带爆出两个出人意料的硬结果——其一，普通 DS 维数根本不守“合起来不会更难”的直觉：只要 **5 个输入点**（三个互相咬合的六环），就能让单任务 `DS(F) = 2`、双任务合体直接冲到 `DS(F ⊗ F) = 5`（`2 + 2 < 5`！），并顺手推翻了 COLT 2024 原短文的两条命题（命题 2 与命题 3(2)）；其二，固定分布下联合学习能不能省样本，居然直接**超出 ZFC 公理体系的判定能力**——我们在 Lean 里用 Flypitch 把整条独立性证明也验完了（5,821 条定理，仅用三条标准公理）。

<p align="center">
  <img src="assets/ds_cycles.png" alt="五个输入点上三个二分六环与正重叠表实现 DS(F)=2 且 DS(F⊗F)=5" width="88%" />
  <br />
  <sub><em>5 点 108 函数的“2 + 2 炸出 5”反例（定理 7.1）：三个咬合的二分六环把边际死死按在 <code>DS(F) = 2</code>，合体平方却一路冲上 <code>DS(F ⊗ F) = 5</code>——Lean 4 已全程验真。</em></sub>
</p>

| COLT 2024 问题 | 核心战果与 Lean 精确核验边界 |
| --- | --- |
| **§3.1** · 可实现风险 | **锁定线性截断阶 `R_{H^r}(n) ≍ min(1, r R_H(n))`（定理 2.1）**，有限/无限 DS 全覆盖。<br><sub>*边界：* 独立因子整向量损失，训练行 IID（行内可相关），允许有限样本几乎必然可实现。离散模型自动满足可容许性；一般可测假设可测单包含与单样本识别规则。</sub> |
| **Q1** · 固定输入边际 | **ZFC 联合省样本 + ZFC 独立性双双落锤（定理 2.2，附录 A）。** 逐目标与联合 Borel 均证严格省样本；固定边际 IID 分离**独立于 ZFC**（随机实数标记圆 vs. CH 坍缩）。<br><sub>*边界：* 两种预测约定分别陈述；A.4 针对显式一阶 ZFC 闭句（可数分离生成族），仅用 Lean 三条标准公理。</sub> |
| **Q2** · 一致收敛 | **逼出无法消去的 `Θ(rd log(2r))` 乘积图维数增长（定理 4.1）**——在 `d = 1` 就已触顶，并匹配锐下端点 `max(d, r(d − 1))`。<br><sub>*边界：* 组合界无条件成立；一般测度一致偏差界假设损失可测且具可数逐点损失核心。</sub> |
| **Q3** · 不可知风险 | **去掉对数的多类极小极大界 `min(1, DS/n + √(Ndim/n))` + 锐放大率 `min(r, √n)`（定理 3.1–3.2，推论 3.3）。** 单任务曲线完全一样，乘积却会剧烈分叉；最坏见证已在 Lean 内用 Cayley 标架显式造出。<br><sub>*边界：* 一般可测风险界假设可测单包含与有限迹选择；放大率上界假设概念类及其幂满足可容许性。</sub> |
| **Q4** · PAC 列宽 | **精确乘法定律 `K(⊗ Hᵢ) = ∏ K(Hᵢ)`（定理 5.1(a)）**——任意有限异质独立因子零捷径。<br><sub>*边界：* 离散 PMF PAC 模型。</sub> |
| **Q5** · 压缩 → PAC | **精确刻画乘积列宽谱 `{ij : 1 ≤ i ≤ a, 1 ≤ j ≤ b}`（定理 5.1(b)）**。<br><sub>*边界：* 离散 PMF 模型；见证为可数离散空间上的全定义概念类。</sub> |
| **Q6** · 四种维数 | **双因子线性缩放、`(2, 2) → 5` 超加性、精确极值 `M(1,b)=b+1`, `M(2,b)=b+3` 与跨秩阈值 `q = kℓ`（定理 4.1、命题 4.2、定理 6.1–6.2、7.1–7.2）。** 推翻 COLT 2024 命题 2 与 3(2)，给出锚定精确式与高秩可加区。<br><sub>*边界：* 有限证书用到 `native_decide` / 位向量核验，全部见 [AUDIT_MAIN.txt](docs/AUDIT_MAIN.txt)。</sub> |

*诚实保留的开放边界：* 配套论文附录 C 第 6 问里独立**压缩宽度** `(2, 2) → 3`（一般端点已证锐）以及精确值 `M(3, 3) ∈ {7, 8}` 仍然开放。

---

### 论文 2 — Agnostic Learning Through Low-Rank Cuts: Halfspaces and Bounded-Read DNF

[预印本 PDF](papers/02_agnostic_low_rank_cuts.pdf) · [Lean 公开门面](PublicInterface/LowRankCutsMain.lean) · [COLT 2008 原开放问题短文](https://www.cs.utexas.edu/~klivans/q3a.pdf)

**要解决什么：** 在均匀布尔立方体 `{-1, 1}ⁿ` 上，标签可能被任意污染（不可知设定）。如果允许主动提问（成员查询），能不能在联合多项式时间 `poly(n, 1/ε)` 内找到逼近最优的线性分类器（半空间）？这道 COLT 2008 悬案卡了整整 **18 年**——从经典 `L₁` 回归（`n^{O(ε⁻² log(1/ε))}`）到 2026 年 De 等人的最新突破，始终甩不掉关于 `1/ε` 的指数尾巴。

**狠在哪里：** 我们彻底绕开多项式回归和傅里叶老路，换了个几何视角——把半空间真值表按前后变量切一刀，展成的巨型矩阵其实**处处近似低秩**。每次只需挑两个随机前缀配**同一个共享后缀**，就能无偏估计局部协方差，像做**经典张量列车 / 矩阵链 SVD** 一样从左扫到右，直接把时间砸进 `poly(n, 1/ε)`，且训完后**推理阶段 0 查询**。

<p align="center">
  <img src="assets/low_rank_cuts.png" alt="共享后缀两查询协方差估计、保留前 K 个主方向与存储矩阵链独立预测器" width="88%" />
  <br />
  <sub><em>破局核心三步走（图 2）：(a) 两个前缀共享一个后缀，单位方差估计小协方差；(b) 只留前 <code>K</code> 个方向，彻底跳过指数级真值表；(c) 存下矩阵链，预测阶段 0 查询独立运行。</em></sub>
</p>

| 稿件条目 | 核心战果与 Lean 精确核验边界 |
| --- | --- |
| **定理 1.1** · 半空间不可知学习 | **正面拿下 COLT 2008 半空间悬案，`poly(n, 1/ε)` 串行时间。** 对任意布尔目标以 `≥ 2/3` 概率达到 `OPT + ε`，**推理阶段 0 查询**。<br><sub>*边界：* 验证串行查询/随机位/位运算的渐近联合多项式结论；正文式 (8) 的具体常数指数未在本次发布逐式对齐（见 [ERRATA.md](docs/ERRATA.md)）。</sub> |
| **注记 3.2** · 半空间组合 | **一键推广到任意固定 `b` 个半空间的任意布尔组合**，保持联合 `poly(n, 1/ε)`。<br><sub>*边界：* 固定常量 `b` 端到端核验。</sub> |
| **定理 1.2** · 有界读取 DNF | **把 `1/ε` 从项数 `s` 的指数上拆下来：** 未知 `≤ k` 枢纽变量外读取至多 `r` 次的 `s` 项 DNF，仅需 `poly_r(n, s, 2^k) exp(O_r((1 + log(1/ε))²))`（复单位根标记 + 倾斜 `L⁴` 树求和）。<br><sub>*边界：* 计入规格化二进有理精度位长，覆盖零维常量情形。</sub> |
| **定理 2.2** · 通用框架 | **把“逐割低秩”封装成即插即用的均匀立方体不可知学习原语**（配合 Feldman 提升）。<br><sub>*边界：* 给定变量顺序及逐割秩-`R` 的 `L²` 逼近条件。</sub> |

*诚实保留的开放边界：* COLT 2008 原主问题（**一般多项式规模 DNF**）以及半空间的**恰当**联合多项式时间不可知学习仍然开放。

---

## 2. 其余五篇 AI 辅助预印本（仅 PDF）

> [!IMPORTANT]
> **当前状态：** 以下五篇目前仅提供 **PDF 预印本**，尚未经过 Lean 4 形式化或外部同行评议。亮点如实转述各自稿件的定理，非常欢迎挑刺与独立复核。

---

### 论文 3 — When Score Values Suffice for Deterministic Diffusion Sampling
[PDF（25 页）](papers/03_deterministic_diffusion_sampling.pdf) · *瞄准：Mirafzali & Marinescu (2026) 问题 III.3*

- **一句话看懂：** 扩散模型训练只拟合分数函数，DDPM 靠每步撒噪声兜底，可常用的确定性采样（**DDIM / 概率流 ODE**）一步走歪就回不去了。只靠分数误差小到底行不行？我们证明**绝对不行**——但只要给 ReLU 网络加一条极简路径预算，收敛率立刻**彻底脱离环境维数**。
- **核心战果：**
  - **圆周双杀反例：** 哪怕分数误差任意趋近 0，任意 `N ≥ 2` 步 DDIM 网格（定理 2）乃至光滑连续时间 PF-ODE “移动墙”（任意有限 `L^q` 误差归零，干净 `W₁ > 0.3169`，定理 3）照样大面积采偏。
  - **脱离维数的 `W₂` 收敛率：** 在等距不变的 ReLU 路径和预算 `B(f)` 下，内在覆盖维数为 `k` 的单位球数据直接拿下 `W₂ = Õ_K(√(1 + k)(N⁻¹/⁶ + δ¹/¹⁰))`（定理 1、6 与推论 7）；另给匹配高斯平均采样器彻底免除权重预算。
  - **两条硬红线：** 纯 Lipschitz 控制撞死在 `1/√log(1/δ)`（定理 8），而物理非扩张常数 `r Lip(f_r) ≤ L` 在 **`L = 1` 处发生非死即生的尖锐相变**。
- **暗藏的硬功夫：** 高斯轨道 BV 斜率插值 + 不依赖对数凹的加权散度恒等式（`−∇² log p_r ⪯ I`），直接干掉指数级 Lipschitz 乘积。

---

### 论文 4 — When Mirror Flow Keeps Turning: Hard-Margin Stationarity Without a Directional Limit
[PDF（31 页）](papers/04_winding_mirror_flow.pdf) · *瞄准：Jacobs & Montúfar (2026) 第 6 节*

- **一句话看懂：** 深度学习隐式偏置一直相信：只要模型够光滑、够规矩（可定义），指数损失最终必然收敛到**唯一一个**最大间隔方向。我们证明一旦镜像势次数掉进亚二次区间（`1 < p < 2`），这套常识直接破产——**损失一路归零、间隔稳稳收敛，可参数方向就是死活不落地，沿着圆圈永远转下去**。
- **核心战果：**
  - **驻点全保住：** 整个 `1 < p < 2` 区间内，归一化间隔照常收敛，所有方向聚点都是 `ℓ_p` 硬间隔 Clarke KKT 点（定理 2.1）。
  - **永不收口的 33 维转圈反例（定理 1.1）：** 在 `p = 4/3` 的 **ℝ³³** 中造出全局光滑严格凸（`∇²R ≻ 0`）、o-minimal 可定义（非可分）的镜像势，让归一化轨迹在双指数时钟（`log log t = 3 c^(-κ) + O(1)`）上永远绕嵌入圆周盘旋。
  - **正面版图一并划清：** 只要加固定二次项、用精确幂势、处在**任意二维可定义平面流**、一般线性倾斜或强凸范数打分下，方向收敛立刻恢复。*（可分亚二次可定义镜像仍开放。）*
- **暗藏的硬功夫：** 紧致对偶单位球归约（命题 3.1）+ 四块 8 维**球面 4-设计** + 精确 SDP 矩提升（`c¹⁰⁰ log det` 壁垒）+ Fenchel 共轭。

<p align="center">
  <img src="assets/winding_mirror_flow.png" alt="主块轨迹持续绕嵌入圆周旋转且时钟缩放距离收敛到 3^{1/p}" width="88%" />
  <br />
  <sub><em>损失归零，方向却永远在绕圈（论文 4，图 1）：(a) <code>p = 4/3</code> 主轨道沿着整条 KKT 圆周无限盘旋；(b) 时钟缩放 <code>ℓ_p</code> 距离精确锁死在 <code>3^{1/p}</code>。</em></sub>
</p>

---

### 论文 5 — One Stabilizer, Two Noise Scales: Heavy-Tail Rate Separation for AdamW
[PDF（25 页）](papers/05_adamw_heavy_tail_separation.pdf) · *瞄准：Yu, Tao, Wan, Luo, & Zhang (2026) 开放问题*

- **一句话看懂：** 大模型训练里的随机梯度常带重尾尖刺（仅存 `1 < p < 2` 阶矩），纯符号法（SignSGD / Lion）依然稳稳跑出 `O(T^{-(p-1)/(3p-2)})`。大家最爱用的 **AdamW** 精调超参能追平吗？我们的数学判决是：**彻底追不上——连每步“先偷看梯度再调学习率和 `ε_t`”都救不了它。**
- **核心战果：**
  - **事后诸葛亮也救不了（定理 3.1）：** 批大小 1、零权重衰减下，对任意 `1 < p < 2` 和任意动量 `(β₁, β₂) ∈ [0, 1)²`，AdamW 必然卡在 `Ω(T⁻ˢ)`（下确界达 `(p − 1)/(2p)`；如 `p = 3/2` 时覆盖任意 `1/6 < s < 1/5`，严格慢于符号法的 `1/5`），**哪怕 `(γ_t, E_t)` 每步都在看到当步梯度 `g_t` 之后再动态拍板**。
  - **无需对抗预言机（推论 3.2、命题 3.3）：** 在最标准的动量区 `0 ≤ β₁ ≤ β₂ < 1`，`O(T⁴)` 维上的**单一固定 IID 加性噪声分布**就足以打穿 AdamW。
- **暗藏的硬功夫：** 在固定总预算（`Δ = 2, ‖L₀‖₁ = 3, ‖σ₀‖₁ = 2`）下做三尺度分块复制（`D ≫ N ≫ 1`），死死卡住 AdamW“一根全局标量 `ε_t` 同时伺候多尺度噪声”的结构软肋。

---

### 论文 6 — What ReLU Networks Can Represent and What SGD Can Reach
[PDF（31 页）](papers/06_relu_sgd_reachability.pdf) · *瞄准：Feldman, Kamath, & Srebro（COLT 2026 特邀开放问题 Q1）*

- **一句话看懂：** ReLU 网络用 SGD 学得会的问题，本质上是不是都是低维线性问题（`dc(ℋ) ≲ ST`）？网络足够宽时，**确实是**；但往深一层看，**“网络静态能装下”和“SGD 实际跑得到”之间横着一道 `2^{n/4} / poly(n)` 倍的指数级天堑**。
- **核心战果：**
  - **宽网络正面拿下（定理 4.1、命题 4.2）：** 固定深度 `d ≥ 8`、宽度 `m ≥ C_d(B⁴ + nB)`（`B = η m T`）时，分布无关 SGD 学成必蕴含精确共享线性维数 `O_d(nB) ≤ O'_d(ST)`（且非空洞：带符号坐标 `{±x_i}` 就在其中可学）。
  - **表达 vs. 训练的指数断崖（定理 3.1、命题 3.2）：** `2^{⌊3n/4⌋}` 张布尔真值表全都能静态塞进**同一个** `S = O(n² 2^{n/2})` 权重的 ReLU 网络（静态学习也只需 `O_ε(n)` 样本）；可标准精确实数 SGD **不管选什么正步长 `η > 0`**，想跑通都得付出 `ST = Ω(2^{3n/4} n^{1/4})` 的代价！
  - **延伸成果：** 给出击穿多项式步长均匀立方体 SGD 的简洁 `TC⁰` 目标（命题 3.4）与 Raz 式有限状态奇偶舍入界（定理 5.1）。*（一般窄网络 Q1 仍开放。）*
- **暗藏的硬功夫：** 多项式符号模式计数 + 跨步长连续统 `η ∈ (0, ∞)` 的**单变量 Pfaffian 零点界**，把 SGD 沿整个步长轴能吐出的所有预测器数个底朝天。

---

### 论文 7 — Reachable Targets, Failed Training in Deep Mean-Field Transformers
[PDF（22 页）](papers/07_mean_field_transformers_traps.pdf) · *瞄准：Herty & Liu (2026) 第 10 节与注记 8.8*

- **一句话看懂：** 单层平均场注意力能全局收敛；如果把同一套注意力头分布循环堆成深层连续 Transformer，全局收敛还在吗？答案是**三连崩盘——甚至能造出连加任意强度噪声退火都洗不掉的局部死胡同**。
- **核心战果：**
  - **正 NTK 光滑初值照样掉坑（定理 3）：** 仅仅两个质量不等的标量 Token，活跃 Softmax 就能把一整片 `W_∞`-开集光滑密度（初始 NTK 严格为正！）拉进非零风险陷阱，尽管零风险完美解明明存在。
  - **封死“换坐标系变凸”幻想（定理 5、推论 6）：** 三维 `2π` 共振旋转导出次优鞍点，严格证明**不存在任何光滑可逆逐头重参数化**能把景观掰凸。
  - **扩散退火也洗不掉的 `W₂` 局部极小值（定理 7）：** 小权重衰减下存在严格非全局 Wasserstein 局部极小值，对**任意固定扩散水平 `β ≥ 0`** 纹丝不动。
  - **何时恢复全局收敛（命题 8、10，定理 9）：** 单调标量读出或大权重衰减主导曲率下，全局收敛精确回归。
- **暗藏的硬功夫：** 活跃 Softmax 二次抵消机制 + 均值与 Ornstein–Uhlenbeck 自由能精确解耦 + 累积方向核二次标度。

---

## 快速本地复现（Lean 4）

安装 [elan](https://lean-lang.org/lean4/doc/quickstart.html)、Git 和 Python 3.10+ 后，在仓库根目录一键复现：

```bash
git clone https://github.com/Lixiaoyiao/learning-theory-lean.git
cd learning-theory-lean
bash scripts/verify.sh                     # Linux / macOS
pwsh -NoProfile -File ./scripts/verify.ps1 # Windows
```

缓存就绪后可加 `--offline` 离线复跑。脚本会自动按 SHA-256 无损重组四分片 LRAT 证明证书、构建主工程与 A.4 核验、校对冻结哈希并打印 51 条公开陈述的公理依赖；内存紧张可先设 `LEAN_NUM_THREADS=2`。

## 仓库导航

| 路径 | 内容 |
| --- | --- |
| [`papers/`](papers/) | 全部 7 篇预印本 PDF（论文 1–7） |
| [`PublicInterface/`](PublicInterface/) | 2 份简明 Lean 4 公开门面（51 条导出定理） |
| [`LeanPapers/`](LeanPapers/) | 封版主形式化 Lean 4 源码与有限证书 |
| [`verification/`](verification/) | 独立 A.4 ZFC 独立性证明（锁定 Flypitch） |
| [`docs/`](docs/) | [`COVERAGE.md`](docs/COVERAGE.md) · [`ERRATA.md`](docs/ERRATA.md) · [`AUDIT_MAIN.txt`](docs/AUDIT_MAIN.txt) · [`AUDIT_A4.txt`](docs/AUDIT_A4.txt) |
| [`scripts/`](scripts/) & [`assets/`](assets/) | 一键验证脚本、冻结哈希与 README 配图 |

## 引用与许可

引用归档仓库请用 [CITATION.cff](CITATION.cff)，引用具体结果请注明对应预印本 PDF、定理编号与仓库版本。代码与 Lean 证明采用 [MIT](LICENSE)，文档与预印本采用 CC BY 4.0，锁定 Flypitch 沿用 Apache-2.0（详见 [LICENSES/README.md](LICENSES/README.md)）。
