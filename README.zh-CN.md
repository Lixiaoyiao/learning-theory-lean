<div align="center">

# 机器学习理论开放问题与 Lean 4 形式化

[![Lean 4.29.1](https://img.shields.io/badge/Lean-4.29.1-3b82f6?style=flat-square)](lean-toolchain)
[![Lean 4 Verified](https://img.shields.io/badge/Lean_4_Verified-4_Papers_%C2%B7_0_sorry-10b981?style=flat-square)](docs/AUDIT_MAIN.txt)
[![Preprints](https://img.shields.io/badge/Preprints-9_Papers-6366f1?style=flat-square)](papers/)
[![License](https://img.shields.io/badge/License-MIT_%2F_CC--BY--4.0-64748b?style=flat-square)](LICENSES/README.md)

[English](README.md) · **简体中文** · [公开门面](PublicInterface/) · [Juntas Lean 工程](JuntasLean/) · [决策树 Lean 工程](DecisionTreesLean/) · [覆盖范围与边界](docs/COVERAGE.md)

</div>

---

**九篇 AI 辅助完成的机器学习理论预印本，其中四篇源自 COLT 脉络的开放问题均已在 Lean 4.29.1 中完成机器验真（全部 `0 sorryAx`）。**

四篇主打论文分别直面 **COLT 2024**（学习理论直和七问）、**COLT 2008**（悬置 18 年的半空间不可知学习）、**COLT 2003**（Blum 均匀分布 Junta 难题）与 **COLT 2022**（决策树恰当学习开放问题），均附完整的 Lean 4.29.1 + mathlib v4.29.1 形式化与独立核验脚本。其余五篇以 PDF 预印本发布，分别回应确定性扩散采样、**NeurIPS 2026** 亚二次镜像流、重尾大模型优化（AdamW）、**COLT 2026** ReLU SGD 可达性与深层平均场 Transformer 中的前沿问题。

### 九篇结果一览

| # | 论文与源流 | 一句话看清结果 | 状态 |
| :---: | --- | --- | :---: |
| **1** | **[学习理论中的直和问题](papers/01_direct_sums_learning_theory.pdf)**<br><sub>COLT 2024 开放问题（Hanneke–Moran–Waknine）</sub> | **扫平直和七问，用 5 个点推翻 DS 次加性，并将 ZFC 独立性搬进 Lean。** 单任务 DS 维数为 `2`，合体平方升至 `5`（同时推翻原短文两条命题）；固定边际省样本问题经 Flypitch 证明独立于 ZFC。 | **[Lean 4 已验真](PublicInterface/DirectSumsMain.lean)** |
| **2** | **[低秩割与不可知学习](papers/02_agnostic_low_rank_cuts.pdf)**<br><sub>COLT 2008 开放问题（Gopalan–Kalai–Klivans）</sub> | **终结 18 年指数瓶颈：半空间不可知学习压进 `poly(n, 1/ε)`，推理零查询。** 用前缀–后缀低秩矩阵链替代多项式回归与傅里叶搜索，并对有界读取 DNF 将精度从项数指数中剥离。 | **[Lean 4 已验真](PublicInterface/LowRankCutsMain.lean)** |
| **3** | **[学习 Junta 中的独立性代价](papers/08_price_of_independence_juntas.pdf)**<br><sub>COLT 2003（Blum）· FOCS 2003（Bshouty 等人）· Vardi (2026)</sub> | **标准亚指数 LWE 下，`log n`-Junta 在均匀分布上依然难学——将独立样本与随机游走彻底分离。** 用 2 的幂次精确仿射传输把 9 个带噪 LWE 方程压成 1 个无噪均匀样本，并刻画精确样本–时间与 `Θ((log n)²)` 成员查询阈值；全部 29 条编号结论均已形式化（`0 sorryAx`，仅用三条标准公理）。 | **[Lean 4 已验真](JuntasLean/)** |
| **4** | **[均匀分布下返回显式决策树的代价](papers/09_cost_of_returning_decision_tree.pdf)**<br><sub>COLT 2022 开放问题（Blanc–Lange–Qiao–Tan）</sub> | **即便允许均匀分布成员查询，交出一棵显式决策树在条件下依然困难。** 多项式时间恰当学习器将把 `k × k` 方格团压至 `2^{O(k)}` 并将任意宽度 SAT 压至次指数时间；有限组合核心归约与全部 7 条关键引理已在 Lean 验真（`0 sorryAx`，仅用三条标准公理，批量恢复指数从 `1/51` 强化至 `1/21`）。 | **[Lean 4 核心验真](DecisionTreesLean/)** |
| **5** | **[确定性扩散采样何时可靠](papers/03_deterministic_diffusion_sampling.pdf)**<br><sub>DDIM / 概率流 ODE · Mirafzali & Marinescu (2026) 问题 III.3</sub> | **无需控制分数雅可比矩阵，一条 ReLU 路径预算拿下脱离环境维数的 `W₂` 收敛率。** 先证仅靠分数误差在圆周上必失效（覆盖 DDIM 与 PF-ODE），再在 `L = 1` 处刻画尖锐相变。 | PDF 预印本 |
| **6** | **[永不收敛方向的镜像流](papers/04_winding_mirror_flow.pdf)**<br><sub>隐式偏置 · Jacobs & Montúfar (NeurIPS 2026)</sub> | **损失归零、间隔收敛，权重方向却沿圆周旋转不止。** 在 `1 < p < 2` 证全员 KKT 驻点，却在 `p = 4/3` 的 33 维构造光滑严格凸可定义镜像势，打破“可定义即方向收敛”的经典图景。 | PDF 预印本 |
| **7** | **[重尾噪声下的 AdamW 速率分离](papers/05_adamw_heavy_tail_separation.pdf)**<br><sub>大模型优化 · Yu 等人 (2026) 开放问题</sub> | **重尾噪声下，AdamW 结构性慢于 SignSGD / Lion——以纯独立 IID 噪声将 Kim–Fan 速率缺口翻倍。** 单一共享稳定项 `ε_t` 无法兼顾多尺度噪声，常规动量下将速率下界下确界由 `(p − 1)/(2p)` 压至 `2(p − 1)²/[p(3p − 2)]`，即使看完梯度再调参仍成立。 | PDF 预印本 |
| **8** | **[ReLU 表示容量与 SGD 可达性](papers/06_relu_sgd_reachability.pdf)**<br><sub>COLT 2026 特邀开放问题 Q1（Feldman–Kamath–Srebro）</sub> | **网络装得下与 SGD 跑得到之间，横着 `2^{n/4}` 倍指数鸿沟。** 宽网络下正面证实低维线性表示猜想；同时证明同一小型 ReLU 网络能静态装下整族函数，而精确实数 SGD 无论取何步长均需指数算力。 | PDF 预印本 |
| **9** | **[深层平均场 Transformer 的训练陷阱](papers/07_mean_field_transformers_traps.pdf)**<br><sub>平均场动力学 · Herty & Liu (2026)</sub> | **共享权重的深层 Transformer，连扩散退火也洗不掉局部极小。** 构造正初始 NTK 光滑初值落入 Softmax 陷阱、旋转鞍点封死光滑逐头凸化，以及在任意固定扩散水平 `β ≥ 0` 下犹存的严格 `W₂` 局部极小值。 | PDF 预印本 |

> [!NOTE]
> **AI 披露、机器审计与陈述审阅**
>
> 仓库中的九篇论文与四项 Lean 4 证明均产出于 AI 辅助科研与形式化流程（各 PDF 均附明确披露声明，排版为正式署名预印本）。
> - **统一工具链：** 全部三套 Lean 工程均锁定 **Lean 4.29.1 + mathlib v4.29.1**（均 `0 sorryAx`、`0` 自定义公理）。
> - **审计汇总：**
>   - **论文 1 & 2（`LeanPapers/` + `verification/`）：** `4,533` 项 Lake 任务 · **`17,621` 条已审计定理**（主工程 `11,800` + A.4 `5,821`）· `51` 条公开陈述（[AUDIT_MAIN.txt](docs/AUDIT_MAIN.txt) · [AUDIT_A4.txt](docs/AUDIT_A4.txt)）。独立 A.4 仅用 Lean 三条标准公理；有限 DS 证书使用的 `native_decide` 与位向量核验均已登记。
>   - **论文 3（`JuntasLean/`）：** `438` 个库模块（`36,468` 行）· **`7,230` 条已审计声明**（含 `5,021` 条内核定理与 `2,414` 条显式命名定理/引理）· **仅用三条标准公理**（`propext`, `Classical.choice`, `Quot.sound`）· LeanChecker 内核重放通过（[VERIFICATION.md](JuntasLean/VERIFICATION.md) · [CHECKS.txt](JuntasLean/CHECKS.txt)）。
>   - **论文 4（`DecisionTreesLean/`）：** `47` 个库模块（`5,655` 行）· **`1,371` 条已审计声明** · `17` 个公开入口 · **仅用三条标准公理** · 主定理证明项依赖追踪（全部 7 条核心引理）、LeanChecker 内核重放与独立单文件 `leanchecker -v` 全部通过（[evidence/README.md](DecisionTreesLean/evidence/README.md)）。
> - **形式化抓出的真实问题与改进：** 迁移进 Lean 暴露出论文 1 的若干测度论细节（[docs/ERRATA.md](docs/ERRATA.md)）；将论文 4 的批量恢复指数由 `1/51` 实质强化至 `1/21`（并用 `K_{100,100}` 反例锁定阈值 `t ≥ 60`），同时发现并修复了论文 4 附录 S 的递推漏洞（[DecisionTreesLean/NOTES.md](DecisionTreesLean/NOTES.md)）。
> - **欢迎审阅陈述本身：** Lean 保证证明相对已编码假设严密成立。欢迎通过 Issues 与 PR 对照原稿与原题核查假设与陈述——建议从 [`PublicInterface/`](PublicInterface/)、[`JuntasLean/RESULTS.md`](JuntasLean/RESULTS.md)、[`DecisionTreesLean/ASSUMPTIONS.md`](DecisionTreesLean/ASSUMPTIONS.md) 与 [docs/COVERAGE.md](docs/COVERAGE.md) 入手。

<details>
<summary>查看三套 Lean 4 工程的构建与审计明细</summary>

| 工程套件 | 对应论文 | 模块 / 文件规模 | 已审计范围 | 传递公理 | 重放与完整性 |
| --- | --- | --- | --- | --- | --- |
| 根工程（`LeanPapers/` + `verification/`） | 论文 1 & 2 | 主工程 `759` + A.4 `624`（`4,533` 项 Lake 任务） | `17,621` 条定理（`51` 条公开导出） | A.4 仅标准 3 条；主工程另含 25 项登记证书 | `scripts/verify.sh` + `frozen.sha256` + LRAT 分片 |
| [`JuntasLean/`](JuntasLean/) | 论文 3 | `438` 个库模块（`416 + 1` 分组核验） | `7,230` 条声明（`5,021` 条内核定理，覆盖结果 1–29） | 仅 `propext`、`Classical.choice`、`Quot.sound` | LeanChecker 重放（`7,167` 条声明）+ `451/451` `SHA256SUMS` |
| [`DecisionTreesLean/`](DecisionTreesLean/) | 论文 4 | `47` 个库模块（`5,655` 行） | `1,371` 条声明（`17` 项公开检查、`7/7` 核心引理） | 仅 `propext`、`Classical.choice`、`Quot.sound` | LeanChecker 重放 + 单文件 `leanchecker -v` + `64/64` `SHA256SUMS.txt` |

</details>

---

## 1. 已通过 Lean 4 验真的四篇主打论文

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

### 论文 3 — The Price of Independence in Learning Juntas

[预印本 PDF（27 页）](papers/08_price_of_independence_juntas.pdf) · [Lean 4 工程](JuntasLean/) · [1–29 号结果索引](JuntasLean/RESULTS.md) · [核验记录](JuntasLean/VERIFICATION.md)

**把均匀随机游走换成独立均匀样本，学习 `log n`-Junta 与决策树就在标准亚指数 LWE 假设下从多项式时间堕入计算不可行——全部 29 条编号数学结论已在 Lean 4 中完成形式化（`0 sorryAx`，仅用三条标准公理）。**

Bshouty 等人（FOCS 2003）证明多项式规模决策树与 DNF 可由均匀随机游走高效学会；同年 **Blum（COLT 2003）** 提出著名开放问题：从独立均匀样本出发能否高效学习 `log n`- 或 `log log n`-Junta。Vardi（2026）在分布无关设定下给出了 LWE 困难性，但推进到独立无偏的均匀布尔立方体悬置了 23 年。我们用精确的 2 的幂次仿射传输把 9 个带噪 LWE 方程压成 1 个无噪均匀样本，彻底分离独立采样与随机游走，并刻画紧样本–时间与成员查询阈值。

| 结论模块 | Lean 入口与已核验范围 |
| --- | --- |
| **LWE 均匀困难性与成对样本** · 定理 2.1–2.2、推论 20 | **在 `H_β`（`β > 1/2`）下排除 `⌊log n⌋`-Junta、`n` 叶决策树与 `n` 项 DNF 的多项式时间学习；`H₁` 下排除 `n^{o(log n / (log log n)²)}`，并证成对相关 `ρ = 2^{-⌊r^α⌋}` 处匹配上下界 `2^{Θ(r^{1+α})}`。**<br><sub>*Lean：* [`OneConditional.lean`](JuntasLean/Juntas/OneConditional.lean)、[`TwoConditional.lean`](JuntasLean/Juntas/TwoConditional.lean)、[`PairCost.lean`](JuntasLean/Juntas/PairCost.lean)。</sub> |
| **九坐标精确仿射传输与 LWE 归约** · 定理 3、附录 C–D | **用 `det = 1` 二次推入、半区间边缘修复、随机剪切、离散高斯卷积与 `d³` 样本放大，将 9 个带噪 LWE 方程压成 1 个精确均匀布尔立方体样本。**<br><sub>*Lean：* [`Fibers.lean`](JuntasLean/Juntas/Fibers.lean)、[`ExactTickets.lean`](JuntasLean/Juntas/ExactTickets.lean)、[`Half.lean`](JuntasLean/Juntas/Half.lean)、[`Coset.lean`](JuntasLean/Juntas/Coset.lean)、[`Thirteen.lean`](JuntasLean/Juntas/Thirteen.lean)。</sub> |
| **样本–时间与成员查询权衡** · 定理 3.1、4.1，推论 4.2、8、11 | **不相交奇偶多数类在 `nˢ` 样本预算下具紧指数 `max{√r, r/s}`；多项式样本外需且仅需 `Θ((log n)²)` 次成员查询；在稀疏带噪奇偶假设 `S` / `S_poly` 下排除任意 FPT 因子。**<br><sub>*Lean：* [`TradeUpper.lean`](JuntasLean/Juntas/TradeUpper.lean)、[`AssumptionS.lean`](JuntasLean/Juntas/AssumptionS.lean)、[`MajorityBasis.lean`](JuntasLean/Juntas/MajorityBasis.lean)、[`EightEleven.lean`](JuntasLean/Juntas/EightEleven.lean)。</sub> |
| **交错译码归约与结构壁垒** · 第 5 节、附录 E–F | **在二元 LPN（`P`）与交错伴随式译码猜想（`I`）下将一般 Junta 与 `n^{o(r)}` 时间关联；证明高傅里叶阶与代数免疫性同时成立（失败率 `≤ 4/2^{10k}`），并证算术构造的 `Db + Dk + 1` 低阶见证壁垒。**<br><sub>*Lean：* [`FiniteDecoder.lean`](JuntasLean/Juntas/FiniteDecoder.lean)、[`AssumptionP.lean`](JuntasLean/Juntas/AssumptionP.lean)、[`AssumptionI.lean`](JuntasLean/Juntas/AssumptionI.lean)、[`TwentyEight.lean`](JuntasLean/Juntas/TwentyEight.lean)、[`TwentyNine.lean`](JuntasLean/Juntas/TwentyNine.lean)。</sub> |

*核验范围与边界：* `438` 个库模块（`36,468` 行），`7,230` 条已审计声明（含 `5,021` 条内核定理），`0 sorryAx`，**仅依赖 `[propext, Classical.choice, Quot.sound]`**，LeanChecker 重放 `7,167` 条安全声明通过（实际检查采用 `416` 个独立模块 + `1` 个 `bundle.py` 分组模块）。密码学困难性假设（`H_β`, `S`, `S_poly`, `P`, `I`）保留为显式前提，统一机器运行时间（[`Realizations.lean`](JuntasLean/Juntas/Realizations.lean) 中的 `Resource.Model`）保留为抽象运行时接口，而非位级图灵机/RAM 语义；有限归约、精确仿射传输、样本/查询/表长/算式规模、傅里叶与谱界及渐近推导均已在 Lean 内证明。[`JuntasLean/RESULTS.md`](JuntasLean/RESULTS.md) 按 COLT 版编号索引 1–29 号结果（数学内容与仓库中的 ICML 排版预印本一致）。

---

### 论文 4 — The Cost of Returning a Decision Tree under the Uniform Distribution

[预印本 PDF（80 页）](papers/09_cost_of_returning_decision_tree.pdf) · [Lean 4 工程](DecisionTreesLean/) · [主定理源码](DecisionTreesLean/DT/Finite.lean) · [前提与范围](DecisionTreesLean/ASSUMPTIONS.md) · [核验记录](DecisionTreesLean/evidence/README.md)

**在均匀分布成员查询下预测一棵决策树只需多项式时间，但要求交出一棵显式决策树——即便允许输出规模任意多项式放大——也会把 `k × k` 方格团压到 `2^{O(k)}` 并把任意宽度 SAT 压到次指数时间。有限组合核心归约与全部七条关键引理已在 Lean 4 验真（`0 sorryAx`，仅用三条标准公理）。**

Kushilevitz & Mansour（1993）给出了均匀分布下带成员查询的决策树多项式时间*非恰当*学习算法；Blanc 等人（FOCS 2021）将恰当学习推进到近多项式时间 `n^{O(log log n)}` 并在 **COLT 2022** 正式提出开放问题：是否存在 `poly(n, s, 1/ε)` 时间的恰当学习器。此前困难性结果（Koch 等人, 2023, 2024）仅适用于分布无关模型。除条件困难性归约外，80 页修订预印本还在随机方格团假设（RGCH）下刻画了锐维数边界 `n = O(D)`（定理 1.2）、给出 `poly(n) 2^{O(D^{3/2})}` 恰当学习器与有界变量复现度下的多项式时间算法（定理 1.3），并建立紧自适应贪心与短证书下界（附录 K–S）。形式化过程同时将批量恢复指数从 `1/51` 实质强化至 **`1/21`**，并发现且修复了附录 S 中的递推缺口（[NOTES.md](DecisionTreesLean/NOTES.md)）。

| 核心归约模块 | Lean 入口与已核验范围 |
| --- | --- |
| **有限主归约与固定搜索** · 定理 B.1（COLT 定理 7） | **同步证明完备性（可满足时存在 `≤ 2^D` 叶精确树）与恢复方向（从任意 `≤ 2^{Dj}` 叶、误差 `≤ 2^{-(W+3)}` 或 `2^{-D}` 的近似树恢复满足赋值），并给出双侧承诺等价与看树前固定的搜索规则。**<br><sub>*Lean：* [`DT.theorem7`](DecisionTreesLean/DT/Finite.lean#L29)、[`DT.promise_gap`](DecisionTreesLean/DT/Finite.lean#L38)、[`DT.theorem7_search`](DecisionTreesLean/DT/Search.lean#L142)。</sub> |
| **单路径见证提取** · 引理 2.1、B.9（COLT 引理 4、15） | **无需对 DNF 项做联合界，直接提取一条覆盖所有项、至多查询 `⌈log₂ S⌉ + 3` 个不同坐标的短零路径。**<br><sub>*Lean：* [`DT.lemma4`](DecisionTreesLean/DT/Path.lean#L157)、[`DT.lemma15`](DecisionTreesLean/DT/Path.lean#L165)。</sub> |
| **批量恢复与动态规划** · 引理 B.2（COLT 引理 8） | **以纯自然数层计数（`t ≥ 60` 时 `79 Φ(60t) ≤ 60 Φ(t)`）将指数从 `1/51` 强化至 `1/21`（`B^{21} ≤ 60120^{21} m^{20} h`）**，另证 `|V|` 轮动态规划精确性及 `K_{100,100}` 阈值反例。<br><sub>*Lean：* [`DT.Network.lemma8`](DecisionTreesLean/DT/Batch.lean#L107)、[`lemma8_dp`](DecisionTreesLean/DT/Bellman.lean#L158)、[`DT.Star`](DecisionTreesLean/DT/Star.lean)。</sub> |
| **种子、覆盖、精确树与影响力** · 引理 B.4、B.6、B.8、F.3（COLT 引理 10、12、14、34） | **互信息种子打包、联合反证支撑、真实二叉决策树编译（`≤ 2^{4P}` 叶）、限制函数总影响力界及非空一致性检验。**<br><sub>*Lean：* [`DT.Scheme.lemma10`](DecisionTreesLean/DT/Seed.lean#L129)、[`DT.Scheme.lemma12`](DecisionTreesLean/DT/Recovery.lean#L53)、[`DT.Layout.lemma14`](DecisionTreesLean/DT/Exact.lean#L110)、[`DT.lemma34`](DecisionTreesLean/DT/Influence.lean#L105)、[`DT.Instance.both`](DecisionTreesLean/DT/Instance.lean#L247)。</sub> |

*核验范围与边界：* `47` 个库模块（`5,655` 行），`1,371` 条已审计声明，`0 sorryAx`，**仅依赖 `[propext, Classical.choice, Quot.sound]`**。[`Dependencies.lean`](DecisionTreesLean/Dependencies.lean) 从 `DT.theorem7` 证明项中机械追踪出全部 7 条核心引理；多模块 LeanChecker 重放与生成的 5,507 行单文件 `leanchecker -v` 核验均已通过（[evidence/README.md](DecisionTreesLean/evidence/README.md)）。Lean 验证的是在显式有限输入（[`ASSUMPTIONS.md`](DecisionTreesLean/ASSUMPTIONS.md) 中的 `Codebook`、`Inputs`、`Geometry`、`GraphTest`、`Layout`、`Parameters`）下的**有限组合归约**；图与编码族的渐近存在构造、渐近运行时间分析、算法上界（定理 1.3）及分裂下界（附录 K–S，含已修复的引理 S.4 / COLT 引理 55）保留在预印本正文与附录中。80 页预印本的附录 X 已将每条 Lean 声明直接映射至 ICML 节号。*（固定常数误差 `ε₀` 在定理 D.1 中导出近似 CSP 后果；固定误差下能否直接推出方格团仍开放。）*

---

## 2. 其余五篇 AI 辅助预印本（仅 PDF）

> [!IMPORTANT]
> **当前状态：** 论文 5–9 目前仅提供 **PDF 预印本**，尚未经过 Lean 4 形式化或外部同行评议。以下摘要转述各自稿件的结论，欢迎独立检验与指正。

---

### 论文 5 — When Score Values Suffice for Deterministic Diffusion Sampling
[PDF（25 页）](papers/03_deterministic_diffusion_sampling.pdf) · *DDIM / 概率流 ODE · Mirafzali & Marinescu (2026) 问题 III.3*

**光靠分数误差小，确定性扩散采样仍会失真；加一条 ReLU 路径预算，即可绕开雅可比矩阵，拿到与环境维数无关的收敛率。**

- **历史背景：** 自 DDIM 与概率流 ODE（Song et al., ICLR 2021）成为快速扩散生成的主流以来，理论界一直卡在一个落差上：随机 DDPM 靠逐步加噪兜底，只需分数 `L²` 误差就能收敛；确定性采样沿自身轨迹外推，已有理论往往被迫假设分数雅可比矩阵同样准确（Mirafzali & Marinescu 2026 综述列为问题 III.3）。
- **核心结果：** 在固定圆周上，分数误差任意小仍会让任意 `N ≥ 2` 步 DDIM（定理 2）与光滑概率流 ODE（任意有限 `L^q` 误差归零、干净 `W₁ > 0.3169`，定理 3）产生常数级偏移。引入等距不变的 ReLU 路径预算 `B(f)` 后，内在覆盖指数为 `k` 的单位球数据达到**脱离环境维数**的 `W₂` 误差 `Õ_K(√(1 + k)(N⁻¹/⁶ + δ¹/¹⁰))`（定理 1、6，推论 7；另给免权重预算的匹配高斯平均采样器）。此外，纯 Lipschitz 控制受限于锐壁垒 `1/√log(1/δ)`（定理 8），而物理非扩张常数 `r Lip(f_r) ≤ L` 在 **`L = 1`** 处呈尖锐相变。
- **关键手法：** 高斯轨道 BV 斜率插值 + 无需对数凹的加权散度恒等式（`−∇² log p_r ⪯ I`），避开指数级 Lipschitz 乘积。

---

### 论文 6 — When Mirror Flow Keeps Turning: Hard-Margin Stationarity Without a Directional Limit
[PDF（31 页）](papers/04_winding_mirror_flow.pdf) · *隐式偏置 · Jacobs & Montúfar (NeurIPS 2026)*

**在亚二次镜像流中，损失可以归零、间隔可以收敛，参数方向却能沿着圆周永远旋转，不收敛到任何极限。**

- **历史背景：** 过参数化网络为何自然倾向最大间隔，是深度学习理论的核心命题。Soudry et al. (2018)、Lyu & Li (ICLR 2020) 与 Ji & Telgarsky (NeurIPS 2020) 确立了欧氏梯度流的经典结论：光滑可定义模型在指数损失下不仅逼近 KKT 点，而且收敛到唯一方向（呼应 Thom 梯度猜想）。**Jacobs & Montúfar（NeurIPS 2026）** 将其推至 `p ≥ 2` 的齐次镜像流，留下亚二次区间 `1 < p < 2` 待解。
- **核心结果：** 整个 `1 < p < 2` 区间内，归一化间隔收敛与所有聚点的 KKT 驻点性质依然成立（定理 2.1）；但方向收敛不再成立——在 `p = 4/3` 的 **ℝ³³** 中，存在全局光滑严格凸（`∇²R ≻ 0`）、o-minimal 可定义（非可分）的镜像势，使轨迹在双指数时钟（`log log t = 3 c^(-κ) + O(1)`）上沿嵌入圆周永不收口（定理 1.1）。同时划清方向收敛恢复的全部区间：固定二次正则、精确幂势、全部二维可定义平面流、一般线性倾斜与强凸范数打分。*（可分亚二次可定义镜像仍开放。）*
- **关键手法：** 紧致对偶单位球归约（命题 3.1）+ 四块 8 维球面 4-设计 + 精确 SDP 矩提升（`c¹⁰⁰ log det` 壁垒）+ Fenchel 共轭。

<p align="center">
  <img src="assets/winding_mirror_flow.png" alt="主块轨迹持续绕嵌入圆周旋转且时钟缩放距离收敛到 3^{1/p}" width="88%" />
  <br />
  <sub><em>没有方向极限的光滑可定义镜像流（论文 6，图 1）：(a) 在 <code>p = 4/3</code> 处，主块轨道在辅助块衰减归零的同时沿 KKT 嵌入圆周持续旋转；(b) 时钟缩放 <code>ℓ_p</code> 距离收敛至 <code>3^{1/p}</code>。</em></sub>
</p>

---

### 论文 7 — One Stabilizer, Two Noise Scales: Heavy-Tail Rate Separation for AdamW
[PDF（26 页）](papers/05_adamw_heavy_tail_separation.pdf) · *大模型优化 · Yu, Tao, Wan, Luo, & Zhang (2026) 开放问题*

**重尾噪声下，AdamW 结构性慢于 SignSGD 与 Lion——用逐坐标独立的 IID 噪声严格收紧 Kim & Fan (2026) 的下界，在全部 `1 < p < 2` 上将极限指数缺口翻倍。**

- **历史背景：** **AdamW**（Loshchilov & Hutter, ICLR 2019）是大语言模型预训练的默认优化器，而实证研究表明 LLM 训练梯度普遍服从重尾分布（仅具 `1 < p < 2` 阶矩，Zhang et al., NeurIPS 2020）。SignSGD 与 Lion 已在该设定下取得维数无关速率 `O(T^{-(p-1)/(3p-2)})`，Yu 等人（2026）由此追问 AdamW 能否通过调参追平；近期 Kim & Fan（2026）用共享符号的成对坐标给出了共享稳定项的 `Ω(T^{-(p-1)/(2p)})` 障碍。
- **核心结果：** 在批大小为 1、零权重衰减时，即便 `(γ_t, E_t)` 在观测当步随机梯度后自适应选取，差距依然显著扩大。在常规有序动量区 `0 ≤ β₁ ≤ β₂ < 1`，`O(T⁴)` 维下的单一固定目标与**逐坐标独立 IID** 加性噪声即可把下界指数下确界进一步压至 **`s_IID(p) = 2(p − 1)² / [p(3p − 2)]`**（定理 3.1）——在全区间将相对 SignSGD/Lion 的极限指数缺口翻倍（例如 `p = 3/2` 时将下界从 `T⁻¹/⁶` 收紧至 `T⁻²/¹⁵`，对照符号法 `T⁻¹/⁵` 缺口达 `1/15`；`p ↓ 1` 时按 `2(p − 1)²` 二次退化）。对反向动量 `β₁ > β₂`，借助守卫条件预言机在 `O(T⁷)` 维把 `(p − 1)/(2p)` 障碍推广到全部固定 `(β₁, β₂) ∈ [0, 1)²`（定理 3.2），且两条定理均推广至无限条件方差（推论 H.1）。
- **关键手法：** 固定总曲率与噪声预算（`Δ = 2, ‖L₀‖₁ = 3, ‖σ₀‖₁ = 2`）下的解耦三尺度分块复制（`D ≫ N ≫ 1`, `u₁ = 1 + δ`），令单一共享标量稳定项 `E_t` 无法兼顾不同尺度的坐标块。

---

### 论文 8 — What ReLU Networks Can Represent and What SGD Can Reach
[PDF（31 页）](papers/06_relu_sgd_reachability.pdf) · *COLT 2026 特邀开放问题 Q1（Feldman, Kamath, & Srebro）*

**宽网络下，分布无关 SGD 确实受限于低维线性表示；但静态表达容量与 SGD 可达预算之间，横着 `2^{n/4} / poly(n)` 倍的指数落差。**

- **历史背景：** 深度学习经 SGD 训练究竟在何种意义上超越线性模型，是核心理论难题。**Feldman、Kamath 与 Srebro（COLT 2026 特邀开放问题）** 指出已知分离均依赖特定输入分布，并在第 1 问中追问：分布无关的 ReLU SGD 学习是否必然蕴含 `dc(ℋ) ≲ ST`。
- **核心结果：** 固定深度 `d ≥ 8`、宽度 `m ≥ C_d(B⁴ + nB)`（`B = η m T`）时，答案肯定——分布无关 SGD 必导出维数 `O_d(nB) ≤ O'_d(ST)` 的精确共享线性表示，且区间非空（可学 `{±x_i}`，定理 4.1、命题 4.2）。另一面，`2^{⌊3n/4⌋}` 张布尔真值表可静态装入同一个 `S = O(n² 2^{n/2})` 权重的 ReLU 架构（静态仅需 `O_ε(n)` 样本），而精确实数 SGD 无论选何正常数步长 `η > 0`，均需 `ST = Ω(2^{3n/4} n^{1/4})`（定理 3.1、命题 3.2）；另附简洁 `TC⁰` 目标（命题 3.4）与有限状态奇偶舍入界（定理 5.1）。*（一般窄网络 Q1 仍开放。）*
- **关键手法：** 多项式符号模式计数 + 跨步长轴 `η ∈ (0, ∞)` 的单变量 Pfaffian 零点界。

---

### 论文 9 — Reachable Targets, Failed Training in Deep Mean-Field Transformers
[PDF（22 页）](papers/07_mean_field_transformers_traps.pdf) · *平均场理论 · Herty & Liu (2026) 第 10 节与注记 8.8*

**单层平均场注意力的全局收敛无法延续到共享权重的深层 Transformer——其中一道 `W₂` 局部极小，连任意固定强度的扩散退火也无法抹平。**

- **历史背景：** 平均场理论（Chizat & Bach, NeurIPS 2018；Mei–Montanari–Nguyen, PNAS 2018）揭示了宽浅层网络的全局收敛；Herty & Liu（2026）将其推进至单层平均场注意力，但在跨深度共享注意力头分布的连续深度 Transformer 上仅得局部结果，全局收敛由此成谜。
- **核心结果：** 以三种独立机制给出否定回答：（1）仅两个质量不等的标量 Token，活跃 Softmax 即令一片 `W_∞`-开集光滑初值（初始 NTK 严格为正）在存在零风险目标时仍收敛至正风险陷阱（定理 3）；（2）三维 `2π` 共振旋转导向次优鞍点，并严格排除任意光滑可逆逐头重参数化实现全局凸化（定理 5、推论 6）；（3）小权重衰减下存在严格非全局 `W₂` 局部极小值，在**每个固定扩散水平 `β ≥ 0`** 下持续存在（定理 7）。同时刻画全局收敛回归的两类条件：单调标量读出与大权重衰减主导曲率（命题 8、10，定理 9）。
- **关键手法：** 活跃 Softmax 二次响应抵消 + 均值与 Ornstein–Uhlenbeck 自由能精确解耦 + 累积方向核二次标度。

---

## 快速本地复现（Lean 4）

安装 [elan](https://lean-lang.org/lean4/doc/quickstart.html)、Git 和 Python 3.10+。三套 Lean 工程统一锁定 **Lean 4.29.1 + mathlib v4.29.1**。

```bash
git clone https://github.com/Lixiaoyiao/learning-theory-lean.git
cd learning-theory-lean

# 1. 论文 1 & 2（直和 + 低秩割 + A.4 ZFC 独立性）
bash scripts/verify.sh                     # Linux / macOS（缓存就绪后可加 --offline）
pwsh -NoProfile -File ./scripts/verify.ps1 # Windows

# 2. 论文 3（Juntas — 438 模块，公理审计 + LeanChecker 内核重放）
(cd JuntasLean && lake update && lake exe cache get && lake build \
  && lake env lean Audit.lean && lake env lean --run Replay.lean)

# 3. 论文 4（决策树 — 47 模块，公理审计 + 证明项依赖追踪 + 内核重放）
(cd DecisionTreesLean && lake update && lake exe cache get && lake build \
  && lake env lean Audit.lean && lake env lean Dependencies.lean && lake env lean --run Replay.lean)
```

论文 1 & 2 的根脚本会自动按 SHA-256 无损重组四分片 LRAT 证书、构建主工程与 A.4 独立核验、校对冻结哈希并打印 51 条公开陈述的公理依赖（内存紧张可先设 `LEAN_NUM_THREADS=2`）。论文 3 与论文 4 的独立洁净目录重编脚本（`verify.py`、`JuntasLean/bundle.py`、`DecisionTreesLean/single.py`）详见各自目录 README。

## 仓库导航

| 路径 | 内容说明 |
| --- | --- |
| [`papers/`](papers/) | 全部 9 篇预印本 PDF（保留原文件名以维持外部链接稳定） |
| [`PublicInterface/`](PublicInterface/) | 论文 1 & 2 的 2 份简明 Lean 4 公开门面（51 条导出陈述） |
| [`LeanPapers/`](LeanPapers/) | 论文 1 & 2 的封版主形式化 Lean 4 源码与有限证书 |
| [`verification/`](verification/) | 论文 1 独立的 A.4 ZFC 独立性证明（锁定 Flypitch） |
| [`JuntasLean/`](JuntasLean/) | 论文 3 的独立 Lean 4 形式化工程（`438` 模块、`RESULTS.md`、`Audit.lean`、`Replay.lean`） |
| [`DecisionTreesLean/`](DecisionTreesLean/) | 论文 4 核心归约的独立 Lean 4 工程（`47` 模块、`ASSUMPTIONS.md`、`Dependencies.lean`、`evidence/`） |
| [`docs/`](docs/) | [`COVERAGE.md`](docs/COVERAGE.md) · [`ERRATA.md`](docs/ERRATA.md) · [`AUDIT_MAIN.txt`](docs/AUDIT_MAIN.txt) · [`AUDIT_A4.txt`](docs/AUDIT_A4.txt) |
| [`scripts/`](scripts/) & [`assets/`](assets/) | 根验证脚本、冻结哈希与 README 配图 |

## 引用与许可

引用本形式化归档仓库请用 [CITATION.cff](CITATION.cff)；引用具体数学结果请注明对应预印本 PDF、定理编号与核验所用的仓库版本。原创代码与 Lean 证明采用 [MIT](LICENSE) 许可证，原创文档与预印本采用 CC BY 4.0，锁定版本的 Flypitch 依赖保留 Apache-2.0（详见 [LICENSES/README.md](LICENSES/README.md)）。
