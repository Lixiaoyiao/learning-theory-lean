# 机器学习理论开放问题与 Lean 4 形式化

[English](README.md) · **简体中文** · [GitHub 仓库](https://github.com/Lixiaoyiao/learning-theory-lean)

本仓库收录 AI 辅助数学研究及 Lean 4 形式化成果。各篇稿件在披露声明中说明生成式 AI 的使用情况。前两篇预印本的核心结果经过机器核验。其余五篇仅提供 PDF，尚未做 Lean 4 形式化或接受外部同行评议。七篇 PDF 均为使用会议模板排版的署名预印本。

**机器核验。** 封版基线使用 Lean 4.29.1 和 mathlib v4.29.1 完成构建。主工程的导入闭包包含 759 个 Lean 源文件，对应 3,871 项 Lake 构建任务。公理审计覆盖主工程的 11,800 项定理声明，以及独立 A.4 核验的 5,821 项定理声明，合计 **17,621 项均不依赖 `sorryAx`**。基线统计早于两份公开门面文件。主审计列明有限枚举的依赖，A.4 审计只涉及 Lean 的三个标准公理。[主工程审计](docs/AUDIT_MAIN.txt) · [A.4 审计](docs/AUDIT_A4.txt)

发布验证覆盖主工程、随仓库分发的依赖库、A.4 和两份公开门面，共完成 4,533 项 Lake 构建任务。脚本复现两组公理审计，并打印了 51 项公开定理的公理依赖。

**独立审阅。** Lean 核验的是形式化后的陈述及其模型和可测性假设。欢迎通过 GitHub Issues 或 Pull Requests 对照原题、稿件和 Lean 陈述进行独立审阅。可先查看公开门面，再用覆盖表核对定理编号和条件。[覆盖范围与模型条件](docs/COVERAGE.md)

## 1. 核心结果已用 Lean 4 核验的两篇预印本

### 论文 1　When Learning Tasks Meet — Direct Sums for Risk, List Width, and Dimension

[预印本](papers/01_direct_sums_learning_theory.pdf) · [Lean 公开门面](PublicInterface/DirectSumsMain.lean) · [Hanneke、Moran 和 Waknine 的 COLT 2024 开放问题短文](https://proceedings.mlr.press/v247/hanneke24c/hanneke24c.pdf)

下表对应原短文 §3.1 未编号的分布无关问题和 Q1–Q6。各因子概念独立选取，预测采用整向量损失。分布无关模型下，训练行独立同分布，每行内部允许相关性。

| COLT 2024 问题 | 已核验结果与适用范围 |
| --- | --- |
| §3.1　分布无关的可实现风险 | **定理 2.1。** 乘积风险与 `min(1, r R_H(n))` 同阶。标注分布可以让每个有限样本几乎处处可实现，允许各样本使用不同的实现目标。可数离散模型自动满足可容许性条件。一般可测模型要求相应的可测单包含规则及单样本识别规则。覆盖有限和无限 DS 情形。 |
| Q1　固定输入边际 | **定理 2.2 与附录 A。** 逐目标完备模型和联合 Borel 模型都给出联合学习渐近节省的实例。A.4 的独立性证明针对一个明确的一阶 ZFC 闭句，其中输入和标签空间以可数分离生成族表示。正向模型使用标准 Borel 标记圆。两种预测约定分别陈述。 |
| Q2　一致收敛 | **定理 4.1。** 乘积图维数可达到锐阶 `Θ(rd log(2r))`，另有类达到锐下端点。一般测度模型中的一致偏差界要求损失可测，并存在可数逐点损失核心。 |
| Q3　不可知风险 | **定理 3.1–3.2 与推论 3.3。** 单任务风险曲线完全相同的类，其乘积风险可以具有不同量级。无对数风险界在 DS 和 Natarajan 维数参数上是锐的，最坏放大率的阶为 `min(r, √n)`。一般可测风险界使用可测单包含规则和有限迹选择，放大率上界还要求相应的类及其幂满足可容许性条件。 |
| Q4　PAC 列宽的乘积 | **定理 5.1(a)。** 在离散 PMF PAC 模型中，独立非退化因子的 PAC 列宽精确相乘。Lean 结果也覆盖有限个异质因子。 |
| Q5　从压缩宽度到 PAC 列宽 | **定理 5.1(b)。** 在离散 PMF 模型中，边际压缩宽度为 `a,b` 时，乘积 PAC 列宽恰好遍历 `ij`，其中 `1 ≤ i ≤ a` 且 `1 ≤ j ≤ b`。达到这些值的例子使用可数离散输入和标签空间上的全定义类。 |
| Q6　四种维数的规模 | **定理 4.1、命题 4.2、定理 6.1–6.2 与 7.1–7.2。** 双因子乘积的图维数、Natarajan 维数、Littlestone 维数和普通 DS 维数相对于边际维数呈线性增长。锚定的 Natarajan 和 Littlestone 公式是精确的。有一个五输入点概念类的普通 DS 维数为 2，其平方的维数为 5。普通 DS 极值满足 `M(1,b)=b+1`（`b ≥ 1`）及 `M(2,b)=b+3`（`b ≥ 2`）。跨秩结果核验了阈值 `q=kℓ` 和高秩加性区间。部分有限证书使用 `native_decide` 或位向量核验，依赖见审计记录。 |

[COLT 2024 配套论文](https://proceedings.mlr.press/v247/hanneke24b/hanneke24b.pdf#page=27)附录 C 的第 6 问研究**乘积压缩宽度**。一般端点已证明是锐的，两个独立因子的压缩宽度均为 2 时能否得到乘积宽度 3，仍是开放问题。普通 DS 的细化极值 `M(3,3)` 已确定属于 `{7,8}`，精确值仍未确定。

### 论文 2　Agnostic Learning Through Low-Rank Cuts — Halfspaces and Bounded-Read DNF

[预印本](papers/02_agnostic_low_rank_cuts.pdf) · [Lean 公开门面](PublicInterface/LowRankCutsMain.lean) · [Gopalan、Kalai 和 Klivans 的 COLT 2008 开放问题短文](https://www.cs.utexas.edu/~klivans/q3a.pdf)

| 稿件条目 | 已核验结果与适用范围 |
| --- | --- |
| 定理 1.1　半空间的成员查询学习 | 均匀布尔立方体上的非恰当学习器允许任意布尔目标。它以至少 `2/3` 的概率达到误差 `OPT + ε`，时间关于维数和逆精度联合多项式有界。串行代价包括查询、随机位和位运算。训练后的预测器独立于目标查询接口。核验范围是渐近联合多项式结论，原稿式 (8) 的具体指数未逐项对齐。 |
| 注记 3.2　布尔组合 | 固定数量的半空间允许任意布尔组合规则。割秩界可代入串行学习器，在半空间数量固定时得到多项式代价。 |
| 定理 1.2　有界读取 DNF | 在未知的至多 `k` 个坐标之外，若每个变量至多出现在 `r` 项中，学习器可处理含至多 `s` 项的 DNF。固定 `r` 时，代价具有原稿中的形式 `poly_r(n,s,2^k) exp(O_r((1+log(1/ε))²))`。串行模型计入规格化二进有理精度参数的编码长度，并覆盖零维常量情形。 |
| 定理 2.2　低秩割框架 | 对给定变量顺序，若布尔比较类在各割上满足定理的近似条件，均匀布尔立方体上的框架提供统计保证、串行训练代价以及独立求值代价。 |

定理 1.1 正面回答了 COLT 短文中的半空间问题。其主问题，即对**一般多项式规模 DNF** 进行联合多项式时间的成员查询不可知学习，仍然开放。稿件讨论范围内，半空间的联合多项式时间恰当不可知学习也仍然开放。

## 2. 其余五篇 AI 辅助预印本（仅 PDF）

以下是五篇稿件各自报告的结果，尚未经过 Lean 4 形式化或外部同行评议。欢迎提出更正和独立核查。

1. **[When Score Values Suffice for Deterministic Diffusion Sampling](papers/03_deterministic_diffusion_sampling.pdf)**。研究 Mirafzali 和 Marinescu 的问题 III.3，即在无需单独控制分数函数雅可比矩阵精度时，能否得到按内在维数表述的 DDIM 与概率流保证。稿件用圆周构造说明仅控制分数函数值的误差不足，并在路径和几何预算下给出关于维数的一致保证。
2. **[When Mirror Flow Keeps Turning: Hard-Margin Stationarity Without a Directional Limit](papers/04_winding_mirror_flow.pdf)**。研究 Jacobs 和 Montúfar 关于隐式偏置的次二次时间尺度问题。稿件在指定的径向约束下推广归一化间隔收敛和聚点驻点结论，并构造一个光滑可定义的例子，其方向聚点遍布一个圆周。
3. **[One Stabilizer, Two Noise Scales: Heavy-Tail Rate Separation for AdamW](papers/05_adamw_heavy_tail_separation.pdf)**。研究 Yu 等人提出的重尾随机噪声下能否达到符号法速率的问题。稿件在批大小为 1、权重衰减为零且使用共享标量控制的条件下给出速率分离，并在指定动量范围内构造了坐标独立的 IID 加性噪声例子。
4. **[What ReLU Networks Can Represent and What SGD Can Reach](papers/06_relu_sgd_reachability.pdf)**。研究 Feldman、Kamath 和 Srebro 在 COLT 2026 提出的 ReLU 网络经分布无关 SGD 学习是否蕴含低维线性表示的问题。稿件在充分宽、深度固定的条件下证明了相应蕴含，并区分静态表示规模与指定 SGD 协议所需的预算。
5. **[Reachable Targets, Failed Training in Deep Mean-Field Transformers](papers/07_mean_field_transformers_traps.pdf)**。研究 Herty 和 Liu 关于单层平均场注意力的全局收敛能否推广到共享注意力头分布的连续深度模型的问题。稿件构造了目标可实现但训练失败的例子，也给出了在标量单调性和正则化条件下能够全局收敛的情形。

## 快速验证

安装 [elan](https://lean-lang.org/lean4/doc/quickstart.html)、Git 和 Python 3.10 或更高版本。在仓库根目录运行验证脚本。脚本使用锁定的 Lean 工具链和依赖，构建主工程与 A.4 核验工程，核对冻结门面的文件哈希，并打印公开陈述使用的公理。

```text
git clone https://github.com/Lixiaoyiao/learning-theory-lean.git
cd learning-theory-lean
```

```bash
bash scripts/verify.sh
```

```powershell
pwsh -NoProfile -File ./scripts/verify.ps1
```

首轮运行可能下载依赖并填充 Lake 本地缓存。缓存准备好之后，可传入 `--offline` 跳过 Mathlib 缓存下载。验证脚本从四个受 Git 跟踪的分片按字节重组大型 LRAT 证明证书，并在构建前核对 SHA-256。Git 忽略重组后的文件及新生成的审计日志，日志写到 `.lake/verification/`。在启用 Lean 的编辑器中打开任一公开门面，即可查看定理签名及假设。

有限证书的构建可能需要较多内存。在内存有限的机器上，运行前可将 `LEAN_NUM_THREADS` 设置为较小的正整数。

## 仓库导航

| 位置 | 内容 |
| --- | --- |
| [`papers/`](papers/) | 按上文顺序排列的七篇预印本 PDF |
| [`PublicInterface/`](PublicInterface/) | 两份附带说明的简明 Lean 定理门面 |
| [`LeanPapers/`](LeanPapers/) | 封版的主形式化源文件和有限证书 |
| [`verification/`](verification/) | A.4 独立性的形式化核验 |
| [`docs/COVERAGE.md`](docs/COVERAGE.md) | 已核验的结果、适用假设和附录覆盖范围 |
| [`docs/ERRATA.md`](docs/ERRATA.md) | 勘误、反例及陈述对齐说明 |
| [`docs/AUDIT_MAIN.txt`](docs/AUDIT_MAIN.txt)、[`docs/AUDIT_A4.txt`](docs/AUDIT_A4.txt) | 公理审计记录 |
| [`scripts/`](scripts/) | 验证命令及冻结文件哈希 |

## 引用与许可

引用形式化仓库时，请使用 [CITATION.cff](CITATION.cff)。引用数学结果时，请注明对应预印本、定理编号和核验所用的仓库版本。

原创代码与 Lean 证明采用 MIT 许可证，原创文档与预印本采用 CC BY 4.0 许可证，锁定版本的 Flypitch 依赖保留 Apache-2.0 许可证。[许可条款](LICENSES/README.md)
