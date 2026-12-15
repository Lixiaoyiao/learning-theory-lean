# 决策树恰当学习的 Lean 4 有限组合证明

对应英文稿 *The Cost of Returning a Decision Tree under the Uniform Distribution*，引理和定理沿用 COLT 版编号。工程使用 Lean 4.29.1 和 mathlib v4.29.1。

**先读 [DT/Finite.lean](DT/Finite.lean) 中的 `DT.theorem7`，再读 [DT/Reduction.lean](DT/Reduction.lean) 中的 `FiniteReduction` 字段。** 前者列出有限输入和结论，后者展开精度、大小、正确性和恢复保证。[DT/Search.lean](DT/Search.lean) 的 `DT.theorem7_search` 给出在看到近似树之前就能固定的搜索规则。

## 已证明的结论

令 $P$ 为对象数与每个对象的位置数之积，$D=4P$，$R$ 为字母表大小，$W$ 为构造出的项宽上界，$j$ 为大小放大参数。固定满足[有限前提](ASSUMPTIONS.md)的编码、图和参数，得到同一个布尔 DNF 目标 $f$。

- 可满足时，存在一棵至多 $2^D$ 个叶子的树，在整个布尔立方体上精确计算 $f$。
- 从任意至多 $2^{Dj}$ 个叶子、均匀误差至多 $2^{-(W+3)}$ 的树，可以找出一条短零路径、一个至多 $5Pj$ 个标记的覆盖、一个种子及一个满足原约束的赋值。由于 $(W+3)R^{11}\le D$，误差 $2^{-D}$ 也足够。
- 当 $j\ge1$ 时，`DT.promise_gap` 证明原问题可满足与上述大树类中存在满足精度要求的近似树等价。不可满足时，该类的每棵树都严格超过误差阈值。
- 输入位数 $n$ 满足 $3PR^4\le4n$ 和 $n\le4PR^4$。正例密度至多 $1/8$。项数、宽度、叶预算和存储记录的位数均有显式有限界。

这里处理有限组合推理。原论文中对任意充分大规模构造输入图、码和分桶的存在性及用时不属于这个定理。工程中的搜索以有限集合和选择函数表示，使用了 `Classical.choice`。没有给出可直接执行的 SAT 求解器，也没有形式化整个多项式或次指数运行时间分析。

## 按论文编号核对

| 原稿 | Lean 声明与文件 | 证明内容 |
|---|---|---|
| 引理 4 | [DT.lemma4](DT/Path.lean#L157) | 将路径不等式乘以立方体大小和 $2^\tau$，使用自然数计数。允许沿同一路径重复查询。 |
| 引理 15 | [DT.lemma15](DT/Path.lean#L165) | 给出实际输入 $x$，其零路径覆盖所有项，路径上不同查询位数至多 $\lceil\log_2 S\rceil+3$。 |
| 引理 8 | [DT.Network.lemma8](DT/Batch.lean#L107) 和 [lemma8_dp](DT/Bellman.lean#L158) | 在选定请求集合前固定恢复计划，计入重复读取，证明 $B^{21}\le60120^{21}m^{20}h$。最小代价表经过 $\lvert V\rvert$ 轮达到精确值。 |
| 引理 12 | [DT.Scheme.lemma12](DT/Recovery.lean#L53) | 从任意小覆盖产生局部合法列表，再用所有候选者的失败谓词构造同一个反证集合。其种子前提由引理 10 提供。 |
| 引理 14 | [DT.Layout.lemma14](DT/Exact.lean#L110) | 构造真正的二叉决策树。淘汰赛、局部记录、有限探索、分量唯一性和逐项验证都计入最坏叶数。 |
| 引理 10 | [DT.Scheme.lemma10](DT/Seed.lean#L129) | 在有限图几何和混合前提下证明存在性。包括着色抽样、二阶矩、删点、分离、互信息下界和有限次揭示的打包界。 |
| 引理 34 | [DT.lemma34](DT/Influence.lean#L105) | 对任意限制 $g$ 证明 $\sum_i I_i(g)\le2p(g)\log_2(s/p(g))$，含常函数。它是精确树分支的额外推论。 |
| 定理 7 | [DT.theorem7](DT/Finite.lean#L29)、[DT.theorem7_search](DT/Search.lean#L142) | 组合完备性和恢复分支，构造记录码并给出有界搜索及输出正确性。 |

### 三个值得检查的细节

1. [层计数](DT/Layers.lean#L100)直接给出 $79\Phi(60t)\le60\Phi(t)$，要求 $t\ge60$。证明使用双向切边计数，保留平行边的重数。引理 8 的这部分全用自然数，不依赖 Hall、Jensen 或 Hölder。
2. [探索](DT/Explore.lean)和[树编译](DT/Protocol.lean)对任意输入计费，失败探测也会消耗预算。起点保留所有频繁获胜的副本，因此可以省去原稿一轮旗标检查。
3. [揭示引理](DT/Reveal.lean)对每个后验挑选一个信息下降不低于平均值的报告，用归纳证明候选数界。信息量以自然对数计量，互信息按后验基数加权。[GraphTest](DT/GraphTest.lean) 将固定报告字母表的单向二部图混合条件转换成所需形式。

### 两个可核对的边界实例

- [DT.Star](DT/Star.lean) 在 $K_{100,100}$ 上擦除一颗完整星，证明中心代价恰为 3600，且 $t=1$ 时较弱收缩式也失败。这个例子检验阈值条件。
- [DT.Instance.both](DT/Instance.lean#L247) 在同一组有限参数下让唯一的常值约束分别取真、假，构造满足所有输入前提的实例并应用主定理。这里没有数据变量，第一张图为空。这个例子用于排除前提整体矛盾的风险，不能代替一般规模的图和编码构造。

## 复编与审计

在该工程目录执行命令。使用本机已有快照时，Python 3.10 及以上即可，无需下载依赖。

```powershell
python -X utf8 verify.py --jobs 2
```

脚本会在上层目录中寻找原有的 Lean 4.29.1 和 mathlib 快照。移动工程后，可用 `--snapshot <快照根目录>` 指向同时包含 `lean-4.29.1-windows`、`mathlib4-4.29.1` 和 `snapshot-packages` 的目录。脚本为每次运行新建独立输出目录，逐个构建入口可达的模块。默认只运行一个编译进程。

使用标准 Lake 工程时，准备好相应版本的 Lean，初次运行需获取依赖。

```sh
lake update
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean Dependencies.lean
lake env lean --run Replay.lean
```

[Audit.lean](Audit.lean) 会打印主声明及其公理依赖，同时检查项目所有模块的声明，包括私有声明和生成声明。[Dependencies.lean](Dependencies.lean) 可另行追踪主定理的证明项，核对全部七条引理的依赖路径。允许的公理为 `propext`、`Classical.choice`、`Quot.sound`。[Replay.lean](Replay.lean) 以外部依赖为起点，调用 Lean 自带的 LeanChecker 对项目声明进行内核重放。重放使用同一个 Lean 内核，编译器生成的递归执行辅助项按 LeanChecker 的规则跳过。

如需单文件版，可以运行以下命令生成同一组证明，再用已经装有对应版本 mathlib 的环境检查。

```sh
python -B single.py DecisionTrees.lean
lake env lean -DwarningAsError=true DecisionTrees.lean
```

[核验记录](evidence/README.md) 包括实际构建日志、类型和公理清单、重放记录及源文件哈希。[修订记录](NOTES.md) 说明引理 8 和 55 与先前论文版本的关系。
