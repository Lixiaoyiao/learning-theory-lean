# 论文命题与 Lean 源码对照

点击定理名可进入定义所在文件。条目使用源码中的局部名称。带有前提的结果须连同原定理的全部量词和条件阅读。

| 号 | 论文结果 | Lean 入口 | 范围 |
|---:|---|---|---|
| 1 | 独立均匀样本下的下界 | [`polynomial_lower_1`](Juntas/OneConditional.lean#L57) · [`endpoint_lower_1`](Juntas/OneConditional.lean#L63) · [`three_classes_1`](Juntas/OneConditional.lean#L68) | 以统一实现的开销及 Hβ 为前提。覆盖 junta、决策树和 DNF。 |
| 2 | 成对样本与轨迹 | [`paired_upper`](Juntas/PairCost.lean#L66) · [`lower_bound_2`](Juntas/TwoConditional.lean#L72) · [`polynomial_lower_2`](Juntas/TwoConditional.lean#L79) | 上界由两种观测的实际分布证明。下界使用有限读样本模拟及 Hβ。 |
| 3 | 九坐标仿射传输 | [`affine_transport`](Juntas/Fibers.lean#L108) · [`transport_pointwise`](Juntas/Fibers.lean#L119) · [`program_correct`](Juntas/ExactTickets.lean#L48) | 对任意容许的实概率成立。有理版本另给出权重算式与整数表界。 |
| 4 | 不相交奇偶块的时间与样本权衡 | [`upper_4`](Juntas/TradeUpper.lean#L12) · [`lower_4`](Juntas/AssumptionS.lean#L82) · [`unrestricted_4`](Juntas/TradeConsequences.lean#L32) · [`product_impossible`](Juntas/TradeConsequences.lean#L14) | 上界含样本预算、恢复率和枚举次数的指数。下界条件含 S 和统一实现开销。 |
| 5 | 随机通道的平衡 | [`balance`](Juntas/Balance.lean#L62) · [`balanced_prior`](Juntas/Channel.lean#L14) | 有限随机矩阵，含先验非负性和守恒。 |
| 6 | 多数函数的线性换基 | [`majority_basis`](Juntas/MajorityBasis.lean#L149) · [`uniform_disjoint_parities`](Juntas/ParityMap.lean#L100) | 奇数块、截断误差、可逆性、标签保持和均匀性。 |
| 7 | 独立样本与成员查询 | [`hybrid_exact`](Juntas/Coupon.lean#L61) · [`removeMQ_correct`](Juntas/Tapes.lean#L85) · [`lower_7`](Juntas/AssumptionS.lean#L93) · [`query_impossible`](Juntas/TradeConsequences.lean#L61) | 自适应二分查询与共享样本逐一模拟答案串。下界依赖 S。 |
| 8 | 树和 DNF 的成员查询下界 | [`structures_8`](Juntas/EightEleven.lean#L14) · [`unbounded_size`](Juntas/EightEleven.lean#L48) | 分别使用定量 S 或多项式时间版本。按 n=N² 子序列推出矛盾。 |
| 9 | 学习到交织译码的归约 | [`Hardware.finite_21`](Juntas/FiniteDecoder.lean#L74) · [`conditional_21`](Juntas/AssumptionP.lean#L80) | 先证明两个具体算法的无条件二择一，再在 P 及实现开销前提下推导搜索结论。 |
| 10 | 奇偶块的上界细节 | [`blocks_exact`](Juntas/Upper.lean#L57) · [`upper_ten`](Juntas/Cap.lean#L32) · [`upper_4`](Juntas/TradeUpper.lean#L12) | 对任意合法的块长，含符号测试、插值、二元消元和有限样本计数。 |
| 11 | 任意可计算参数因子 | [`scan`](Juntas/Diagonal.lean#L11) · [`size_feasible`](Juntas/Diagonal.lean#L81) · [`no_fpt_11`](Juntas/EightEleven.lean#L60) | 给定 F 及其逐输入停机步数。共享预算的对角论证使用多项式版本的 S。 |
| 12 | 植入 XOR | [`proposition_12`](Juntas/Twelve.lean#L36) · [`finite_12`](Juntas/FiniteXor.lean#L35) · [`conditional_12`](Juntas/XorConditional.lean#L64) · [`polynomial_12`](Juntas/XorConditional.lean#L97) | 指定响应列的搜索问题。以独立空白对照估计接受率差，位置间可共享样本。时间推论分别用 P 及其多项式版本。 |
| 13 | LWE 的 d³ 样本归约 | [`reduction_13`](Juntas/Thirteen.lean#L23) · [`reduction_eventually`](Juntas/Eventual.lean#L51) · [`Ready.fixed`](Juntas/Ready.lean#L32) · [`Ready.auto`](Juntas/SourceProgram.lean#L21) | 平方宽度参数。含离散化、有限抽样和预运行截断。对每个固定秘密的保证强于对均匀秘密的平均保证。 |
| 14 | 仿射传输的完整版本 | [`transport_pointwise`](Juntas/Fibers.lean#L119) · [`compact_transport`](Juntas/TransportSize.lean#L24) · [`pointwise`](Juntas/FiberTable.lean#L75) · [`budget`](Juntas/ExactTickets.lean#L64) | 两种证书。紧支撑表示至多 q⁹ 项，直接列表至多 7q²⁰ 项。未把二者的大小界混用。 |
| 15 | 半区间边缘修复 | [`half_interval`](Juntas/Half.lean#L98) · [`repaired_data`](Juntas/Repaired.lean#L24) · [`centers`](Juntas/OutputCircuit.lean#L52) · [`density`](Juntas/OutputCircuit.lean#L78) | 逐剩余类缩放预权重，恢复精确的类边缘分布。 |
| 16 | 剪切与消去 | [`effect_of_change`](Juntas/Cancellation.lean#L75) · [`shear_affine`](Juntas/Shear.lean#L28) · [`corrected_shear`](Juntas/EdgeSum.lean#L17) | 使用带偶系数的可逆剪切和零误差原子的精确贡献。 |
| 17 | 离散高斯卷积 | [`integer_coset_convolution`](Juntas/Coset.lean#L47) · [`convolution_test`](Juntas/Coset.lean#L69) · [`ordinary_convolution`](Juntas/Coset.lean#L75) | 用泊松求和获得平滑界。宽度的平方作为方差型参数。 |
| 18 | 稀疏秘密归约 | [`sparse_secret_reduction`](Juntas/SparseSecret.lean#L42) · [`sparse_constant`](Juntas/SparseSecret.lean#L55) | 矩阵转置、逐行替换、混合差和统计损失。 |
| 19 | 样本放大 | [`reuse_planted`](Juntas/Reuse.lean#L83) · [`reuse_null`](Juntas/Reuse.lean#L76) · [`d_cubed_gap`](Juntas/Amplification.lean#L44) | 共用原始样本。正确猜测与空白分布分别计费，不假定猜测之间独立。 |
| 20 | 对数与更小的相关位数 | [`near_lower_20`](Juntas/OneConditional.lean#L76) · [`tiny_lower_20`](Juntas/OneConditional.lean#L84) · [`endpoint_1`](Juntas/One.lean#L39) | 对相应尺度的参数替换、熵条件及时间增长率。 |
| 21 | 交织译码的完整版本 | [`decoding_21`](Juntas/TwentyOne.lean#L76) · [`Hardware.finite_21`](Juntas/FiniteDecoder.lean#L74) · [`conditional_21`](Juntas/AssumptionP.lean#L80) | 指定有序支撑和非零行条件分布。成功率大于 1/2，或 LPN 绝对优势至少 1/(40M)。 |
| 22 | 有限域上的分离事件 | [`separation_probability`](Juntas/Separation.lean#L50) · [`separation_conditioned`](Juntas/Separation.lean#L81) · [`values_separated`](Juntas/TwentyOne.lean#L40) | 随机矩阵及非零行条件下的概率界。 |
| 23 | 512 位块的换基和稳定性 | [`word_basis`](Juntas/WordBasis.lean#L21) · [`syndrome_basis`](Juntas/Syndrome.lean#L82) · [`syndrome_transport`](Juntas/SyndromeLaw.lean#L52) | 包括有限域表示、局部换基与综合征通道。 |
| 24 | 带符号的混合替换 | [`row_replacement`](Juntas/Replacement.lean#L26) · [`rank_gap`](Juntas/Pivot.lean#L40) · [`capped_gap`](Juntas/CappedRank.lean#L68) | 秩失败只扣一次。校正符号作用于最终测试结果。 |
| 25 | 两种参数区间 | [`logarithmic_25`](Juntas/TwentyFive.lean#L45) · [`iterated_25`](Juntas/TwentyFive.lean#L58) · [`logarithmic_hardness`](Juntas/AssumptionI.lean#L30) · [`iterated_hardness`](Juntas/AssumptionI.lean#L47) · [`clock_hardness`](Juntas/AssumptionI.lean#L57) | 把 P 和 I 分开写作前提。首个区间的猜测指数系数为 256c。 |
| 26 | 受限仿射子空间查询 | [`restricted_26`](Juntas/TwentySix.lean#L36) · [`full_matrix_26`](Juntas/TwentySix.lean#L41) | 下界局限于规定的自适应查询模型。全矩阵上界计数子空间测试，不给一般计算下界。 |
| 27 | 距离与覆盖 | [`lemma_27`](Juntas/TwentySeven.lean#L34) · [`distance_coverage_limit`](Juntas/TwentySeven.lean#L42) · [`Critical.digits`](Juntas/CriticalDigits.lean#L29) | 临界根、有限窗口与极限。δ/4 位于 0.1245117 与 0.1245118 之间。 |
| 28 | 傅里叶阶与代数免疫性 | [`structure_28`](Juntas/TwentyEight.lean#L25) · [`order_fraction`](Juntas/TwentyEight.lean#L19) | 同时失败概率至多 4/2^(10k)，包含任意布线及无关位。 |
| 29 | 算术构造的低阶证据 | [`arithmetic_29`](Juntas/TwentyNine.lean#L29) · [`coefficient_lower`](Juntas/CoefficientGrid.lean#L53) · [`exact_learning`](Juntas/Spectral.lean#L68) · [`attack`](Juntas/BinaryEncoding.lean#L37) · [`attack_rate`](Juntas/WitnessRate.lean#L67) | 实平移算子给出 Db+Dk+1 阶界，另证离散系数间隔、恢复概率及枚举规模。 |
