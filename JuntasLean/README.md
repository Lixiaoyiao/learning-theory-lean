# The Price of Independence in Learning Juntas

这是对《Juntas-COLT.pdf》数学内容的独立 Lean 4 形式化。原文按 SHA-256 标识为 `b9bafcb580135807665d2c14a392df42821e8e270d9308232c0b39cc306565d4`。项目不包含原 PDF 或 TeX。

- [按论文 1–29 号结果查找证明](RESULTS.md)
- [查看核验记录与范围](VERIFICATION.md)
- [所有声明的源码索引](DECLARATIONS.csv)
- [模块入口](Juntas.lean) · [公理审计](Audit.lean) · [独立内核重放](Replay.lean)

## 如何理解结论

最直接的结论是有限概率、代数、傅里叶分析、组合计数、归约中的成功概率和参数极限都可以写成 Lean 中可检查的定理。多个正文结果在附录再次出现，所以 29 个编号有重复。这个索引表示命题对应关系，不表示逐句翻译，也不判定 PDF 中每个等号是否有笔误。

计算困难性保留为前提。Hβ 针对 LWE，S 与 S_poly 针对稀疏带噪奇偶，P 针对二元 LPN，I 针对交织译码。Lean 证明归约和相应的条件推论，没有证明这些密码学假设本身。具体前提写在 [AssumptionH](Juntas/AssumptionH.lean)、[AssumptionS](Juntas/AssumptionS.lean)、[AssumptionP](Juntas/AssumptionP.lean) 和 [AssumptionI](Juntas/AssumptionI.lean)。

**计算模型的边界**。有限程序用概率核、查询树、带输入输出的算法及算术表达式表示。项目证明了样本数、查询数、若干表的容量和位数、运算规模及时间函数的渐近推导。[Resource.Model](Juntas/Realizations.lean) 把统一机器及其最坏运行时间作为外部关系。涉及该关系的下界要求组合程序能在给定预算内统一实现，具体见 `Via`、`ViaCore`、`PassiveRun`、`QueryRun`、`Execution` 和 `XOR.Reduction`。这些实现前提没有在具体图灵机或位级 RAM 语义下消去。不能据此声称论文的每条机器时间断言都已端到端机械验证。

## 与原证明的对应

1. 对于学习器，假设与硬币类型采用有限表示。训练数据用定长样本带表示，允许忽略尾部。成员查询由自适应树表示，预测可以随机化。轨迹以相邻、有共享端点的带标签边表示。
2. 高斯参数用宽度的平方，因而原文宽度 c√d 写作 c²d。信息量估计一般用自然对数，整数取整用二进制对数。熵根的比较使用一致的归一化。
3. 九坐标传输用同余类缩放及剪切完成修正。紧支撑定理证明一个小表的存在性。直接表的权重由公共输入的有理算式表示，算式大小界逐项证明。抽样采用固定次数的拒绝法。部分定义使用经典选择，不能把整个项目当作可运行的密码学软件。
4. LWE 的放大使用较多的独立批次，直接得到指数衰减。在未知训练时钟下，验证样本放在带首以证明截断前缀足够。傅里叶见证使用实平移算子推导。上述替代证明不保证原稿中的每一步都相同。
5. 文末有限枚举报告中的运行次数、参考文献、归约假设的现实可信度、非数学叙述不属于本项目的核验结论。

## 复现

本次实际核验采用分组构建。按 [核验记录](VERIFICATION.md) 可复现相同分组。也可以按下方命令逐文件编译。

使用 `lean-toolchain` 指定的 Lean 4.29.1 和 mathlib v4.29.1。在目录根部执行下列命令，首次获取依赖需要网络。已配置对应版本的本地缓存时可以直接使用现有的依赖。

```sh
lake update
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run Replay.lean
```

另可用 Python 3.10 以上版本做逐模块隔离重编译。以下命令会建立全新的输出目录，若该目录已存在则拒绝覆盖。

```sh
lake env python verify.py --jobs 2 --threads 2 --out verification-run
```

脚本按导入依赖顺序编译，排除原有本项目的 olean，保留外部依赖。默认关闭隐式变量，警告视为错误。公理审计遍历项目公开和私有声明，仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。额外内核重放使用 Lean 发行版附带的 LeanChecker，按规则跳过不安全或部分递归的编译器辅助声明。它仍使用 Lean 内核，不是另一个独立实现的证明检查器。
