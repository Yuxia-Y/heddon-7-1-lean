# Heddon 7.1 的实数松弛与取等分类

2027 年 1 月 1 日 · Lean 4.24.0 · Mathlib v4.24.0

本包针对 [C. Heddon, Hexagon 2612.02431v1](https://hexagonmath.org/pdf/2612.02431v1#page=26) 的第 26 页猜想 7.1 和紧接着的取等问题。目标函数、实数约束和两族公式见原文第 3 页的式 (1.3)、(1.4)、(1.6) 至 (1.10)。

## 核对结论

先读 Heddon_7_1_Lean.pdf 的第 1、7 页，再打开 Heddon.lean。该文件开头给出原题的定义，末尾给出两条无额外数学前提的定理。

- `Square.heddon_7_1` 对每个自然数 m ≥ 3 和实数 d > 1，证明 Gm 在原实数松弛域上的值集有最大元 2 log m + max(Φmatch, Φside)。Lean 中的 IsGreatest 包含存在性。
- `Square.heddon_equality` 对任意输入 X，证明它可行且达到最大值，当且仅当它来自得分不低于另一族的一个纯族，并满足精确计数条件。两族打平也不允许在同一最优列表中混用。
- `StatementCheck.lean` 另用原论文的行优先记法逐项写出约束和公式，证明经转置得到相同的最大值命题。工程主文件用 X i j 表示第 j 行的第 i 个坐标，这份核对文件用 X j i。转置检查复用主定理。
- `Verify.lean` 输出两条主定理的签名和公理依赖，发现预期集合之外的公理就报错。

本包主证明的 19 个源码模块都通过了编译及 Lean 内核重放。主源码无 sorry、admit、native_decide 或新增公理。两条主定理的依赖都只有 propext、Classical.choice、Quot.sound。重放与编译共用同一个 Lean 版本，不能替代对形式陈述和原论文之间对应关系的外部审阅。没有对首创性作出判断。

## 复现

已装 Elan、Git 和 Python 3 的环境可在解压后的工程根目录运行以下命令。首次安装依赖需要网络和磁盘空间。

```sh
lake update
lake exe cache get
lake build Heddon
lake env lean Verify.lean
lake env lean StatementCheck.lean
lake env python3 replay.py
```

若只想在已有 Mathlib v4.24.0 的环境中核查主定理，可独立运行单文件。此命令不依赖工程里已编译的 Heddon 模块。

```sh
lake env lean -j2 standalone/Standalone.lean
```

单文件由 flatten.py 从 19 个主模块按依赖顺序合并。不要在同一 Lean 会话里同时导入模块版和单文件版，因为它们声明相同的名字。需要多核时，`lake env python3 replay.py 2` 可并行重放两个模块。默认逐个重放以限制内存。

本次使用 Linux x86-64、Lean 4.24.0（797c613e）以及本地预备的 Mathlib v4.24.0 及其锁定依赖，以 LEAN_PATH 配置库路径，直接用 lean -j3 -o 各模块的方式构建。没有测试从空目录联网下载依赖。项目包不含预编译目标、缓存或工具链二进制。

## 证明结构

| 需要核查的数学步骤 | 文件与结论 |
|---|---|
| 原题的定义、从实数预算回到原目标 | Heddon.lean 中的 Face、Gm、answer、scale_G、families_trans |
| 实分析和内核整数指数上界 | Base.lean 中的 logMean、row_strict、expo_correct、exclude_middle |
| 15 个点对每个线性泛函都足够 | Hull.lean 的 hull 直接由三角约束证明，Faces.lean 证明所列顶点可行 |
| 只需检查同分顶点和跨层交点 | Select.lean 的 choose_row 通过一个线性泛函选出候选行。Reduce.lean 的 reduce_rows 证明逐行替换后原列表不变或得分严格增加 |
| 向外取整、候选表和实数不等式 | Boxes.lean、Menu.lean、Checked.lean、Faces.lean、Sound.lean、FullMiddle.lean。由精确定义重建 46、44、28 个中间层记录，并证明每行符合 Certified。middle_complete 不再假定任何表格证书 |
| 两个可能获胜的层排除非纯行 | Penalty.lean、Ends.lean、Matches.lean。单独处理全 1 行以及奇数取整误差 |
| 两族内部最大值和计数的充要条件 | Family.lean、Optimal.lean、Witness.lean。布尔序列编码两种匹配方向、四种边。计数条件见 Balanced、Next、OptimalSide |
| 合并所有层并证明可达 | Layers.lean 的 layer_finish 和 inside_gap，GlobalResult.lean 的 normalized_sharp 与 attained |

每一层的候选列举均以来源计数，允许重复。指定顶点以外的 45 个交点只用于第 2 层的一个切线界。没有把该界扩展到去掉指定顶点后的整个截面。

## 日志和辅助材料

- logs/modules.log 收集交付源码各模块成功编译的退出码、耗时和输出。logs/axioms.log、logs/row-major.log 分别是公理检查和行优先版本的结果。
- logs/kernel-replay.log 为逐模块重放结果。ReplayCheck.lean 对每个模块先加载直接依赖，再把该模块的逻辑声明交给 Lean.Environment.replay。总计 608 项声明，包括定义和自动生成的辅助项。唯一跳过的是编译器自动生成的运行时代码 Replay.bits._unsafe_rec。逻辑函数 Replay.bits 本身已重放。额外公理、其他不安全项或部分定义会导致检查报错。
- `python3 -I square_check_v2.py` 可用 Python 3.10 以上的标准库独立复算中文稿的有限表，输出见 logs/finite.log。Lean 不调用这个脚本。Lean 用有向舍入和重复平方证明所需阈值，Python 另用泰勒余项检查六位小数。
- `lake env lean TieReduction.lean` 验证第 6 页附论中的幂等式和非退化条件，输出见 logs/tie.log。附论最后应用格尔丰德–施奈德定理的超越性结论只在中文稿中论证。主定理和取等分类均不依赖附论。
- 数学范围为实数松弛中的六维对数秩数据。没有形式化实际张量的可实现性、换基分类、谱目标 Em 或其他几何布局。

## 交付检查

主证明共 2,776 行，含 227 个显式 lemma 或 theorem 声明。合并版 standalone/Standalone.lean 共 2,841 行，已在同版本 Mathlib 下独立运行，退出码为 0，输出见 logs/standalone.log。辅助文件 Verify.lean、StatementCheck.lean 和 TieReduction.lean 另行检查，不计入这 19 个模块。

Heddon_7_1_Lean.tex 是中文稿的 XeLaTeX 源文件。它使用 Linux 的 Noto CJK、DejaVu Sans Mono 与 Latin Modern Math 字体，其他平台可能需要改动字体路径。SHA256SUMS 供核对解压后的文件使用。
