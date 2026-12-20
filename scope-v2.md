# 第二稿的自然语言与 Lean 命题核对

核对由独立 AI 代理完成。主代理在署名版中更新了本文的行号和修改记录。署名、分类及贡献说明没有改变已核对的游戏规则和数学结论。

**定理 3 的全部四个最小值与 Lean 声明逐项一致。推论 4 的周期上界也一致。均值部分证明了更强的显式误差界，足以推出论文的渐近式。** 第一稿缺少的 13 个余数类与均值估计已在第二稿补上。以下核对第二稿论文及其源码的数学含义，内核回放以本版构建日志为准。

## 游戏与两种最小值

第二稿第 1 页（`main.tex` 第 56–66、77–87 行）的递推、参数和定理 1 沿用第一稿。核对时 `Core.lean`、`Rows.lean`、`Main.lean` 和第一次审计新增的 `Bridge.lean` 均与上次核验版本逐字节相同。

- `Bridge.lean` 第 7–16、30–86 行直接以非负后继 m 满足 `n=m+s` 定义走法，s 为 4、6、10、c 之一。胜负递推和 mex 递推各有已构造的唯一解。证明适用于所有整数 c>10，因而同样适用于新增分支。
- `Main.lean` 第 75–78 行与 `Bridge.lean` 第 17–27、87–122 行把 `Exact` 和 `Earliest ∧ Shortest` 双向对应。更早起点可以试任意正周期，更短周期可以试任意起点。原 `Delay.result`、`Bridge.paper` 的全称参数 k≥1 仍然有效。

## 定理 3 覆盖所有 c>10

论文第 4 页（`main.tex` 第 245–262 行）对应 `Mean.lean` 第 7–94 行。令 `k=c/14` 取整，`r=c%14`，`d=14k²+47k+10`。下表为从 `cycleLen`、`wStart`、`gStart` 和各分支声明分别化简得到的同一组结果。

| r | 两序列的最短周期 | 胜负最早起点 | SG 最早起点 | 证明入口 |
|---|---:|---:|---:|---|
| 0、11、12、13 | c+4 | 0 | 0 | `Classes.lean` 第 53、611、663、715 行 |
| 1 | 14 | d | d+8 | `Main.lean` 第 216 行 |
| 2 | c+18 | 0 | c+10 | `Classes.lean` 第 128 行 |
| 3 | 7 | c+5 | c+9 | `Classes.lean` 第 219 行 |
| 4 至 10 | 14 | 0 | 0 | `Classes.lean` 第 283–566 行 |

`table` 枚举 r 的 14 种可能，k 没有上限。余数 11–13 直接取 k，保留了 c=11、12、13。其余分支由 c>10 保证 k≥1。余数 2、3 的 c=16、17 单独由 `data2`、`data3` 覆盖。与第 4 页词表核对，余数 2 的周期词长为 14k+20，前缀长为 14k+12，余数 3 的周期词长为 7，前缀长也为 14k+12。前缀长度指 SG 起点。对应胜负起点分别提前到 0 和 c+5。

`Windows.lean` 第 48–79、118–189、198–246 行分别处理重复窗口、唯一的二进制标记、胜负起点前移和边界失配。`Both c w g p` 中 w、g 是两个起点，p 是共同的最短周期。`Delay.Table.paperTable` 则明确量化任意满足游戏递推的两条序列，给出两条 `Earliest` 和两条 `Shortest`。以两条递推的已构造解代入，Lean 接受该实例，前提确实可满足。

## 推论 4 的周期界与均值

论文第 4 页（`main.tex` 第 285–294 行）和第 6 页（第 379–385 行）对应 `Mean.lean` 第 96–237 行。`Delay.Table.corollary4` 有三部分。

1. 对所有 c>10，都存在两个起点及公共周期 p，满足 `Both` 且 p≤c+18。`Both` 直接绑定原游戏并包含最小性，不能随意选两条常值序列或随意缩短周期。
2. 对所有 c>10，`onset c` 是胜负序列的最早起点。此项提供下一项所需的具体函数。
3. 对任意逐点选取真实最早起点的函数 f、任意 N≥14，有两条整数不等式。`sumThrough` 使用 `List.range' 11 (N-10)`，首项 11，末项 N，共 N−10 项。第 214–237 行证明这个和等于 `total N`。c≤10 处的函数值从不进入求和。

设 S 为该和。两条不等式恰好限制 `588S` 与 `N²(N−10)` 的差的绝对值不超过 `1176N(N−10)`。N≥14 时分母 `588(N−10)` 为正，除回即得

```
|S/(N−10) − N²/588| ≤ 2N .
```

Lean 直接证明清分母后的整数不等式，没有对均值做自然数除法。取常数 2、阈值 14 即为论文的 O(N)。从整数不等式转换为实数渐近记号是这里的数学解释，源码没有使用实数渐近库。N≥14 只约束误差界，周期上界仍从 c=11 开始。

独立验算每组 `14k+1,…,14k+14` 的和，只有余数 1、3 非零，贡献 `14k²+61k+18`。由 S(14)=0 逐组相加，得到 `6S(14(x+1))=28x³+225x²+305x`，与 `complete` 第 162 行和第 6 页一致。

## 直接复核与表述建议

本次通过 Lean 4.19.0 的标准输入检查声明类型及下列实例。两处全称前提均可由库内已证结论满足。边界求和也通过了计算检查。

```lean
import Mean
open Delay Delay.Table
example (c : Nat) (h : 10 < c) :
    Bridge.Earliest (outcome c) (wStart (c/14) (c%14)) ∧
    Bridge.Shortest (outcome c) (cycleLen (c/14) (c%14)) ∧
    Bridge.Earliest (grundy c) (gStart (c/14) (c%14)) ∧
    Bridge.Shortest (grundy c) (cycleLen (c/14) (c%14)) :=
  paperTable c h _ _ (Bridge.play_from_source h) (Bridge.sg_from_source h)

example (N : Nat) (h : 14 ≤ N) :
    N^2*(N-10) ≤ 588 * sumThrough onset N + 2*588*N*(N-10) ∧
    588 * sumThrough onset N ≤ N^2*(N-10) + 2*588*N*(N-10) := by
  rw [Nat.pow_two]
  exact corollary4.2.2 onset corollary4.2.1 N h

example : sumThrough onset 14 = 0 ∧ sumThrough onset 15 = 71 ∧
    sumThrough onset 16 = 71 ∧ sumThrough onset 17 = 93 ∧
    sumThrough onset 28 = 93 := by decide
```

第 5 页已明确 `c<2p` 只用于周期可变的分支。第 6 页称形式化覆盖两个定理和推论 4，表述成立。按核对建议，署名审阅版在推论 4 的均值式中写明了 N 趋于无穷。正文使用的有限归约与 Lean 的块归纳是不同的证明路径，核验结论针对它们共同支持的数学命题。
