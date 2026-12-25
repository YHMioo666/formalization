# Ultimate-L · Lean 4 局部证明审计

研究对象为 Alejandro Poveda 的 [The failure of the Ultimate-L conjecture](https://arxiv.org/abs/2612.36019)（[论文 PDF](https://arxiv.org/pdf/2612.36019)）。本仓库只收录独立撰写的证明代码和说明。

**范围：局部形式化。** 26 条 Lean 定理覆盖若干抽象步骤和一个有限反例。尚未在 ZFC 形式系统中导出定理 2.1、Tower Sealing 或 Ultimate-L 猜想的否定。不能用本项目声称原论文已被完整验证或推翻。

对应的 18 页底稿 SHA-256 为 `42dacbf17622dc1b260a5cd3e6af206e2e755e557a4305ab187e4f1d285fbc04`。这是所读附件的指纹，arXiv 重新排版的文件可能有不同字节。

## 复现

安装 [Lean 4 / elan](https://lean-lang.org/install/) 和 Python 3.10+。只导入 Lean 的 Init，无需 Mathlib。首次运行时，克隆仓库并进入根目录。

```sh
git clone https://github.com/YHMioo666/ultimate-l-formalization.git
cd ultimate-l-formalization
python check.py
```

也可直接运行 `lean -DwarningAsError=true Audit.lean`。版本固定为 Lean 4.19.0。脚本检查版本、编译退出码及每条定理的 `#print axioms`，仅允许 Lean 标准的 propext、Classical.choice 和 Quot.sound。脚本还能检查本文件采用的声明格式及常见占位符。数学证明由 Lean 检查，脚本只用于复现和审计。若未使用 elan，可把环境变量 LEAN 指向同版本的可执行文件。

## 代码与论文的对应

| 论文位置 | [Audit.lean](Audit.lean) 中的入口 | 被检查的命题 | 仍需在集合论模型中建立 |
|---|---|---|---|
| 定义 2.4，引理 2.7 | Frame.trans、union_lower_bound，Skolem.collect、union_closed | 末端扩张传递性、有向并冻结旧迹、有限多个参数可落在同一条件中、并对有限元运算封闭 | 模型的大小限制、所需 Skolem 化及并的可容许性 |
| 引理 2.12 | Skolem.covering | 对每个项取大集，再交汇得到覆盖给定对象的末端扩张 | 超紧测度提供细性、完全性、集中与旧参数可定义性 |
| 断言 2.17.2 | Coding.seed_surjective、label_surjective | 种子能读出下标或两两互斥标签均可命中时，构造满射 | 真实塔的种子、平稳分割、命中稠密性与内部可定义性 |
| 断言 2.17.3，第 13 页 | Frame.recover、Skolem.recover_from_closure | 从泛型并恢复滤子的修补式 | 具体投影、模型内可得的逆坍缩限制及可容许的 Hull |
| 同上 | Example.counterexample、Frame.countable_obstruction | 有限结构中的反例，及不可数编码对可数条件的条件性障碍 | 在实际平稳塔中构造同迹族与分离编码 |
| §2.1，引理 3.3 | Transfer.lift_failure、no_new_branch、preserve_pairs | 见证反射、良基关系排除无限下降、两步强迫下树对见证复用的逻辑 | 正确秩初段、强迫语义、旧树的秩在外模型中仍良基及 uB 刻画 |
| 推论 3.8 的矛盾 | Transfer.incompatible | 若所有内部实数集都是 uB，同时有内部非 uB 选择集，则矛盾 | 两个前提各自的深层集合论推导 |

## 重点审计：只知道低秩迹够不够？

写 $S=\bigcup H$。在代码中，`F.mem p x` 表示 $x\in p$，`F.low p x` 表示 $x$ 落入条件 $p$ 冻结的秩层。$q\le p$ 意味着包含 $p$ 并保持此层不变。第 13 页展示的恢复式只检测 $p$ 和 $S$ 在该层的迹相同。

**有限独立性例子。** 取两个条件，每个都含同一个低位元素，各有一个不同的高位元素。两条件互不相容。令 $H$ 只含第一个条件。第二个条件的低位迹仍与 $S$ 相同，却不在 $H$ 内。Lean 同时验证了这个例子满足 FilterData 和 Hulls，修补后的公式对它成立。这个例子只检验抽象条件的逻辑力度，不能代替原文中的无限模型。

**修补公式。** 在下列明确假设下，Lean 导出了

$$
p\in H\iff p\subseteq S\ \land\ p\cap V_{\rho_p}=S\cap V_{\rho_p}.
$$

1. 滤子有向、向弱条件封闭，并遇到每个决定“加强 $p$ 或与 $p$ 不相容”的集合。Frame.decide_dense 证明这些集合确实稠密。
2. 若两个条件都包含于 $S$，能在 $S$ 内取包含两者的条件。这里事先没有假定它是共同末端扩张。Skolem.recover_from_closure 从有限元运算封闭和最小包的可容许性推出这一条。
3. 在这样的包里，用两个低秩迹相等的条件分别证明末端扩张，从而排除不相容分支。向弱条件封闭给出 $p\in H$。

**如何接回原文。** Frame.countable_obstruction 的输入包括一个同迹族、不能单射进自然数的指标类型、一个可数条件及其低位的互异编码。若每个共同加强必须含有对应编码，迹相等就不能单独刻画成员关系。该定理证明从这些假设到否定式的推导，不假装已从超紧性产生这些输入。

## 后续验证顺序

- [x] 把修补公式拆成序、闭包和稠密集三个可独立检查的部分。
- [ ] 在同一集合论基础中编码秩、满足关系、初等子模型与强迫名称，实例化 Frame，验证支集大小和 Skolem 项的集合性。
- [ ] 验证第 6 页捕获论证中的大小界和末端截断，落实投影、局部泛型与因子映射的满射性。
- [ ] 证明能在局部扩张中恢复逆坍缩映射的限制。区分集合像与逐点像。
- [ ] 独立核对 2.17.4 中坍缩前后的秩参数、名称秩及反例向上传递所需的正确性。
- [ ] 处理第 3 节的两个包含方向、Steel 推论的适用范围及 Woodin 关于封闭与选择的结果，最后再组合主定理。

审计原文时宜按上述顺序逐项消除假设。把目标作为新公理加入环境无法完成这些任务。
