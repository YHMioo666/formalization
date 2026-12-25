# Formalization · 数学论文证明审计

三个独立的 Lean 4 项目。每个目录包含源码、版本配置、检查脚本及论文对应表。验证范围限于列出的局部命题。

| 项目 | 证明范围 | Lean 定理数 |
| --- | --- | ---: |
| [Ultimate L](ultimate-l/) | 反例传递、编码及其他局部论证 | 26 |
| [分割原理与选择公理](partition-principle/) | 引理 7.1 的类型论版本，从分片表示和商分类推出反向单射 | 4 |
| [abc 猜想](abc/) | §13.2，给定高度估计后验证最优常数的有限搜索 | 6 |

安装 [elan](https://lean-lang.org/install/) 和 Python 3.10+，在仓库根目录分别执行以下命令。

```sh
python ultimate-l/check.py
python partition-principle/check.py
python abc/check.py
```

定理数量反映代码拆分方式，不能换算成论文完成百分比。三个项目均未完成论文主定理的端到端验证。
