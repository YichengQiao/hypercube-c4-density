# 无四圈超立方体研究导读

**作者：yicheng qiao**  
研究预印本《Local restrictions and edge density in square-free hypercubes》，版本 1.0.0，2026 年 12 月 3 日。本文研究从 $n$ 维超立方体中最多能保留多少条边，使任何一个坐标方形都没有被选满。超立方体的每个四圈恰好都是这样的方形。[论文 PDF](paper/paper.pdf) · [论文 Markdown](paper/paper.md) · [English README](README.md)

## 已经证明了什么？

- **高维极限。** 记 $\pi$ 为无四圈子图最大边数占整个超立方体边数的比例在 $n\to\infty$ 时的极限。本文给出 $1/2\le\pi\le 0.590882363799161605$，上端已向上舍入到小数点后十八位。这一改进使用了 Zhou 等人的七维覆盖定理和旗代数不等式。项目独立重建了所用的局部价格，并以有理数核对最终上界。$\pi$ 是否等于 $1/2$ 仍然开放。[精确上界](jsp-000102/phase55/bound/terminal.json) · [独立核算回执](jsp-000102/phase55/bound-audit/receipt.json) · [Zhou 等人的原论文](https://arxiv.org/abs/2611.27284v2)
- **距二的平行方形。** 均匀选一张坐标方形，再均匀翻转其所在平面以外的两个不同坐标，得到一张平行方形。若一列无四圈图的边密度下极限至少为 $0.59088$，则“两张方形都恰有三条边，且缺边方向垂直”的概率下极限至少为 **0.1565877%**。若这一概率趋于零，边密度的上极限至多为 $0.590878315316492165$（向上舍入）。[精确分数与独立计算](jsp-000102/phase55/labels/checked.json)
- **八维仍差一条边。** $Q_8$ 有 256 个顶点、1,024 条边、1,792 张方形。Minamoto 提供的见证保留了 682 条边；Zhou 等人的上界为 683。本文穷尽了围绕 894 张已知图的 166,612,992 个指定局部搜索问题，各自的最大值均为 682。库外图和同时改动更多域外边的图仍可能达到 683。[搜索范围与检查方法](jsp-000102/phase55/build/README.md) · [Minamoto 的构造](https://arxiv.org/abs/2603.29127v5)

## 在本机核验

在仓库根目录运行以下两条命令。只需 Python 3.10 或更高版本及其标准库。

~~~sh
python -B verification/verify.py verification/q8_odd_square_682.json --dimension 8 --edges 682
python -B verification/check_tests.py
~~~

第一条命令逐项检查端点和边，并以两种方法计数四圈。按方形内所选边数从 0 到 4 排列，输出应为 **0、301、0、1491、0**。第二条命令进行小维穷举和反例测试；向原图加入边 $\{0,8\}$ 后应检出五个四圈。

若已安装 Lean 4.19.0，且命令 `lean` 指向该版本，可继续运行：

~~~sh
python -B lean4/replay.py --lean lean
lean -j 1 jsp-000102/phase55/window/Physical96.lean
~~~

第一条命令核验八维几何、682 边见证及“至少 683 边”化为“恰好 683 边”的归约。第二条核验六维分类中的 96 边图，检查全部 240 张方形和十二张五维面的边数。完整高维上界还依赖论文的数学推导、外部覆盖定理和精确枚举。第 55 阶段归档的一次隔离重放共 16 项，记录为 169.19 CPU 秒、216.07 秒墙钟时间；Windows Lean 子进程只计入墙钟时间。[逐项重放回执](evidence/archival-replay.json)

本项目以研究预印本形式公开。引用论文、代码或上游证书时，可查阅仓库中的引用信息和来源说明。[引用信息](CITATION.cff) · [第三方成果及许可](THIRD_PARTY.md)

