# Finite-range diagonals of enumerable equivalence relations

Zirun Nie · Qiuzhen College, Tsinghua University · Version 2.1 · 2026-12-13 · [Version 1, 2026-12-06](https://github.com/GhoulRabbit/finite-range-diagonals/tree/e9456dfb3953ab4a5f3561af7cd56086179e015a)

[Paper page and citation](https://ghoulrabbit.github.io/finite-range-diagonals/) · [Full text (PDF)](paper.pdf) · [TeX source](paper.tex) · [Lean proofs](lean/) · [Verification record](lean/verification.txt)

## Version 2.1

The example after Theorem 1 in version 2.0 reversed the role of the two range bounds. In fact D(4,6) is strictly below D(3,5). The incomparable pair is D(3,6) and D(4,5). The statement and proof of the theorem stand unchanged. [Lean checks](lean/DiagExamples.lean) · [Version 2.0](https://github.com/GhoulRabbit/finite-range-diagonals/tree/6bfd234c6fa62945d931a54f59389f5fca058180)

第 2.0 版定理 1 后的例子互换了两个值域上界。D(4,6) 实际严格低于 D(3,5)。真正不可比的一对是 D(3,6) 与 D(4,5)。定理及证明保持原样，新增 Lean 证明核对这两组例子。

## Class counts and query bounds

Version 2 classifies all comparisons between a lower bound on the class count and a restriction on the output range. Write D(m,r) for a floor m and a cap r, ordered 2, 3, ..., finite, unrestricted. Set c(r) = r for an integer cap and infinity otherwise. Then D(m,r) reduces to D(n,s) exactly if r ≥ s and min(m,c(r)) ≥ min(n,c(s)). At a finite minimum m, the finite powers collapse exactly for a fixed cap at most m. Otherwise every additional instance costs another parallel oracle call. On one fixed universal ceer a k-label diagonal yields a k-valued DNC function in exactly k + 1 rounds in the worst case, even with unbounded finite batch sizes.

[DiagMain.lean](lean/DiagMain.lean) proves the one-call classification for continuous positive families. [DiagPowers.lean](lean/DiagPowers.lean) proves the lower bound for compressing finitely many two-count tests. [DiagPrograms.lean](lean/DiagPrograms.lean) eliminates query trees with enumerable certificates. [DiagSpeculation.lean](lean/DiagSpeculation.lean) proves eventual determination by a single batch. The paper treats the passage to Weihrauch names, the additional avoidance factors, the variable-size batch comparison, and the reverse mathematics. The unrestricted part of Tianyuan Problem 25 remains only partially characterized.

第 2 版研究的是给出等价类数的下界和输出值个数的限制后，两个对角函数问题何时可以互相归约。记 D(m,r) 的类数下界为 m，值域限制从小到大依次为 2、3、…、有限、任意，后两种的 c 值为无穷，其余 c(r)=r。恰在 r≥s 且 min(m,c(r))≥min(n,c(s)) 时，D(m,r) 可归约到 D(n,s)。若只保证至少有 m 个等价类，且 m 有限，固定输出上限不超过 m 时任意有限多个实例可合成一个。其余情形下每多一个并行实例，难度都严格增加。即使每个输入只有 m 或 m+1 个类也有这一障碍。对一条固定的可计算枚举等价关系，最坏情形恰需 k+1 轮查询才能把最多使用 k 个数的对角函数转成 k 值对角非可计算函数。Lean 从空目录重编 31 个模块，核对 163 处声明的公理依赖。


## Weihrauch degrees of diagonal functions with restricted ranges

What is the Weihrauch degree of finding a fixed-point-free diagonal function for a computably enumerable equivalence relation? Does bounding the number of output labels change it?

For Bazhenov’s Tianyuan Problem 25, an unrestricted diagonal is strictly easier than an unspecified finite-range diagonal. Every fixed output bound is harder still, with a strict step for each k. On inputs with at least k classes the k-label degree is discrete closed choice times k-valued DNC; the two-label case on the full domain is discrete closed choice times weak König’s lemma. The first-order part of the unrestricted problem is discrete closed choice. The unrestricted degree is only partially characterized.

[Bazhenov’s Tianyuan Problem 25](https://arxiv.org/pdf/2507.03972#page=8) · [On diagonal functions for equivalence relations](https://doi.org/10.1007/s00153-023-00896-0) · [Jockusch on the bounded DNC hierarchy](https://doi.org/10.1016/S0049-237X(08)70045-4) · [Reverse mathematics for fixed bounds](https://arxiv.org/abs/1401.3823)

## 对角函数的值域限制与 Weihrauch 度

可枚举等价关系的不动点自由对角函数有什么 Weihrauch 度？只允许有限个输出值时，难度怎样变化？

天元研讨会 Bazhenov 第 25 题询问原问题的统一计算强度。任意值域、只要求值域有限、预先限定输出值个数形成严格层次。在至少有 k 个等价类的输入上，k 值问题的度恰为自然数闭选择与 k 值对角非可计算函数的乘积。固定标准有限界的逆向数学强度恰为弱柯尼希引理。文中给出一般问题的严格下界及一阶部分，它的确切 Weihrauch 度仍待确定。

**Subject areas** · Computability theory · Weihrauch degrees · Tianyuan Problem 25 · Computably enumerable equivalence relations · Diagonal functions · Reverse mathematics

**Citation** · Zirun Nie, *Finite-range diagonals of enumerable equivalence relations*, preprint, version 2.1, 2026. [Paper page](https://ghoulrabbit.github.io/finite-range-diagonals/) · [Citation file](CITATION.cff).

## Acknowledgment

I thank Astra, an AI assistant from OpenAI, for the constructions, range and class-count arguments, adaptive-round bounds, Lean proofs and manuscript revisions. Astra corrected an example and formalized both comparisons in version 2.1.
