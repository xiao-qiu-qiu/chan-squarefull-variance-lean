# 平方满数的短区间方差

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![Dependencies](https://img.shields.io/badge/Dependencies-Mathlib-informational.svg)](lean/dependencies.json)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen.svg)](lean/Audit.log)
[![License](https://img.shields.io/badge/License-Apache--2.0-lightgrey.svg)](LICENSE)

[English](README.md) · [英文论文](paper/chan_variance.pdf) · [中文论文](paper/chan_variance_zh.pdf) · [复验指南](verify/AGENT_VERIFY_GUIDE.md) · [总仓库](https://github.com/xiao-qiu-qiu/lean4-open-problems/blob/main/README_zh.md)

本仓无条件证明了 **T. H. Chan 第一篇论文的猜想 1**。结论覆盖猜想中的整个实数窗长区间。Lean 声明直接写出平方满数的计数定义、实变量积分和黎曼 ζ 函数。[定理源码](lean/src/ChanSolution.lean) · [原文第 2 页](https://arxiv.org/pdf/2205.12108v2#page=2)

## 主定理

记 $Q(y)$ 为不超过 $y$ 的平方满正整数个数。若每个整除 $n$ 的素数 $p$ 都满足 $p^2\mid n$，则 $n$ 为平方满数，其中包括 $1$。令

$$
K=\frac{\zeta(3/2)}{\zeta(3)},\qquad
V=\frac{4\zeta(4/3)}{3\zeta(2)}
\int_0^\infty\left(\frac{\sin(\pi u)}{\pi u}\right)^2 u^{1/3}\,du .
$$

对每个固定的 $\varepsilon>0$，当 $X\to\infty$ 时，对所有满足 $X^\varepsilon\le H\le X^{1/4-\varepsilon}$ 的实数 $H$ 一致地有

$$
\frac1X\int_X^{2X}\left(Q(x+2\sqrt{x}H+H^2)-Q(x)-KH\right)^2\,dx
\sim V H^{2/3}.
$$

在 `Chan.solution` 中，$X$ 的门槛只依赖于 $\varepsilon$ 和相对误差容许值。中心项只扣除 $KH$。主常数 $V$ 的正性与两个被积函数的可积性均有独立证明。[定理源码](lean/src/ChanSolution.lean) · [可积性](lean/src/ChanNative.lean)

Chan 第二篇论文的定理 2 无条件证明至 $H\le X^{189/1046-2\varepsilon}$，定理 3 在黎曼猜想或 Lindelöf 假设下证明了全区间结论。[Chan II](https://arxiv.org/pdf/2311.13463v1#page=2)

## 证明路线

取 $t=\sqrt{x}$ 后，原题的曲线窗口化为固定平移 $H$。每个平方满数唯一写成 $n=a^2b^3$，其中 $b$ 平方自由。计数误差因此化为周期函数 $\lfloor v\rfloor-v$ 的增量和。

- 对小底数，在均方意义下截断 Fourier 级数，用最大公因数约束和既约分数的间距控制异频项。对角项结合平方自由数的密度和 Parseval 恒等式，给出常数 $V$。[傅里叶分析](lean/src/ChanFourier.lean) · [频率间距](lean/src/ChanSpacing.lean) · [对角项](lean/src/ChanDiagonal.lean)
- 对大底数，先在各个二倍区间扣除连续密度。在对数轴上重排四重积分，得到两个比值计数的内积。再用 Cauchy–Schwarz 不等式，将问题归结为周期协方差和整数子区间上的极大值估计。[分块估计](lean/src/ChanBlock.lean) · [比值估计](lean/src/ChanRatio.lean) · [极大值估计](lean/src/ChanMaximal.lean)
- 在整个参数范围内汇总误差，再把加权积分换回 $x$。[参数选择](lean/src/ChanParameters.lean) · [渐近式](lean/src/ChanConjecture.lean) · [变量代换](lean/src/ChanNative.lean)

## 离线内核复验

安装官方 Lean 4.36.0 和 Python 3.10 或以上版本。下载对应 Release 的跨平台内核包，校验压缩包摘要。解压后在根目录运行下列命令。

```sh
python -I -B verify/replay.py --bin /path/to/lean-4.36.0/bin
```

**[ChanVariance-4.36.0-kernel.zip](https://github.com/xiao-qiu-qiu/chan-squarefull-variance-lean/releases/tag/v1.0.0)** · 65.83 MB · Mathlib

- 压缩包 SHA-256 为 `d5f662b266c8357213e909c8b6e3bbec22fd4b13699033f3e0e747dfe0674054`。
- 审计覆盖 43 个本地模块和 4 个原生目标，导出闭包含 44,506 条定理记录。传递公理为 `Classical.choice, Quot.sound, propext`。
- [类型与公理](lean/Audit.log) · [源码构建](lean/README.md) · [解压后回放](lean/extracted-replay.log)

脚本核对摘要、定理和公理清单，在空工作目录中清除 `LEAN_PATH` 后调用 `leanchecker --from-export`。成功时输出 `Lean default kernel accepts the solution` 和 `leanchecker exit 0`。

## 贡献说明

人类负责选题和组织。本仓新增的数学推导、Lean 形式化、论文与复验工具主要由人工智能系统完成。引用的定理、已有构造和外部源码的贡献归各自作者。复验记录来自本项目的本地运行。
