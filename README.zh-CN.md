![AdS₄/CFT₃ in Lean](docs/cover.png)

[English](README.md)　·　[AdS/CFT 总览](https://github.com/g3173028019-beep/AdS-CFT-Lean/blob/main/README.zh-CN.md)　·　[定理导读](docs/Reading-guide.md)　·　[共用数学模块](https://github.com/g3173028019-beep/AdS-CFT-Lean/blob/main/docs/Shared.md)　·　[AdS₅/CFT₄ ↗](https://github.com/g3173028019-beep/AdS5-CFT4-Lean/blob/main/README.zh-CN.md)

这个项目用 Lean 4 研究 AdS₄/CFT₃ 对应中的具体数学问题，覆盖 ABJM、大秩极限、有限秩算符、热响应、引力扰动、纠缠和 Mellin 振幅。项目使用了 AI 辅助推导与编程。**完整的非微扰 AdS/CFT 对偶仍是开放问题。**

共收录 12,893 个 Lean 源码模块、1,020,942 行源码。[项目入口](AdS4CFT3.lean)沿用原有模块选择，入口以外的研究源码也收录在内。本轮做了定点复核，没有全量重编。

## 从一个物理问题开始

在相同温度、不同电荷密度下比较两个态，固定非零动量，电流吸收谱会相交几次？

在这里定义的响应问题中，谱差的两个矩消失，高频尾为正，由此可以推出至少有两次不同的正频交叉。可以先读[一般数学判据](AdS4CFT3/HydroElectricRNTwoMomentCrossing.lean)，再查看[物理量如何满足这些条件](AdS4CFT3/HydroElectricRNSecondSignedMoment.lean)。

使用项目锁定的 Lean 4.37.1 和 Mathlib，在仓库根目录运行

```sh
lake exe cache get
lake build +AdS4CFT3.HydroElectricRNSecondSignedMoment
lake env lean Checks/Response.lean
```

最后一条命令输出定理类型和它依赖的公理。

## 其他阅读入口

- [ABJM 配对解的存在性](AdS4CFT3/TwistedABJMActualSplitAllRankBetheExistence.lean)与[选定解族的能量极限](AdS4CFT3/TwistedABJMActualSplitPhysicalFullEnergyLimit.lean)。完整带符号指标还要处理不同真空之间的相消。
- [有限秩真空形变](AdS4CFT3/D4MixedEveryVacuumCone.lean)与[保护算符内积的零空间](AdS4CFT3/M2ActualLocalizedTraceDiagonalRadical.lean)。
- [Einstein–标量扰动](AdS4CFT3/ThermalHairSchwarzBFThresholdStability.lean)，保留原有视界、边界与频率条件。
- [量子极值面的径向响应](AdS4CFT3/DiskQESCovariantRadialJacobiFeedbackClassical.lean)，其中量子态的 Hessian 作为输入。
- [Mellin 谱的径向递推](AdS4CFT3/MellinOddKKThirdRadialActualFormula.lean)，区分主算符和后裔贡献。

定理的使用范围以 Lean 声明中的假设为准。[第三方来源与许可](docs/ATTRIBUTION.md)单独列出。
