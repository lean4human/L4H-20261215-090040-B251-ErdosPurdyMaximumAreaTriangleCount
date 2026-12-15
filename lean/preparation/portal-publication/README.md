# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Erdős–Purdy problem on the number of maximum-area triangles

## Original statement

    Determine the largest possible number of maximum positive-area triangles formed by a planar set of $n$ distinct points. The extremal number is zero for $0 \le n \le 2$, one for $n=3$, and $n$ for $n \ge 4$. In each case, the bound holds for every such point set and is attained by some set.

## Source or original work

    Paul Erdős and George Purdy, Some Extremal Problems in Geometry (1971), Section 4, page 251.

## Definitions and assumptions

    Count unordered three-element subsets with positive area equal to the largest triangle area in that point set. A collinear set has count zero.

## Source attribution

Authors: Paul Erdős, George Purdy

Location: Section 4, second paragraph on page 251, asking for the number of triangles of maximum positive area.

Erdős and Purdy posed the problem and gave weaker bounds. Braß, Rote and Swanepoel proved the sharp linear bound and gave configurations attaining it.

Previous manuscript commit: `04751176bc3270af3a06f64def15cc698d8b3c26`

## 中文题名

埃尔德什–珀迪的最大面积三角形计数问题

## 中文题面

求含 $n$ 个不同点的平面点集里，面积达到最大正面积的三角形数的极值。当 $0 \le n \le 2$ 时极值为零，当 $n=3$ 时为一，当 $n \ge 4$ 时为 $n$。每个上界对所有相应点集成立，且存在点集达到该值。

## 中文假设

按无序三元素子集计数。所计三角形的面积为正，且达到该点集中的最大面积。全共线点集的计数为零。

## 中文来源说明

Paul Erdős、George Purdy，《几何中的若干极值问题》，1971 年，第 4 节第 251 页。

## Mathematical value

The target fixes the count by requiring both the universal upper bound and a configuration that attains it.

## 中文价值说明

目标同时验证统一上界和达到该上界的点集。
