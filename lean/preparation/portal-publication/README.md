# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Gaunt’s derivative bound for the weighted modified Bessel function of the second kind

## Original statement

    Gaunt asks whether, with the shift specified above, the following strict inequality holds for every $x>0$
    
    $$
    \frac{d}{dx}\left[x^{-\nu}K_{\nu+n-\alpha_{\nu,n}}(x)\right]>-x^{-\nu}K_{\nu+n}(x).
    $$
    
    The question includes the endpoint $\nu=1-n+\sqrt{2(1-n)}$, where the order on the left is zero and the derivative is taken in its displayed form.

## Source or original work

    Robert E. Gaunt, Inequalities for some integrals involving modified Bessel functions, Proceedings of the American Mathematical Society 147 (2019), 2937–2951. Section Two, manuscript page Seven, Remark Two dot Five, the strict inequality in Equation Two dot Eighteen. The parameter range is given in Conjecture Two dot Four on the same page, and the integral representation is given in Appendix B on manuscript page Fifteen.

## Definitions and assumptions

    Let $n,\nu\in\mathbb R$ satisfy
    
    $$
    n<1 \quad\text{and}\quad \nu\ge 1-n+\sqrt{2(1-n)}
    $$
    
    Define the shift by
    
    $$
    \alpha_{\nu,n}=\nu+n-\sqrt{(\nu+n)^2-2\nu-1}.
    $$
    
    Here $K_r$ is the modified Bessel function of the second kind, given on positive arguments by
    
    $$
    K_r(x)=\int_0^\infty \exp\!\bigl(-x\cosh t\bigr)\cosh(rt)\,dt,\qquad r\in\mathbb R,\ x>0.
    $$

## Source attribution

Authors: Robert E. Gaunt

Location: Section Two, manuscript page Seven, Remark Two dot Five, the strict inequality in Equation Two dot Eighteen.

Robert E. Gaunt posed the derivative question. The Trureturing team established the derivative formula and the strict sign of its difference from the stated bound within the proof of Gaunt’s tail conjecture.

Previous manuscript commit: `13ab71e135889e27511765c0948b3cd8dad9a896`

## 中文题面

冈特问，在上述移量下，对每个 $x>0$ 是否都有严格不等式

$$
\frac{d}{dx}\left[x^{-\nu}K_{\nu+n-\alpha_{\nu,n}}(x)\right]>-x^{-\nu}K_{\nu+n}(x).
$$

题目包含端点 $\nu=1-n+\sqrt{2(1-n)}$。此时左侧的贝塞尔函数阶数为零，按上式直接取导数。
