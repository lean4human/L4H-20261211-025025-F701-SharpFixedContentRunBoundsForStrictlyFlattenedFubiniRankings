# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Sharp run bounds for strictly flattened Fubini rankings of fixed content

## Original statement

    A Fubini ranking records competition ranks with ties. Each competitor's rank is one plus the number of competitors with strictly smaller numerical ranks. A run is a maximal contiguous strictly increasing block. An adjacent tie starts a new run. A ranking is strictly flattened if the first entries of its runs increase strictly from left to right.
    
    Fix a nonempty reduced content $a=(a_1,\ldots,a_m)$, where $a_i$ is the multiplicity of the $i$th occupied rank in increasing order. Suppose $1\le a_i\le i$ for every $1\le i\le m$. Determine the sharp lower and upper bounds for the number of runs. Specifically, prove that the minimum and maximum, respectively, are
    $$
    M=\max_{1\le i\le m}a_i,\qquad
    R=\min\left(\{m\}\cup
    \left\{t-1+\left\lfloor\frac{\sum_{i=t}^{m}a_i}{2}\right\rfloor
    \ \middle|\ 2\le t\le m\right\}\right).
    $$
    
    Every strictly flattened Fubini ranking of reduced content $a$ must have between $M$ and $R$ runs, and each endpoint must be attained by a ranking of that content. In particular, the closest strict integer bounds are $M-1$ and $R+1$.

## Source or original work

    Kenny Barrese, Jennifer Elder, Pamela E. Harris, and Anthony Simpson. Enumerating flat Fubini rankings. The Art of Discrete and Applied Mathematics, accepted manuscript, 2026. DOI 10.26493/2590-9770.1883.9e1. Section 6, item (6), p. 23.

## Definitions and assumptions

    There are $m\ge1$ occupied ranks. By Theorem 4.2, the class of strictly flattened rankings with reduced content $a$ is nonempty precisely when the positive multiplicities satisfy $a_i\le i$ for all $i$.
    
    The $i$th occupied rank is $q_i=1+\sum_{j<i}a_j$. Relabeling each $q_i$ by $i$ gives the words on $\{1,\ldots,m\}$ with the prescribed multiplicities. Its inverse restores the competition ranks. The relabeling preserves strict comparisons and ties, so it preserves both the run starts and the strict order condition on the run leaders. When $m=1$, the minimum defining $R$ uses only $\{m\}$.
