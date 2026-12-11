# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Additive triple spectrum for unions of affine subspaces

## Original statement

    For each choice of the parameters below, determine exactly which values in the additive triple spectrum $r_n(s,t)$ can be attained by a pair $(A,B)$ for which $B$ is a disjoint union of at most $k$ affine subspaces of $V_n$. The affine subspaces may have different dimensions.

## Source or original work

    Laura Johnson and Ananthakrishnan Ravi, arXiv preprint 2611.37848, version 1, 2026. Section 7.3, final paragraph, Problem 7.6, page 19.

## Definitions and assumptions

    Let $n,s,t,k$ be integers with $n\ge 1$, $1\le s,t\le N$, and $k\ge 1$, where $V_n=\mathbb{F}_3^n$ and $N=3^n$. For $A,B\subseteq V_n$ with $|A|=s$ and $|B|=t$, put
    $$
    r(A,B,B)=\bigl|\{(a,b,b')\in A\times B\times B : a+b=b'\}\bigr|.
    $$
    The triples are ordered. The sets $A$ and $B$ may intersect. The set $r_n(s,t)$ consists of all such counts before imposing the restriction on $B$. An affine subspace is a translate $x+H$ of a linear subspace $H\le V_n$, including singletons when $\dim H=0$.
