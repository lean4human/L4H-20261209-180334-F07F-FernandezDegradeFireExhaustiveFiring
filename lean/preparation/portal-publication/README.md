# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Fernandez’s question on exhaustive firing in a strongly coupled three-cell degrade-and-fire chain

## Original statement

    Let $0<\eta<1$ and $\tfrac12<\epsilon<1-\eta$. Consider the unidirectional chain of three cells with state in $[0,1]^3$ and coupling matrix
    $$W=\begin{pmatrix}1-\epsilon&0&\epsilon\\\epsilon&1-\epsilon&0\\0&\epsilon&1-\epsilon\end{pmatrix}.$$
    Start from a state $s_0$ with $(Ws_0)_j>\eta$ for every cell $j$. For each $k\ge0$, let $s_k$ be the state at the start of the next waiting interval. After elapsed time $t$, the degrading state has coordinates $\bigl(c_t(s_k)\bigr)_j=\max\{(s_k)_j-t,0\}$. The wait $\tau_k>0$ ends at the first time when a repressor reaches the threshold $\eta$. At that time only one cell, with label $\ell_k$, has repressor level at or below $\eta$. The state $s_{k+1}$ is $c_{\tau_k}(s_k)$ with coordinate $\ell_k$ reset to $1$. Require the three state coordinates to be pairwise distinct throughout each closed degradation interval and immediately after every reset.
    
    Suppose the trajectory is periodic, so that $s_{k+p}=s_k$ for every $k\ge0$ for some positive integer $p$. Must every such trajectory have exhaustive firing for every admissible pair $(\eta,\epsilon)$? That is, must each triple $(\ell_k,\ell_{k+1},\ell_{k+2})$ be a permutation of $(1,2,3)$?

## Source or original work

    Bastien Fernandez, arXiv:1809.03228v1, §5, p. 11, with the three-cell model and the right panel of Figure 1 in §4.1.

## Definitions and assumptions

    The threshold satisfies $0<\eta<1$ and the right-hand graph of Figure 1 uses $\tfrac12<\epsilon<1-\eta$. All initial repressors are strictly above threshold. Coordinates are pairwise distinct and each firing is unique.
