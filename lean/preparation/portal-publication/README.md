# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Franklín's conjecture on indecomposable 132- and 4321-avoiders by inversions

## Original statement

    For each $k\in\mathbb{N}_0$, let $I_k(132,4321)$ be the set of direct-sum indecomposable permutations of positive finite length with exactly $k$ inversions that avoid the classical patterns $132$ and $4321$. Let $P_k$ be the set of integer partitions of $k$ in which no part lies strictly between the smallest and largest parts. At $k=0$, include the empty partition. Franklín conjectured that
    
    $$\lvert I_k(132,4321)\rvert=\lvert P_k\rvert$$
    
    for every $k\in\mathbb{N}_0$. Is this equality correct?

## Source or original work

    Atli Fannar Franklín, "Pattern avoiding permutations enumerated by inversions", arXiv:2410.07467v4, Section 1, printed page 2.

## Definitions and assumptions

    A permutation of length $n\ge 1$ is an ordering $\pi_1,\ldots,\pi_n$ of $1,\ldots,n$. It is direct-sum indecomposable if there is no cut $1\le j<n$ whose first $j$ entries are an ordering of $1,\ldots,j$. An inversion is a pair of positions $i<j$ with $\pi_i>\pi_j$. A permutation avoids a classical pattern if no subsequence has the same relative order as that pattern.
    
    An integer partition of $k$ is a weakly decreasing list of positive integers summing to $k$. The restriction on parts amounts to allowing at most two distinct part sizes, with repeated parts allowed. At $k=0$, the permutation $1$ and the empty partition give a count of one on each side.
