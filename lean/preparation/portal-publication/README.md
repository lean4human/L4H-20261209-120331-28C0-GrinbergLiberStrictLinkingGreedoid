# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Are concave phylogenetic maximizers a strict linking greedoid? (Grinberg–Liber, Question 6.1)

## Original statement

    Let $T$ be a finite rooted tree with root $r$, let $X$ be any subset of its leaves, and let $X(e)$ be the leaves in $X$ whose path from $r$ traverses the edge $e$. Let $\Gamma$ be a totally ordered abelian group. For each edge $e$, take a discretely concave function $\phi_e\colon\{0,\ldots,|X(e)|\}\to\Gamma$. For $Y\subseteq X$ set
    $$\Psi_\phi(Y)=\sum_{e\in E(T)}\phi_e(|Y\cap X(e)|).$$
    Let $\mathcal M_\phi$ consist of the subsets $Y\subseteq X$ that maximize $\Psi_\phi$ among all subsets of size $|Y|$. Is $\mathcal M_\phi$ always a linking greedoid in the sense of Korte, Lovász and Schrader? That is, is there a digraph with vertex set exactly $X$ and an ordered list of distinct terminals such that, for every $Y\subseteq X$, membership in $\mathcal M_\phi$ is equivalent to the existence of a linkage from $Y$ onto the first $|Y|$ terminals?

## Source or original work

    Grinberg and Liber, Positive Greedoids from Concave Phylogenetic Functions, arXiv:2612.02365v1, Question 6.1, p. 32.

## Definitions and assumptions

    The order on $\Gamma$ is invariant under translation. Discrete concavity means $\phi_e(j-1)-\phi_e(j)\le\phi_e(j)-\phi_e(j+1)$ for $1\le j<|X(e)|$. A linkage for a $k$-element set requires at least $k$ terminals. Its simple directed paths start at the $k$ distinct elements of the set, end bijectively at the first $k$ terminals, and are pairwise vertex-disjoint. A path of length zero occupies its vertex. The empty set uses the empty linkage.
