# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Exact bounds for walk survival in balanced regular graphs

## Original statement

    For each positive integer $d$ and each nonnegative integer $t$, let $A_{d,t}$ be the set of pairs $(P_t(R),P_t(B))$ as the graph and balanced coloring vary over the class below. Then there is a finite set $S_{d,t}\subseteq\mathbb{Q}^2$ whose real convex hull $K_{d,t}=\operatorname{conv}_{\mathbb{R}}(S_{d,t})$ lies in $[0,1]^2$ and satisfies $A_{d,t}=K_{d,t}\cap\mathbb{Q}^2$. In particular, every rational point of the hull is attained by a graph and coloring in this class. The hull may have dimension less than two.

## Source or original work

    Ron Gray and J. Robert Johnson, Asymmetry of 2-step Transit Probabilities in 2-Coloured Regular Graphs, arXiv:2307.06054v2, Section 6, Question 15, printed page 16.

## Definitions and assumptions

    The graph is finite, nonempty, simple, undirected and $d$-regular. The red and blue classes form a partition of its vertices with $|R|=|B|$. Disjoint unions are allowed. For $C\in\{R,B\}$, the walk starts uniformly in $C$ and at each step chooses uniformly among all $d$ neighbors in the full graph. Write $W_t(C)$ for the number of length-$t$ walks whose starting vertex and all $t$ arrivals lie in $C$. Walks may repeat vertices and edges. Thus $P_t(C)=W_t(C)/(|C|d^t)$. For $t=0$ both coordinates are $1$.
