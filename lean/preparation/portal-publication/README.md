# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Does nonrepresentability of a graphical symplectic matroid force rigidly linked cycles after forest contraction?

## Original statement

    Let \(K\) be any field of characteristic \(2\) with at least eight elements, and let \(G=(V,E)\) be any finite multigraph, allowing loops and parallel edges. Write \(\mathcal S(G)\) for Chow’s graphical symplectic matroid. If \(\mathcal S(G)\) is not representable over \(K\), must there exist a forest edge set \(P\subseteq E\) such that \(G/P\) contains a rigidly linked pair of cycles?
    
    For vertex-disjoint cycles \(C_1,C_2\) in a multigraph, let \(\mathcal Q(C_1,C_2)\) be the family of all cycles \(Q\) meeting each of \(C_1,C_2\) in an edge. The pair is rigidly linked if each cycle has length two or three, \(\mathcal Q(C_1,C_2)\ne\varnothing\), and the core \(\bigcap_{Q\in\mathcal Q(C_1,C_2)}V(Q)\) is contained in \(V(C_1)\) or in \(V(C_2)\). An empty core satisfies the containment condition.

## Source or original work

    Sayantan Ganguly, Representability of Graphical Symplectic Matroids, arXiv:2611.01241v2, 2026. Section Nine, Question Nine Point One, second sentence, printed page thirty-nine.

## Definitions and assumptions

    A cycle is a nonempty connected edge set with degree two at every incident vertex. A loop contributes twice to degree and is a cycle of length one. Two parallel edges between distinct vertices form a cycle of length two. A forest edge set contains no cycle and may be empty. The graph \(G/P\) collapses every component of the spanning subgraph \((V,P)\) to a vertex, removes the edges of \(P\), and retains each other edge as a distinct edge with its induced endpoints. The resulting graph may have loops and parallel edges. The field \(K\) may be finite or infinite.
    
    An admissible selection uses at most one of \(e,e^*\) for each edge \(e\). It is independent in \(\mathcal S(G)\) if every component of the spanning subgraph formed by the selected edges is a tree or has exactly one cycle with an odd number of starred edges on that cycle. Isolated vertices count as trees. If \(r\) is the maximum size of such an independent selection, a representation over \(K\) is a full-row-rank matrix \(H=[X\mid Z]\) with \(r\) rows and columns paired by edge, satisfying \(XZ^{\mathsf T}=ZX^{\mathsf T}\). Its nonzero admissible minors of order \(r\) are exactly those indexed by the independent selections of size \(r\).
