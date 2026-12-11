# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Campbell’s conjecture on resource independence of logarithmic negativity entangling capacity for bipartite unitaries

## Original statement

    Let $H_A$ and $H_B$ be nonzero finite-dimensional complex Hilbert spaces, and let $U$ be a unitary on $H_A\otimes H_B$. For each pair of nonzero finite-dimensional local ancillas $H_{A'}$ and $H_{B'}$, let $V=U\otimes I_{A'B'}$, reordered by the canonical permutation of tensor factors to act on $(H_A\otimes H_{A'})\otimes(H_B\otimes H_{B'})$. For a density matrix $\rho$ on this space, set
    $$E_{\mathrm{LN}}(\rho)=\log_2\!\bigl\|\rho^{\Gamma_{BB'}}\bigr\|_1,\qquad \|X\|_1=\operatorname{Tr}\sqrt{X^\dagger X},$$
    where $\Gamma_{BB'}$ is partial transposition on Bob’s entire system $H_B\otimes H_{B'}$.
    
    Let $\mathcal D_{AA'BB'}$ be the set of all density matrices on this space, and let $\mathcal S_{AA':BB'}$ be the convex hull of the product density matrices for the bipartition $AA':BB'$. Define the unassisted and assisted capacities, respectively, by
    $$E_{\mathrm{LN}}(U)=\sup_{H_{A'},H_{B'},\,\sigma\in\mathcal S_{AA':BB'}} E_{\mathrm{LN}}(V\sigma V^\dagger),$$
    $$E_{\mathrm{LN}}^{D}(U)=\sup_{H_{A'},H_{B'},\,\rho\in\mathcal D_{AA'BB'}}\left(E_{\mathrm{LN}}(V\rho V^\dagger)-E_{\mathrm{LN}}(\rho)\right).$$
    Does $E_{\mathrm{LN}}^{D}(U)=E_{\mathrm{LN}}(U)$ hold for every such pair of target spaces and every bipartite unitary $U$ on their tensor product?

## Source or original work

    Earl T. Campbell, Optimal Entangling Capacity of Dynamical Processes, Physical Review A 82, 042314 (2010), DOI 10.1103/PhysRevA.82.042314, arXiv 1007.1445, version two. The opening paragraph of Section Seven on page seven proposes the equality for all unitaries. Section Nine on page eight repeats it as an open conjecture. Section One on page two gives the two capacities in equations one and two and defines logarithmic negativity from equations four and five and the rescaling after equation six.

## Definitions and assumptions

    The two target dimensions are arbitrary positive integers and can differ. Each supremum ranges over every pair of positive finite ancilla dimensions, including dimension one on either side. The operation uses the gate once and acts as the identity on both ancillas. Input and output use the same bipartition. A density matrix is positive semidefinite with trace one.
