# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Is the four-dimensional critical uniform reflection channel factorizable?

## Original statement

    Is the channel $\Phi$ defined below factorizable? More precisely, does there exist a von Neumann algebra $\mathcal N$ with a faithful tracial state $\tau$ and a unitary $U\in M_4(\mathbb C)\otimes\mathcal N$ such that for every $X\in M_4(\mathbb C)$,
    $$
    \Phi(X)=(\operatorname{id}\otimes\tau)\bigl(U^*(X\otimes I_{\mathcal N})U\bigr)?
    $$
    The auxiliary algebra may be any von Neumann algebra with such a trace, including an infinite-dimensional one.

## Source or original work

    Uffe Haagerup, Magdalena Musat, and Mary Beth Ruskai. Extreme Points and Factorizability for New Classes of Unital Quantum Channels. Section Four, subsection Six, part Two, especially the closing paragraph on arXiv page thirty-four.

## Definitions and assumptions

    Take $d=4$ and $t=-1/(d-1)=-1/3$. For $k\in\{1,2,3,4\}$ let $A_k\in M_4(\mathbb C)$ act by $t$ on the $k$-th standard coordinate and by reflection about the uniform unit vector on the other three coordinates. Explicitly, for $i,j\in\{1,2,3,4\}$,
    $$
    (A_k)_{ij}=\begin{cases}
    -1/3 & i=j,\\
    0 & i\ne j,\ k\in\{i,j\},\\
    2/3 & i\ne j,\ i\ne k,\ j\ne k.
    \end{cases}
    $$
    The channel and the trace normalization are
    $$
    \Phi(X)=\frac{1}{3+t^2}\sum_{k=1}^4 A_k^* X A_k
           =\frac{9}{28}\sum_{k=1}^4 A_k^* X A_k,\qquad
    \tau(I_{\mathcal N})=1.
    $$
