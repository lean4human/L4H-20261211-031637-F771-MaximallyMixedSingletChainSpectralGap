# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Spectral gap of the maximally mixed singlet-chain ground state

## Original statement

    For every spin $s\in\{1,\tfrac32,2,\tfrac52,\ldots\}$, let $d=2s+1$ and let $\bar H$ be the Gelfand–Naimark–Segal (GNS) Hamiltonian of the maximally mixed ground state $\bar\omega$ of the singlet chain on $\mathbb Z$, with the state and dynamics specified below. Does its spectral gap equal $1-2/d$ for every such spin?
    
    The gap means $\inf\bigl(\sigma(\bar H)\cap(0,\infty)\bigr)$, with the infimum of the empty set taken to be $+\infty$. Proposition 4.10 supplies the lower bound $1-2/d$. The task is to establish or refute the matching upper bound for this state.

## Source or original work

    Robert Ferydouni and Bruno Nachtergaele, On the Spectrum of Some Temperley–Lieb Spin Chains, arXiv:2609.38074v1, September 29, 2026. Section 4.3 defines the state in Definition 4.8 and Proposition 4.9. The paragraph immediately before Proposition 4.10 identifies the missing upper bound.

## Definitions and assumptions

    The on-site Hilbert space is $V_s\cong\mathbb C^d$. In the standard spin basis $\{|\alpha\rangle:\alpha=-s,-s+1,\ldots,s\}$, set
    $$
    |\psi\rangle=\sum_{\alpha=-s}^s(-1)^{s-\alpha}|\alpha,-\alpha\rangle,\qquad
    P^{(0)}=\frac{1}{d}|\psi\rangle\langle\psi|.
    $$
    On an interval of length $L$, let $H_L=\sum_{x=1}^{L-1}P^{(0)}_{x,x+1}$ be the open-chain Hamiltonian, with the sum empty for $L=1$. Let $P_L$ be the orthogonal projection onto $\ker H_L$ and $D_L=\operatorname{Tr}P_L$. The quasi-local algebra $\mathcal A$ is the norm closure of the union of the local matrix algebras, with inclusions given by tensoring with identities. For every nonempty interval $\Lambda\subset\mathbb Z$ of length $L$, the restriction of $\bar\omega$ to its local matrix algebra is
    $$
    \bar\omega(A)=\frac{\operatorname{Tr}(P_L A)}{D_L},
    $$
    under the order-preserving identification with the chain of length $L$. These compatible restrictions determine the unique state $\bar\omega$. Take the infinite-volume dynamics $\tau_t$ of the nearest-neighbor interaction $P^{(0)}_{x,x+1}$. In the GNS representation $(\mathcal H_{\bar\omega},\bar\pi,\bar\Omega)$, $\bar H$ is the positive self-adjoint generator with $\bar H\bar\Omega=0$ and $e^{it\bar H}\bar\pi(A)e^{-it\bar H}=\bar\pi(\tau_t(A))$.
    
    The Lean target uses the following equivalent upper-bound criterion. For each $\varepsilon>0$ there must be an interval of length $m\ge 1$ and a complex matrix observable $A$ on it. Add one site at each end and write $\widetilde A=I_d\otimes A\otimes I_d$, $B=H_{m+2}\widetilde A$ and $P=P_{m+2}$. With the normalized energy moments
    $$
    E_1=\frac{\operatorname{Re}\operatorname{Tr}(P\widetilde A^\ast B)}{D_{m+2}},
    \qquad
    E_2=\frac{\operatorname{Re}\operatorname{Tr}(P B^\ast B)}{D_{m+2}},
    $$
    the criterion is $E_1>0$ and $E_2<(1-2/d+\varepsilon)E_1$.
