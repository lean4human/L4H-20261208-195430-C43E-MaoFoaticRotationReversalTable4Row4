# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Mao’s Foatic Homomesy conjecture, Table 4 row 4 (rotation–reversal)

## Original statement

    Let $N\ge 1$ and let $\pi$ be any permutation of $\{1,\ldots,N\}$. Write $\operatorname{fix}_i(\pi)=[\pi(i)=i]$, where the bracket takes the integer value 1 when its condition holds and 0 otherwise. Set
    $$
    f(\pi)=\operatorname{fix}_1(\pi)+[\pi(N)=1].
    $$
    For the Foatic rotation–reversal action $\tau=R\circ F^{-1}\circ Q^2\circ F$, prove that
    $$
    \operatorname{fix}_1(\pi)-\operatorname{fix}_N(\pi)=f(\pi)-f(\tau(\pi)).
    $$

## Source or original work

    Peter Mao, Foatic Homomesy, arXiv:2610.40882v1 (2026). §7, Table 4, row 4 and caption, p. 36. Definitions 2.4 and 2.8–2.11, pp. 4–7.

## Definitions and assumptions

    To form the Foata word $F(\pi)$, include the singleton cycles, start each cycle at its largest label and follow the permutation around that cycle, then concatenate the cycles in increasing order of their largest labels. The inverse $F^{-1}$ reads the word as cycles by starting a new cycle at each left-to-right maximum. In a one-line word, $C$ complements values by $i\mapsto N+1-i$ and $R$ reverses positions. The rotation is $Q^2=C\circ R$. Apply $F$ first, then $Q^2$, then $F^{-1}$, and finally $R$.
