# Where the binary valuation can come from in Erdős 1052

Written partial result, 29 November 2026. The previous [seed residual bound](seed_residual.md) uses the full prime powers of the odd part outside the seed. Here the exponents can be discarded, and the relative size of the remaining prime bases matters.

Let n be a unitary perfect number with a=v₂(n)≥1, F=2ᵃ+1 and k=ω(F). Call an odd prime divisor of n exterior if it does not divide F. Let R be the product of the distinct exterior primes. All logarithms below are to base 2.

**Result.** Fix a real B>1. If every exterior prime is at most aᴮ along a sequence of such numbers with a→∞, then

    liminf log(n)/a ≥ 2 + B/(B−1).

For example, a quadratic bound on every exterior prime forces a limiting lower bound of 4. Without that hypothesis there is a concentration result: along any sequence with log(n)/a→3 and a→∞, the product of the exterior primes p>aᴮ that occur in n to exponent exactly one has logarithm (1+o(1))a, for every fixed B>1. Both assertions are conditional on the stated sequence; no unbounded sequence is known.

### Finite inequality

Choose integers 1≤J≤L. Select any set S of exterior primes with p+1≤2ᴸ, and write R_S for their product. Put b=1 for even a and b=2 otherwise. Then

    2^[L(a+1)] · R_S^J ≤ 2^[L(bk+E)] · ((a+2)R)^L,
    E = 2^J · L(L+1)/2.

Indeed, the unitary divisor product gives Σ v₂(pᵉ+1)=a+1 over all full odd prime powers pᵉ of n. The seed primes contribute at most bk, by the order argument in the preceding note. For any other p, the contribution is at most h=v₂(p+1): for e odd, (pᵉ+1)/(p+1) is odd, and for e even, pᵉ+1 is 2 modulo 4.

Write p+1=2ʰu with u odd. Among selected p with u<2ᴶ, at most 2ᴶ values of p are possible at each h, because (h,u) determines p. Their combined h is at most E. For the remaining selected p,

    h = log(p+1)−log u ≤ log(p+1)−J ≤ (1−J/L)log(p+1).

Every exterior prime outside S contributes at most log(p+1). Summing gives
a+1 ≤ bk+E+Σ_ext log(p+1)−(J/L)Σ_S log p. In this bound adding back the nonnegative discounted contributions of the exceptional selected primes only enlarges the right side. If there are m exterior primes in increasing order, the ith is at least i. Thus ∏(1+1/p) ≤ ∏(1+1/i)=m+1≤a+2 (every component consumes at least one binary factor). Exponentiation gives the displayed inequality.

### Passage to the limit

Take S to consist of all exterior p≤aᴮ, set L=⌈log(aᴮ+1)⌉, and for sufficiently large a set J=⌊log a−4 log(log a)⌋. Then E=O_B(a/(log a)²), J/L→1/B, and k=o(a) because (k+1)!≤F. Consequently

    log R ≥ a + (J/L) log R_S − o(a).

If all exterior p≤aᴮ then R_S=R. Rearranging yields liminf log(R)/a ≥ B/(B−1). Since F divides the odd part of n and gcd(F,R)=1, n≥2ᵃFR. This proves the first assertion.

For the concentration assertion, let M be the product of the full exterior components. Since n≥2ᵃFM, the hypothesis log(n)/a→3 implies log M ≤ a+o(a). The finite bound yields log R ≥ a−o(a). It follows that log R_S=o(a) and log(M/R)=o(a). Each exterior prime of exponent at least two divides M/R, so their distinct product has logarithm o(a). Removing both these primes and S from R leaves logarithm a+o(a), as required.

A missing ingredient for the full problem is an independent restriction that rules out the permitted simultaneous growth of a, exterior prime sizes and n. These inequalities alone do not do that. The argument is written mathematics and has not been checked in Lean.
