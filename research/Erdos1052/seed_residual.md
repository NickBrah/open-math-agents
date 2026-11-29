# A lower bound for the part coprime to the seed

Written partial result for Erdős 1052. This argument does not establish finiteness or assert priority. It starts from the unitary divisor product formula of Subbarao and Warren and the seed decomposition used in the Left to Solve project.

Let n be unitary perfect, a=v₂(n)≥1, F=2^a+1, and k the number of distinct prime divisors of F. Write n=2^a C M, where C consists of all the **full** odd prime powers of n whose bases divide F. Thus gcd(M,F)=1. The product formula implies F divides the odd part of n, so every prime of F occurs in C.

**Claim.** For even a one has M > 2^(a−k). For arbitrary a one has M > 2^(a−2k). Exponents in these inequalities are integers, including when negative. In particular, for each fixed ε>0, only finitely many unitary perfect n can satisfy M ≤ 2^((1−ε)a).

**Proof.** For each odd prime power Q exactly dividing n, put h(Q)=v₂(Q+1). Taking valuations in F times the product of all (Q+1) = 2n gives sum h(Q)=a+1. Let H be the contribution from the prime powers in C.

If p divides F then 2^a=−1 modulo p. No such p is 7 modulo 8: the supplementary law of quadratic reciprocity gives (2/p)=1 in that class, so the order of 2 divides the odd integer (p−1)/2, whereas its generated subgroup contains −1 of order two. Hence p is 1, 3 or 5 modulo 8. Every positive power of p is 1, 3 or 5 modulo 8, giving h(p^e)≤2. For even a the order of 2 modulo p has 2-adic valuation v₂(a)+1, because it divides 2a but does not divide a. Then p=1 modulo 4 and h(p^e)=1. This gives H≤2k in general and H=k for even a.

The product of Q+1 over the components of M is a positive multiple of 2^(a+1−H). Dividing this product by M gives the product of 1+1/Q on the same components. It is strictly less than 2: the product over all components of n equals 2 and the omitted binary component contributes 1+2^(−a)>1. Consequently 2^(a+1−H)<2M, as claimed. Keeping M rather than the whole residual matters because M is coprime to F.

For the finiteness consequence, (k+1)!≤F since the distinct seed primes, in increasing order, are at least 2,3,...,k+1. Thus k=o(a) as a tends to infinity (for unbounded k use log((k+1)!)/k→∞, and bounded k is immediate). The inequality for M excludes all sufficiently large a. For bounded a the valuation budget bounds the total number of distinct prime divisors by a+2. Subbarao and Warren's bounded-component finiteness theorem then applies.

**Even-exponent refinement for T=n/(2^a F).** Set s=v₂(a). For each seed component Q take d=(Q+1)/2. The odd parts of Q+1 over *all* odd components multiply to T, by cancellation in the same product formula. The seed labels therefore multiply to a divisor of T. They are distinct, greater than 1 and congruent to 1 modulo 2^s since every seed prime is 1 modulo 2^(s+1). In increasing order d_i≥1+i·2^s (i starts at 1). Hence T≥∏(1+i·2^s), and F^s<T^(s+1): indeed F≤∏Q, Q<2d and (2d)^s≤d^(s+1).

The remaining regime permits a and M to grow together. The lower bounds furnish no upper bound for either one.

References: [Subbarao and Warren (1966)](https://doi.org/10.4153/CMB-1966-018-4), [project statement and notes](https://lefttosolve.com/p/Erdos1052.erdos_1052).
