# A matching-moment certificate for the honeycomb monomer-dimer entropy

At unit activity, with natural logarithms per honeycomb vertex, the program obtains

$$
0.58170036637890936 \le h_{\rm hc} \le 0.58170036638030386 .
$$

The interval has width `0.00000000000139450`. Run `python3 -I run.py` in this directory. The calculation uses Python integers and fractions throughout. A separate cylinder-transfer calculation reported a narrower interval in [upstream pull request 217540](https://github.com/lefttosolve2/open-math-agents/pull/217540). The calculation here gives an independent check using moments.

## Matching measure and normalisation

Let $X$ have the matching measure of the infinite honeycomb lattice. This is the spectral measure at the root of its tree of finite self-avoiding walks. The vertices of this tree are walks, and each edge appends or removes one lattice step. The Heilmann–Lieb bound for degree three gives $|X|\le 2\sqrt 2$. Write $S=X^2$, so $0\le S\le 8$.

For a finite graph $G$, pairing the roots of its matching polynomial gives $\log M(G)/|V(G)|=\tfrac12\int\log(1+x^2)\,d\rho_G(x)$, where $M(G)$ counts all matchings including the empty matching. In the growing brick-wall rectangles in the problem, the proportion of vertices within any fixed distance of the boundary tends to zero. Their matching measures therefore converge weakly to the infinite-lattice measure. The integrand is continuous on the common bounded support, giving $h_{\rm hc}=\tfrac12\mathbb E[\log(1+S)]$. Abért, Csikvári and Hubai give the matching-measure results and the published even moments through order 48. [Sections 2 and 3 of their paper](https://arxiv.org/pdf/1405.6740)

## Computing the moments

The moment $m_j=\mathbb E[S^j]$ counts closed walks of length $2j$ at the path-tree root. The program computes all $m_j$ for $0\le j\le 34$. In a descendant subtree let $F(t)$ count returns to its root by half-length. A walk is a sequence of excursions, each consisting of a step to a child, a return walk in that child's subtree, and a step back. Thus

$$
F(t)=1+t\Big(\sum_{c}F_c(t)\Big)F(t).
$$

Coefficient comparison gives `return_series`. A walk of remaining half-length $r$ descends at most $r$ steps. Visited sites outside the ball of lattice radius $r$ about the current endpoint can therefore be discarded. After one step the child's radius-$(r-1)$ ball lies in the parent ball. An integer bit mask records the remaining visited sites relative to the current endpoint. The row stride exceeds the horizontal diameter, so different sites in a ball have different indices. Horizontal neighbours are one position apart. The vertical neighbour alternates by parity, as in the specified brick wall. Rotation makes the three first steps equivalent, and reflection in the chosen first edge exchanges the two second steps. Cache eviction changes only running time.

## Bounding the integral on both sides

Set $D=2^{21}$, $v=DS$, and $f(v)=\log(1+v/D)$. For $e=0$ and $e=8D$, form the degree-at-most-34 Hermite interpolant $P_e$ taking the value of $f$ at $e$ and the value and derivative of $f$ at each of 17 distinct interior integer nodes $a_i$. The program checks their distinctness and range. They approximate the interior Gauss–Radau nodes for the corresponding endpoint. The error argument works for any such choice of integers.

Away from the nodes the interpolation remainder has the sign of

$$
f^{(35)}(\xi)(v-e)\prod_i(v-a_i)^2 .
$$

Here $f^{(35)}(\xi)=34!/(D+\xi)^{35}>0$. At the nodes the interpolant is exact. Consequently $P_0\le f\le P_{8D}$ on the whole support.

Write $Q(v)=(v-e)\prod_i(v-a_i)^2$. The endpoint value basis is $Q(v)/(v-e)$ normalised to one at $e$. For an interior node $a$, put $R(v)=Q(v)/(v-a)^2$. Its derivative basis is $B(v)=(v-a)R(v)/R(a)$. Its value basis is $A(v)=R(v)/R(a)-B(v)R'(a)/R(a)$. These polynomials have the stated interpolation data. Their integrals follow by linearity from $\mathbb E[v^k]=D^km_k$. The derivative input is the exact fraction $1/(D+a)$.

For each logarithm, divide its argument by powers of two to bring it into $[1,2]$. For the reduced argument $x$, put $w=(x-1)/(x+1)$. Take the first 32 terms of $2\sum_{j\ge0}w^{2j+1}/(2j+1)$. The omitted tail is between zero and $2w^{65}/[65(1-w^2)]$. The same series evaluates $\log 2$. The program multiplies each logarithm interval by its signed weight, divides by two for entropy per vertex, rounds the lower endpoint down and the upper endpoint up to 17 decimal places, and prints both as strings.
