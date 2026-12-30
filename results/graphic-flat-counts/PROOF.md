# Flat counts of graphs are not unimodal

For a matroid $`M`$ let $`W_k(M)`$ be the number of its flats of rank $`k`$. For a finite graph $`G`$ write $`W_k(G)`$ for the number of rank-$`k`$ flats of the cycle matroid of $`G`$. The flats of the cycle matroid correspond to the partitions of $`V(G)`$ into *connected blocks*, that is, blocks $`B`$ for which $`G[B]`$ is connected: a flat gives the partition into its components, and a partition gives the set of edges inside its blocks. The rank of the flat is $`|V(G)|`$ minus the number of blocks. So $`W_k(G)`$ counts the partitions of $`V(G)`$ into $`|V(G)|-k`$ connected blocks.

A sequence *has at least $`m`$ peaks* if there are indices $`k_1<l_1<k_2<l_2<\cdots<l_{m-1}<k_m`$ such that the value at each $`l_i`$ is smaller than the values at $`k_i`$ and at $`k_{i+1}`$. This agrees with the usual count of local maxima, where a plateau counts once: cut the index set at $`l_1,\dots,l_{m-1}`$, and take the maximum over each of the $`m`$ pieces, end points included. By the strict inequalities no maximum is attained at a cut, so each piece contains a peak. A unimodal sequence does not have two peaks.

**Theorem 1.** For every $`m\ge1`$ there is a finite simple bipartite graph $`G`$ for which $`(W_k(G))_k`$ has at least $`m`$ peaks.

Cycle matroids are representable over every field. So Rota's unimodality conjecture fails for graphic and for regular matroids. It fails for binary matroids too, but that already follows from earlier work, see Section 5.

**Theorem 2.** Let $`c_1,\dots,c_m`$ be positive real numbers and let $`\varepsilon>0`$. There are integers $`q_0,N`$ and a real number $`\lambda>0`$ such that for every field $`K`$ with at least $`q_0`$ elements some simple $`K`$-representable matroid $`M`$ satisfies
```math
\bigl|\lambda\,W_{N+k}(M)-c_k\bigr|<\varepsilon\qquad(k=1,\dots,m).
```

So the ratios between consecutive Whitney numbers can be prescribed arbitrarily, up to any given error.

Both theorems copy the independent sets of an auxiliary graph $`F`$ into the flats of a matroid. Write $`i_k(F)`$ for the number of independent $`k`$-subsets of $`V(F)`$, and $`I(F)=\sum_k i_k(F)`$ for the number of all independent sets, including $`\varnothing`$.

## 1. From independent sets to connected partitions

Let $`F`$ be a finite simple graph with vertex set $`V`$ and edge set $`E`$, and let $`s\ge1`$. The graph $`G=G(F,s)`$ has the vertices

- $`0`$, the *apex*,
- the elements of $`V`$,
- a vertex $`c_{e,l}`$ for every $`e\in E`$ and $`1\le l\le s`$,

and the edges $`0v`$ for $`v\in V`$, together with $`u\,c_{e,l}`$ and $`v\,c_{e,l}`$ for $`e=uv\in E`$ and $`1\le l\le s`$. It is simple and bipartite, with parts $`V`$ and $`\{0\}\cup\{c_{e,l}\}`$. The edges of $`F`$ are not edges of $`G`$.

Put $`\delta=(2/3)^s`$.

**Lemma 1.**
(a) For every $`k`$, $`W_k(G)`$ is at least the number of pairs $`(I,\chi)`$ where $`I\subseteq V`$ is independent in $`F`$, $`\chi`$ is a function from $`E\times\{1,\dots,s\}`$ to $`\{0,1,2\}`$, and $`|I|+|\chi^{-1}(\{1,2\})|=k`$.
(b) $`\displaystyle\sum_k W_k(G)\le 3^{s|E|}\,I(F)\,(1+\delta)^{|V|+|E|}`$.

*Proof.* Fix for each $`e\in E`$ an order of its ends, $`e=u_ev_e`$.

(a) Given $`(I,\chi)`$, let the partition $`P(I,\chi)`$ be as follows. The block of $`0`$ contains $`I`$. The elements of $`V\setminus I`$ lie in different blocks, none of which contains $`0`$. The vertex $`c_{e,l}`$ is a block by itself if $`\chi(e,l)=0`$, joins the block of $`u_e`$ if $`\chi(e,l)=1`$, and joins the block of $`v_e`$ if $`\chi(e,l)=2`$. Every block is connected, since $`0`$ is adjacent to all of $`V`$ and $`c_{e,l}`$ to $`u_e`$ and $`v_e`$. Starting from singletons, each element of $`I`$ and each $`c_{e,l}`$ with $`\chi(e,l)\ne0`$ reduces the number of blocks by one, so the rank is $`|I|+|\chi^{-1}(\{1,2\})|`$. The pair can be recovered from the partition: $`I`$ is the set of $`v\in V`$ in the block of $`0`$, and because $`I`$ is independent, $`u_e`$ and $`v_e`$ are never in the same block, so $`\chi(e,l)`$ is determined.

(b) Let $`P`$ be a partition of $`V(G)`$ into connected blocks. Let $`S\subseteq V`$ be the set of elements of $`V`$ in the block of $`0`$, and let $`J\subseteq E`$ be the set of edges $`e`$ for which $`u_e,v_e`$ are in the same block and that block does not contain $`0`$. Define $`\chi(e,l)=1`$ if $`c_{e,l}`$ is in the block of $`u_e`$, otherwise $`\chi(e,l)=2`$ if it is in the block of $`v_e`$, and otherwise $`\chi(e,l)=0`$.

The triple $`(S,J,\chi)`$ determines $`P`$. Since blocks are connected, $`P`$ is the partition into components of the graph formed by the edges of $`G`$ inside blocks. These are the edges $`0v`$ with $`v\in S`$, the edges $`u_ec_{e,l}`$ with $`\chi(e,l)=1`$, and the edges $`v_ec_{e,l}`$ with either $`\chi(e,l)=2`$, or $`\chi(e,l)=1`$ and $`u_e,v_e`$ in the same block. The last condition means that $`e\in J`$ or $`u_e,v_e\in S`$. So the triple determines this graph.

Let $`E(S)`$ be the set of edges of $`F`$ with both ends in $`S`$. It is disjoint from $`J`$. If $`e\in J\cup E(S)`$, then $`\chi(e,l)\ne2`$ for all $`l`$. So for given $`S`$ and $`J`$ there are at most $`2^{s|J\cup E(S)|}3^{s(|E|-|J\cup E(S)|)}=3^{s|E|}\delta^{|J|+|E(S)|}`$ possible $`\chi`$. Hence
```math
\sum_kW_k(G)\le3^{s|E|}\sum_{J\subseteq E}\delta^{|J|}\sum_{S\subseteq V}\delta^{|E(S)|}
=3^{s|E|}(1+\delta)^{|E|}\sum_{S\subseteq V}\delta^{|E(S)|}.
```
For $`S\subseteq V`$ let $`R=\{u_e:e\in E(S)\}`$. Then $`|R|\le|E(S)|`$ and $`S\setminus R`$ is independent. The pair $`(S\setminus R,R)`$ determines $`S`$. Therefore $`\sum_S\delta^{|E(S)|}\le I(F)\sum_{R\subseteq V}\delta^{|R|}=I(F)(1+\delta)^{|V|}`$. $`\square`$

If $`I`$ and $`\chi`$ are chosen uniformly, the rank in (a) is $`|I|`$ plus a sum of $`s|E|`$ independent variables that are $`1`$ with probability $`2/3`$ and $`0`$ otherwise. This sum has standard deviation $`\sqrt{2s|E|}/3`$. To see several peaks we need a graph $`F`$ whose independent sets fall into equally large groups with sizes much further apart than $`\sqrt{s|E|}`$.

## 2. The auxiliary graph

Let $`p`$ be a prime, $`X=\mathbb F_p^2`$ and $`n=|X|=p^2`$. For $`x=(u,v)`$ and $`y=(a,b)`$ in $`X`$ write $`x\sim y`$ if $`v=au+b`$. Each $`x`$ is related to exactly $`p`$ elements $`y`$, and each $`y`$ to exactly $`p`$ elements $`x`$. Two different elements $`x,x'`$ have at most one common $`y`$, and two different $`y,y'`$ have at most one common $`x`$.

For $`T\subseteq X`$ let $`N(T)`$ be the set of all $`y`$ related to some $`x\in T`$, or, in the other direction, the set of all $`x`$ related to some $`y\in T`$. The next lemma holds for both.

**Lemma 2.** If $`|T|=t`$, then $`|N(T)|\ge tp^2/(t+p)`$.

*Proof.* Let $`d(y)`$ be the number of elements of $`T`$ related to $`y`$. Then $`\sum_yd(y)=tp`$ and $`\sum_yd(y)^2\le tp+t(t-1)\le t(p+t)`$. By Cauchy–Schwarz, $`(tp)^2\le|N(T)|\,t(p+t)`$. $`\square`$

Two graphs with four vertices serve as building blocks: the star $`K_{1,3}`$ and the matching $`2K_2`$. Both have exactly $`9`$ independent sets. Their independent sets are counted by size in $`1+4z+3z^2+z^3`$ and $`1+4z+4z^2`$, so the average sizes are $`13/9`$ and $`12/9`$.

Fix $`m\ge2`$. The graph $`F=F(m,p)`$ has the vertex set $`\{1,\dots,m\}\times X\times\{1,\dots,m\}\times\{1,2,3,4\}`$. We call $`i`$ the *side* and $`x`$ the *site* of $`(i,x,j,c)`$. The edges are:

- for each $`(i,x,j)`$, the edges of a copy of $`K_{1,3}`$ if $`j\le i`$, and of $`2K_2`$ if $`j>i`$, on the four vertices $`(i,x,j,\cdot)`$
- for $`i<i'`$ and $`x\sim y`$, all edges between $`(i,x,\cdot,\cdot)`$ and $`(i',y,\cdot,\cdot)`$

So $`|V(F)|=4m^2n`$ and $`|E(F)|\le 3m^2n+\binom m2 p\,n\,(4m)^2\le 11m^4p^3`$.

Put $`Q=9^m`$. The vertices of one site induce a graph with $`Q`$ independent sets. No edges join different sites of the same side. So there are exactly $`Q^n`$ independent sets contained in side $`i`$. If one of them is chosen uniformly, its size is a sum of $`mn`$ independent variables with values in $`\{0,1,2,3\}`$ and has the mean
```math
\frac{13i+12(m-i)}{9}\,n=\frac{12m+i}{9}\,n .
```

**Lemma 3.** For fixed $`m`$ and all sufficiently large $`p`$, $`I(F)\le3mQ^n`$.

*Proof.* For an independent set $`S`$ let $`T_i\subseteq X`$ be the set of sites of side $`i`$ that $`S`$ meets. If $`i\ne j`$, then $`T_i\cap N(T_j)=\varnothing`$, with $`N`$ taken in the appropriate direction. For a given $`T\subseteq X`$, at most $`Q^{|T|}`$ independent subsets of a side meet only sites in $`T`$.

Let $`T_i`$ be a largest of the sets $`T_1,\dots,T_m`$, let $`T_j`$ be a largest of the others, and let $`t=|T_j|`$.

*Case A: $`t\ge(4m-1)p`$.* By Lemma 2, $`N(T_i)`$ and $`N(T_j)`$ have at least $`(1-\frac1{4m})n`$ elements, because $`t\mapsto t/(t+p)`$ is increasing. Hence every $`T_l`$ has at most $`n/(4m)`$ elements: use $`N(T_i)`$ for $`l\ne i`$ and $`N(T_j)`$ for $`l=i`$. There are at most $`2^n`$ choices for each $`T_l`$. So this case gives at most
```math
\bigl(2^nQ^{n/(4m)}\bigr)^m=(2\cdot9^{1/4})^{mn}\le9^{mn}=Q^n
```
independent sets.

*Case B: $`t<(4m-1)p`$.* By Lemma 2, $`|N(T_j)|\ge tp^2/(4mp)=tp/(4m)`$. Fix $`i`$ and $`t`$. The part of $`S`$ in a side $`l\ne i`$ meets at most $`t`$ sites, and there are at most $`(nQ)^t`$ such parts: list $`t`$ pairs of a site and an independent set at that site, with repetitions if necessary. When the parts in all sides $`l\neq i`$ are given, $`T_i`$ is contained in a set of at most $`n-tp/(4m)`$ sites, so there are at most $`Q^{n-tp/(4m)}`$ choices for the part in side $`i`$. The number of independent sets in this case is therefore at most
```math
m\,Q^n\sum_{t\ge0}\Bigl((nQ)^{m}\,Q^{-p/(4m)}\Bigr)^t .
```
For large $`p`$ the ratio of this geometric series is at most $`1/2`$, and the sum is at most $`2`$.

Together, $`I(F)\le Q^n+2mQ^n\le3mQ^n`$. $`\square`$

## 3. Proof of Theorem 1

For $`m=1`$ any graph will do. Let $`m\ge2`$, let $`p`$ be a large prime, $`F=F(m,p)`$, $`s=\lfloor\sqrt p\rfloor`$ and $`G=G(F,s)`$. Constants in $`O(\cdot)`$ depend only on $`m`$. Put $`Z=3^{s|E|}Q^n`$.

**Upper bound for the total.** We have $`|V|+|E|=O(p^3)`$ and $`\delta=(2/3)^{\lfloor\sqrt p\rfloor}`$, so $`(1+\delta)^{|V|+|E|}\le2`$ for large $`p`$. By Lemmas 1(b) and 3,
```math
\sum_kW_k(G)\le6mZ. \tag{1}
```

**Concentration.** For $`1\le i\le m`$ consider the $`Z`$ pairs $`(I,\chi)`$ for which $`I`$ is an independent set in side $`i`$. For a uniformly random pair, the rank $`|I|+|\chi^{-1}(\{1,2\})|`$ is a sum of $`mn+s|E|`$ independent variables with values in $`\{0,1,2,3\}`$. Its mean is
```math
\mu_i=\tfrac23s|E|+\tfrac{12m+i}9n,
```
and its variance is at most $`9(mn+s|E|)=O(p^{7/2})`$. Let $`r=\lceil p^{15/8}\rceil`$. By Chebyshev's inequality the rank differs from $`\mu_i`$ by more than $`r`$ with probability $`O(p^{7/2-15/4})=O(p^{-1/4})`$, so with probability at most $`1/2`$ for large $`p`$. By Lemma 1(a),
```math
\sum_{|k-\mu_i|\le r}W_k(G)\ge\tfrac12Z .
```
At most $`2r+1`$ integers $`k`$ occur in the sum. So there is $`k_i`$ with $`|k_i-\mu_i|\le r`$ and
```math
W_{k_i}(G)\ge\frac{Z}{2(2r+1)}. \tag{2}
```

**Valleys.** Let $`1\le i<m`$. Since $`\mu_{i+1}-\mu_i=n/9=p^2/9`$, there are at least $`p^2/9-2r-1`$ integers strictly between $`k_i`$ and $`k_{i+1}`$, and for large $`p`$ this is more than $`12m(2r+1)`$, because $`r=O(p^{15/8})`$. If $`W_k(G)\ge\min(W_{k_i}(G),W_{k_{i+1}}(G))`$ held for all of them, (2) would give $`\sum_kW_k(G)>12m(2r+1)\cdot\frac{Z}{2(2r+1)}=6mZ`$, against (1). So there is $`l_i`$ with $`k_i<l_i<k_{i+1}`$ and $`W_{l_i}(G)<\min(W_{k_i}(G),W_{k_{i+1}}(G))`$. $`\square`$

The case $`m=2`$ is the failure of unimodality.

## 4. Proof of Theorem 2

Let $`F`$ be a finite simple graph with vertex set $`V`$ and edge set $`E`$, let $`N=|E|`$, and let $`K`$ be a field with a subset $`A`$ of $`s\ge2`$ elements. Take a $`K`$-vector space with a basis consisting of vectors $`e_v`$ for $`v\in V`$ and $`g_\gamma`$ for $`\gamma\in E`$. Let $`M=M(F,A)`$ be the matroid of the vectors

- $`e_v`$ for $`v\in V`$
- $`p_{\gamma,a}=g_\gamma+a\,t_\gamma`$ with $`t_\gamma=e_u+e_v`$, for $`\gamma=uv\in E`$ and $`a\in A`$

These vectors are nonzero and pairwise not proportional, so $`M`$ is simple.

**Lemma 4.** For every $`k`$,
```math
0\le W_{N+k}(M)-s^Ni_k(F)\le2^{|V|}3^Ns^{N-1}.
```

*Proof.* Let $`L`$ be a flat, $`I=\{v:e_v\in L\}`$, and $`L_\gamma=\{a\in A:p_{\gamma,a}\in L\}`$. If $`|L_\gamma|\ge2`$, then the span of $`L`$ contains $`t_\gamma`$ and $`g_\gamma`$, so $`L_\gamma=A`$. Hence each $`L_\gamma`$ is $`\varnothing`$, a single element, or $`A`$, and $`L`$ is determined by $`I`$ and the sets $`L_\gamma`$.

*Flats for which every $`L_\gamma`$ is a single element.* Say $`L_\gamma=\{a_\gamma\}`$. If $`\gamma=uv`$ had both ends in $`I`$, then $`t_\gamma`$ would be in the span of $`L`$ and $`L_\gamma=A`$, a contradiction since $`s\ge2`$. So $`I`$ is independent in $`F`$. Conversely, let $`I`$ be independent, let $`a_\gamma\in A`$ be arbitrary, and let $`U`$ be the span of all $`e_v`$ with $`v\in I`$ and all $`p_{\gamma,a_\gamma}`$. An element of $`U`$ whose coordinates at all $`g_\gamma`$ vanish lies in the span of $`\{e_v:v\in I\}`$. So $`e_w\in U`$ only if $`w\in I`$. If $`p_{\gamma,a}\in U`$ with $`a\ne a_\gamma`$, then $`(a-a_\gamma)t_\gamma\in U`$, so both ends of $`\gamma`$ are in $`I`$, which is impossible. So these vectors form a flat. Its rank is $`|I|+N`$. There are exactly $`s^Ni_k(F)`$ such flats of rank $`N+k`$.

*All other flats.* At most $`N-1`$ of the sets $`L_\gamma`$ are single elements. The number of these flats is at most
```math
2^{|V|}\sum_{j=0}^{N-1}\binom Nj2^{N-j}s^j\le2^{|V|}3^Ns^{N-1}.\qquad\square
```

It remains to prescribe the numbers $`i_k(F)`$ up to a common factor. The construction is that of Alavi, Malde, Schwenk and Erdős (*The vertex independence sequence of a graph is not constrained*, 1987), who used it to realize every ordering of $`i_1,\dots,i_m`$. For $`\Lambda\ge1`$ and $`1\le a\le m`$ let $`n_a=\lceil(c_a\Lambda)^{1/a}\rceil`$. Let $`F_a`$ be the disjoint union of $`a`$ complete graphs with $`n_a`$ vertices, and let $`F`$ be the join of $`F_1,\dots,F_m`$: the disjoint union with all edges between different $`F_a`$ added. A nonempty independent set of $`F`$ lies in one $`F_a`$. So for $`1\le k\le m`$
```math
i_k(F)=\sum_{a=k}^m\binom akn_a^k .
```
When $`\Lambda\to\infty`$, the term $`a=k`$ is $`n_k^k=c_k\Lambda(1+o(1))`$, and the terms with $`a>k`$ are $`O(\Lambda^{k/a})=o(\Lambda)`$. So $`i_k(F)/\Lambda\to c_k`$ for $`k=1,\dots,m`$. Fix an integer $`\Lambda`$, and with it $`F`$, such that $`|i_k(F)/\Lambda-c_k|<\varepsilon/2`$ for all these $`k`$. By Lemma 4,
```math
\Bigl|\frac{W_{N+k}(M)}{s^N\Lambda}-\frac{i_k(F)}\Lambda\Bigr|\le\frac{2^{|V|}3^N}{s\Lambda},
```
and this is less than $`\varepsilon/2`$ if $`s`$ is large enough. Take $`q_0`$ to be such an $`s`$, and let $`A`$ be a set of $`q_0`$ elements of $`K`$. Theorem 2 holds with $`\lambda=1/(s^N\Lambda)`$. $`\square`$

## 5. Remarks

**Top-heaviness.** Theorem 1 is consistent with the theorem of Braden, Huh, Matherne, Proudfoot and Wang that $`W_0\le W_1\le\cdots\le W_{\lfloor r/2\rfloor}`$ and $`W_k\le W_{r-k}`$ for $`k\le r/2`$. All valleys must lie in the upper half of the ranks. Here the rank of $`G`$ is $`r=|V|+s|E|`$, and the indices $`k_i`$ chosen in the proof are near $`\frac23s|E|`$.

**Relation to earlier counterexamples.** Divoux, Larson, Lowen and Wang start from theta graphs, where log-concavity fails, and multiply $`W_k`$ by about $`q^k`$ with Whittle's $`q`$-lift, which needs a representation over a field with $`q`$ elements. For $`q>2`$ the lift contains lines with $`q+1`$ points, so it is not binary.

Their method does reach binary matroids if one lift over a large field is replaced by several lifts over $`\mathbb F_2`$. Each binary lift replaces $`W_i`$ by $`2^iW_i+W_{i-1}`$, so $`u`$ of them multiply $`W_i`$ by about $`2^{ui}`$. For the theta graph with paths of lengths $`1,29,29,29`$ and $`u=6`$ this gives a simple binary matroid with $`5695`$ elements and $`W_{83}<\min(W_{82},W_{84})`$, which [check.py](check.py) verifies. So for binary matroids Theorem 1 is not needed.

Lifts do not reach regular or graphic matroids. Contracting a suitable set in the binary lift of a matroid with a circuit of at least three elements gives, up to parallel elements, the binary lift of a triangle. That is the Fano plane, which is not regular. In Theorem 1 all peaks come from a graph directly. The mechanism is the coexistence of $`m`$ kinds of typical flats, as in the bipartite graphs with non-unimodal independence sequences of Bhattacharyya and Kahn ([arXiv:1301.1752](https://arxiv.org/abs/1301.1752)).

**What is not claimed.** The graphs in Theorem 1 are very large, and we do not know a small example. We do not know whether unimodality holds for planar graphs. For every fixed $`m`$ the theorem gives at least $`m`$ peaks, not exactly $`m`$.
