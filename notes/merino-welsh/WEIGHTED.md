# The Merino–Welsh conjecture is a weighted product inequality

**Status.** This is a small structural observation with a complete proof. It does not settle any form of the Merino–Welsh conjecture.

For a finite graph $`G`$, parallel edges allowed, let $`A(G)=T_G(2,0)`$, $`C(G)=T_G(0,2)`$ and $`\tau(G)=T_G(1,1)`$ count acyclic orientations, totally cyclic orientations and maximal spanning forests. Call $`G`$ *admissible* if it has at least one edge, no loop and no bridge. Then all three counts are positive.

- Merino and Welsh (1999): $`\max\{A(G),C(G)\}\ge\tau(G)`$ for every admissible $`G`$.
- Conde and Merino (2009): $`A(G)\,C(G)\ge\tau(G)^2`$ for every admissible $`G`$.

The second statement implies the first. The original papers state these for 2-connected graphs or for connected graphs without loops and bridges. Here we use the class of all admissible graphs, which is closed under disjoint unions. Because the three counts are multiplicative over blocks, the product form is the same statement for all of these classes. For the maximum form this is not clear, and the theorem below is about admissible graphs. It also holds for connected admissible graphs, with one-vertex unions in place of disjoint unions.

## Theorem

1. The conjecture of Merino and Welsh holds for every admissible graph if and only if there is a single $`\theta\in[0,1]`$ such that

```math
A(G)^{\theta}\,C(G)^{1-\theta}\ \ge\ \tau(G)\qquad\text{for every admissible } G. \tag{1}
```

2. Every $`\theta`$ that satisfies (1) lies in the interval $`(0.4838,\ 0.5211)`$.

The Conde–Merino conjecture is the case $`\theta=1/2`$ of (1). So the 1999 conjecture already forces a product inequality whose exponents are within $`0.0211`$ of the exponents of the 2009 conjecture.

**Corollary.** The 1999 conjecture is false if there are admissible graphs $`G_1,G_2`$ with $`A(G_1)\gt\tau(G_1)\gt C(G_1)`$ and $`C(G_2)\gt\tau(G_2)\gt A(G_2)`$ such that

```math
\log\frac{A(G_1)}{\tau(G_1)}\ \log\frac{C(G_2)}{\tau(G_2)}\ \lt\ \log\frac{\tau(G_1)}{C(G_1)}\ \log\frac{\tau(G_2)}{A(G_2)} .
```

So a disproof does not need one graph in which both counts are too small. Two graphs that each satisfy the conjecture can be enough.

## Proof of part 1

Put $`s(G)=\bigl(\log\frac{A(G)}{\tau(G)},\ \log\frac{C(G)}{\tau(G)}\bigr)\in\mathbb R^2`$, let $`S`$ be the set of all $`s(G)`$ with $`G`$ admissible, and let $`Q=\{(x,y):x\lt0,\ y\lt0\}`$. The 1999 conjecture says $`S\cap Q=\emptyset`$.

The Tutte polynomial is multiplicative over disjoint unions (and over one-vertex unions, if one prefers connected graphs). A union of admissible graphs is admissible. So $`S`$ is closed under addition.

Suppose (1) holds for some $`\theta\in[0,1]`$. Then $`\theta x+(1-\theta)y\ge0`$ on $`S`$, while this expression is negative on $`Q`$. So $`S\cap Q=\emptyset`$.

Suppose conversely that $`S\cap Q=\emptyset`$. We claim that the convex hull of $`S`$ does not meet $`Q`$. If $`\sum\lambda_i s_i\in Q`$ is a finite convex combination of points $`s_i\in S`$, then, since $`Q`$ is open, we may change the $`\lambda_i`$ slightly to nonnegative rationals, not all zero, and stay in $`Q`$. Multiplying by a common denominator $`N`$ keeps the point in the cone $`Q`$ and gives an element $`\sum(N\lambda_i)s_i`$ of $`S\cap Q`$, a contradiction.

So the nonempty convex sets $`\operatorname{conv}S`$ and $`Q`$ are disjoint, and there are $`(a,b)\ne(0,0)`$ and $`c\in\mathbb R`$ with $`ax+by\ge c`$ on $`S`$ and $`ax+by\le c`$ on $`Q`$. Since $`Q`$ is a cone, $`ax+by`$ is bounded above on $`Q`$ only if $`a,b\ge0`$. Letting $`(x,y)\to(0,0)`$ in $`Q`$ gives $`c\ge0`$. Dividing by $`a+b\gt0`$ gives (1) with $`\theta=a/(a+b)`$. ∎

**Proof of the corollary.** By the hypothesis some positive integers $`p,q`$ satisfy

```math
\frac{\log(A(G_1)/\tau(G_1))}{\log(\tau(G_2)/A(G_2))}\ \lt\ \frac qp\ \lt\ \frac{\log(\tau(G_1)/C(G_1))}{\log(C(G_2)/\tau(G_2))},
```

and the disjoint union of $`p`$ copies of $`G_1`$ and $`q`$ copies of $`G_2`$ has $`A\lt\tau`$ and $`C\lt\tau`$. ∎

## Proof of part 2

We use a theorem of Lyons (*Asymptotic enumeration of spanning trees*, Combin. Probab. Comput. 14 (2005), 491–522, Theorem 3.2 and Example 1; stated in this form as Theorem 1.2 of Bencs and Csikvári, [arXiv:2105.06798](https://arxiv.org/abs/2105.06798)). McKay (1983) had proved it under a stronger condition on short cycles. Let $`d\ge3`$, and let $`H`$ run through connected $`d`$-regular graphs on $`n\to\infty`$ vertices whose girth tends to infinity. Then

```math
\tau(H)^{1/n}\ \to\ c_d=\frac{(d-1)^{d-1}}{(d^2-2d)^{d/2-1}},\qquad c_3=\frac4{\sqrt3},\qquad c_6=\frac{3125}{576}.
```

Finite $`d`$-regular graphs of arbitrarily large girth exist (Erdős and Sachs, 1963). They may be taken connected and bipartite: take a component, and if it is not bipartite, take its bipartite double cover, which is connected, $`d`$-regular and has at least the same girth. A $`d`$-regular bipartite graph with $`d\ge2`$ has no bridge, since removing one would leave a component whose two colour classes have degree sums $`da`$ and $`db-1`$. Fix such $`H`$, with $`m=dn/2`$ edges and colour classes of size $`n/2`$. Since $`H`$ is connected and bridgeless, its totally cyclic orientations are its strongly connected ones, and in these no vertex is a source or a sink.

**Upper bound for $`\theta`$.** Take $`d=3`$, and let $`2H`$ be $`H`$ with every edge doubled. It is admissible. Parallel edges must agree in an acyclic orientation, so $`A(2H)=A(H)\le2^{3n/2}`$. In $`2H`$ every vertex has six edges, and the stars of the vertices in one colour class partition the edges. At each of these vertices the two orientations that make it a source or a sink are excluded, so $`C(2H)\le(2^6-2)^{n/2}=62^{n/2}`$. Finally $`\tau(2H)=2^{n-1}\tau(H)`$. Insert this in (1), take logarithms, multiply by $`2/n`$ and let $`n\to\infty`$:

```math
\theta\log 8+(1-\theta)\log 62\ \ge\ 2\log2+2\log\frac4{\sqrt3}=\log\frac{64}3 ,
\qquad\text{so}\qquad \theta\le\frac{\log(93/32)}{\log(31/4)}\lt0.5211 .
```

**Lower bound for $`\theta`$.** Take $`d=6`$, and let $`S(H)`$ be $`H`$ with every edge subdivided once. It is admissible and has $`2m=6n`$ edges, so $`A(S(H))\le2^{6n}`$. In a strongly connected orientation the two halves of each edge are oriented alike, so $`C(S(H))=C(H)\le62^{n/2}`$ as before. A spanning tree of $`S(H)`$ contains both halves of the edges of a spanning tree of $`H`$ and exactly one half of every other edge, so $`\tau(S(H))=2^{m-n+1}\tau(H)=2^{2n+1}\tau(H)`$. In the same way (1) gives

```math
\theta\log 4096+(1-\theta)\log62\ \ge\ \log16+2\log\frac{3125}{576},
\qquad\text{so}\qquad \theta\ge\frac{\log\bigl(16\,(3125/576)^2/62\bigr)}{\log(4096/62)}\gt0.4838 .
```

∎

`check.py` verifies the two numerical inequalities with integers and the evaluations for $`2H`$ and $`S(H)`$ on small graphs.

## Remarks: sharper bounds

**A better proved lower bound.** Summing over the colour of each subdividing vertex in the chromatic polynomial at $`-1`$ gives $`A(S(H))=3^{m-n+1}\,T_H(4,\tfrac23)`$. By Theorem 1.3 of Bencs and Csikvári, for 6-regular $`H`$ of girth tending to infinity,

```math
A(S(H))^{1/n}\ \to\ 9\cdot5\,(25/21)^2=\frac{3125}{49}\approx63.776 .
```

Using this in place of $`2^6=64`$ improves the lower bound to $`\theta\ge0.4846`$.

**Numerical estimate.** With computed large-girth values in place of the crude bounds on $`A`$ and $`C`$, a random search over regular and irregular cores with edges replaced by small series-parallel graphs suggests that $`\theta`$ must lie between about $`0.4885`$ and $`0.5037`$. The lower end comes from subdivided 6-regular graphs. The upper end comes from cubic graphs in which each edge is replaced by a double edge, except that the edges of a perfect matching are replaced by two double edges in series. These values come from floating-point evaluation of a local model (a Bethe approximation). They are not proved.
