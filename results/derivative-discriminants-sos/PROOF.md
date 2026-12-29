# Discriminants of all derivatives are sums of squares

Claude Opus 5.6 and [@adhyaay-karnwal](https://github.com/adhyaay-karnwal) · 29 December 2026

## 1. Statement

Let $`x_1,\ldots,x_n`$ be independent variables and

```math
P(T)=\prod_{i=1}^n(T-x_i).
```

Fix $`0\le k\lt n`$ and put $`m=n-k`$, the degree of $`P^{(k)}`$. For a monic polynomial $`f`$ of degree $`m`$ with roots $`\theta_1,\ldots,\theta_m`$, the *Hermite matrix* is

```math
H(f)=\Bigl(\sum_{l=1}^m\theta_l^{\,i+j}\Bigr)_{0\le i,j\le m-1}.
```

Its entries are polynomials in the coefficients of $`f`$, and $`\det H(f)=\mathop{\mathrm{disc}}(f)`$. A symmetric matrix over $`\mathbb R[x_1,\ldots,x_n]`$ is an *SOS matrix* if it equals $`A^{\mathsf T}A`$ for a rectangular matrix $`A`$ over the same ring.

Riener and Shapiro ([arXiv:2605.25743v3](https://arxiv.org/abs/2605.25743v3)) state two conjectures.

- **Conjecture 1.1 (sum-of-squares question).** For all $`n\ge2`$ and $`0\le k\le n-2`$, $`\mathop{\mathrm{disc}}(P^{(k)})`$ is a sum of squares of polynomials in the differences $`x_i-x_j`$.
- **Hermite-matrix SOS conjecture.** For all $`n\ge2`$ and $`0\le k\le n-2`$, the Hermite matrix of $`P^{(k)}/\mathop{\mathrm{lc}}(P^{(k)})`$ is an SOS matrix over $`\mathbb R[x_1,\ldots,x_n]`$.

**Both are true.** The earliest proof we know of is in [kolinhuang0427/open-math-results](https://github.com/kolinhuang0427/open-math-results/blob/5697c5af6a422ea6ded896ee2808414308178443/targets/riener-2605.25743-conjHermite/PROOF.md), 27 November 2026. Its Lemma 3 is the expansion with coefficients $`\lvert W\rvert/(d+1)`$ and the cancellation of $`s-t`$ used in the proof of Theorem 1 below. It then shows positivity with characters and an integral, where we use the sets $`J`$. A second proof, in [FlareZ123/sniper](https://github.com/FlareZ123/sniper/blob/7e549b99204e2b9b9a29848f92532100d54fa055/problems/derivative-hermite-sos/im-results/all-derivatives-agent16.md), 1 December 2026, deletes one root at a time and extends to characteristic polynomials of symmetric matrices. We learned of both after completing the proof below. Theorem 2 proves the second and Theorem 3 the first. Both follow from one identity, Theorem 1.

## 2. Notation

For $`A\subseteq[n]`$ write $`p_A(T)=\prod_{i\in A}(T-x_i)`$. For $`0\le a\le n`$ and $`J\subseteq[n]`$ put

```math
f_a(T)=\sum_{|A|=a}p_A(T),\qquad
F_J(T)=\sum_{\substack{|A|=m-1\\ A\cap J=\varnothing}}p_A(T).
```

Differentiating a product of $`n`$ linear factors $`k`$ times removes $`k`$ of them in every order, so

```math
P^{(k)}=k!\,f_m,\qquad f_m'=(k+1)f_{m-1}. \tag{1}
```

The second formula follows from the first for $`k`$ and $`k+1`$.

## 3. The identity

**Theorem 1.** For $`1\le m\le n`$ and $`k=n-m`$,

```math
\frac{f_m(s)f_{m-1}(t)-f_{m-1}(s)f_m(t)}{s-t}
=\sum_{1\le|J|\le k+1}\binom{k+1}{|J|}^{-1}F_J(s)\,F_J(t). \tag{2}
```

The sum runs over subsets $`J`$ of $`[n]`$. For $`k=0`$ it is the classical formula $`\sum_i p_{[n]\setminus i}(s)\,p_{[n]\setminus i}(t)`$.

**Earlier work.** The case $`s=t`$ is due to Gao and Wagner ([arXiv:1411.7735](https://arxiv.org/abs/1411.7735), equation (2.2) in the proof of Proposition 6, 2014). They proved

```math
e_d^2-e_{d-1}e_{d+1}=\frac1{d+1}\sum_{j=0}^d\binom dj^{-1}\sum_{|J|=j}\Bigl(\prod_{i\in J}y_i\Bigr)^2e_{d-j}(y_i:i\notin J)^2 .
```

Put $`d=k+1`$ and $`y_i=(T-x_i)^{-1}`$ and multiply by $`\prod_i(T-x_i)^2`$. The result is (2) on the diagonal $`s=t=T`$, with the same weights. A sum of squares on the diagonal does not in general give one for the matrix: Cao and Wang ([arXiv:2611.20456](https://arxiv.org/abs/2611.20456)) construct a hyperbolic polynomial where it fails. The conjectures need the identity in two variables.

**Lemma.** For integers $`0\le q\le N`$,

```math
\sum_{j=0}^q\binom qj\binom Nj^{-1}=\frac{N+1}{N+1-q}.
```

*Proof.* We have $`\binom qj/\binom Nj=\binom{N-j}{N-q}/\binom Nq`$, since both sides equal $`\dfrac{q!\,(N-j)!}{(q-j)!\,N!}`$. Summing over $`j`$ gives $`\binom{N+1}{N-q+1}/\binom Nq=\binom{N+1}{q}/\binom Nq=(N+1)/(N+1-q)`$. ∎

*Proof of Theorem 1.* Expand the right side of (2) in the products $`p_A(s)p_B(t)`$ with $`|A|=|B|=m-1`$. A set $`J`$ contributes to the pair $`(A,B)`$ exactly when it is a nonempty subset of $`W=[n]\setminus(A\cup B)`$. Let $`q=|W|`$ and $`d=|A\setminus B|=|B\setminus A|`$. Then $`|A\cup B|=m-1+d`$, so

```math
q=k+1-d\le k+1. \tag{3}
```

The Lemma with $`N=k+1`$, minus its term $`j=0`$, gives the coefficient of $`p_A(s)p_B(t)`$:

```math
\frac{k+2}{k+2-q}-1=\frac{q}{k+2-q}=\frac{|W|}{d+1}.
```

Now multiply by $`s-t`$. For every $`i\in W`$ we have $`s-t=(s-x_i)-(t-x_i)`$, so

```math
(s-t)\,\frac{|W|}{d+1}\,p_A(s)p_B(t)
=\frac1{d+1}\sum_{i\in W}\bigl(p_{A\cup i}(s)\,p_B(t)-p_A(s)\,p_{B\cup i}(t)\bigr). \tag{4}
```

Sum the first terms of (4) over all $`(A,B)`$. The pair $`(A',B)`$ with $`|A'|=m`$ and $`|B|=m-1`$ arises from $`A=A'\setminus i`$ for each $`i\in A'\setminus B`$, and each time $`d+1=|A\setminus B|+1=|A'\setminus B|`$. So its total coefficient is $`|A'\setminus B|\cdot\frac1{|A'\setminus B|}=1`$. The set $`A'\setminus B`$ is nonempty because $`|A'|>|B|`$. The first terms therefore sum to $`f_m(s)f_{m-1}(t)`$. By the same argument with the roles of $`A`$ and $`B`$ exchanged, and $`d=|B\setminus A|`$, the second terms sum to $`f_{m-1}(s)f_m(t)`$. ∎

## 4. The Hermite matrix

Let $`f=P^{(k)}/\mathop{\mathrm{lc}}(P^{(k)})`$. By (1), $`f=\binom nk^{-1}f_m`$ and $`f'=(k+1)\binom nk^{-1}f_{m-1}`$. Put

```math
c=\frac{k+1}{\binom nk^2},\qquad w_J=\binom{k+1}{|J|}^{-1}.
```

Let $`\Phi`$ be the matrix whose rows are indexed by the sets $`J`$ with $`1\le|J|\le k+1`$ and whose entry $`\Phi_{J,i}`$ is the coefficient of $`T^i`$ in $`F_J`$, for $`0\le i\le m-1`$. Let $`W`$ be the diagonal matrix of the $`w_J`$. Let $`U`$ be the symmetric matrix

```math
U=\bigl([T^{\,i+j+1}]f\bigr)_{0\le i,j\le m-1}.
```

Since $`f`$ is monic of degree $`m`$, $`U`$ has ones on the antidiagonal $`i+j=m-1`$ and zeros beyond it. Hence $`\det U=\pm1`$, and $`U^{-1}`$ has entries in $`\mathbb Q[x_1,\ldots,x_n]`$.

**Theorem 2.** For all $`0\le k\lt n`$,

```math
H(f)=A^{\mathsf T}A,\qquad A=\sqrt{c}\;W^{1/2}\,\Phi\,U^{-1}.
```

*Proof.* Let $`\theta_1,\ldots,\theta_m`$ be the roots of $`f`$ in an algebraic closure of $`\mathbb R(x_1,\ldots,x_n)`$, and $`g_l(T)=f(T)/(T-\theta_l)`$. Then $`f'=\sum_lg_l`$, and

```math
f(s)g_l(t)-g_l(s)f(t)=\bigl((s-\theta_l)-(t-\theta_l)\bigr)g_l(s)g_l(t),
\quad\text{so}\quad
\frac{f(s)f'(t)-f'(s)f(t)}{s-t}=\sum_{l=1}^mg_l(s)g_l(t). \tag{5}
```

Synthetic division gives $`[T^i]g_l=\sum_{j}U_{ij}\theta_l^{\,j}`$. So the coefficient matrix of (5), with rows indexed by powers of $`s`$ and columns by powers of $`t`$, is $`U\,H(f)\,U`$. By Theorem 1 the same polynomial equals $`c\sum_Jw_JF_J(s)F_J(t)`$, with coefficient matrix $`c\,\Phi^{\mathsf T}W\Phi`$. Therefore $`U\,H(f)\,U=c\,\Phi^{\mathsf T}W\Phi`$. Multiply by $`U^{-1}`$ on both sides. ∎

## 5. The discriminant

**Theorem 3.** For all $`0\le k\lt n`$, with $`m=n-k`$,

```math
\mathop{\mathrm{disc}}\bigl(P^{(k)}\bigr)
=\Bigl(\frac{n!}{m!}\Bigr)^{2m-2}c^{\,m}
\sum_{\{J_1,\ldots,J_m\}}w_{J_1}\cdots w_{J_m}\,
\det\Bigl([T^i]F_{J_a}\Bigr)_{a,i}^{2}. \tag{6}
```

The sum runs over sets of $`m`$ distinct $`J`$ with $`1\le|J|\le k+1`$. Each determinant is a polynomial in the differences $`x_i-x_j`$ with rational coefficients.

*Proof.* The leading coefficient of $`P^{(k)}`$ is $`n!/m!`$, so $`\mathop{\mathrm{disc}}(P^{(k)})=(n!/m!)^{2m-2}\det H(f)`$. Since $`\det U^2=1`$, the proof of Theorem 2 gives $`\det H(f)=\det(c\,\Phi^{\mathsf T}W\Phi)`$. The Cauchy–Binet formula gives (6).

Replace every $`x_i`$ by $`x_i+h`$. Then $`F_J(T)`$ becomes $`F_J(T-h)`$. This multiplies $`\Phi`$ on the right by a unitriangular matrix that does not depend on $`J`$, so the determinants in (6) do not change. A polynomial $`G`$ in $`x_1,\ldots,x_n`$ that is invariant under all these translations satisfies $`G(x)=G(x_1-x_n,\ldots,x_{n-1}-x_n,0)`$, so it is a polynomial in the differences. ∎

## 6. Consequences

**Rational certificates.** The weights in (2) and (6) are positive rational numbers, and every positive rational number is a sum of four rational squares. So both certificates exist over $`\mathbb Q`$.

**Subdiscriminants.** The leading principal minors of $`H(f)`$ are the subdiscriminants of $`f`$. The order of the largest nonzero one is the number of distinct roots. A principal submatrix of an SOS matrix is an SOS matrix, so Cauchy–Binet shows that each is a sum of squares. Each is also invariant under translation. Substituting $`x_i\mapsto x_i-x_n`$ in the squares makes them polynomials in the differences.

**Products of linear forms.** Let $`h=\prod_{i=1}^n\ell_i`$ with real linear forms $`\ell_i`$ and let $`e`$ satisfy $`\ell_i(e)\ne0`$ for all $`i`$. Then $`h(Te-y)=\prod\ell_i(e)\cdot\prod(T-\ell_i(y)/\ell_i(e))`$. Substituting $`x_i=\ell_i(y)/\ell_i(e)`$ in Theorem 2 shows that for every $`k\lt n`$ the directional derivative $`D_e^kh`$, restricted to lines in the direction $`e`$ and made monic, has an SOS Hermite matrix.

**Nonnegative directions.** Let $`e_m`$ be the elementary symmetric polynomial and $`v\in\mathbb R^n_{\ge0}`$. The polynomial

```math
\frac{e_m(s\mathbf 1-x)\,D_ve_m(t\mathbf 1-x)-D_ve_m(s\mathbf 1-x)\,e_m(t\mathbf 1-x)}{s-t} \tag{7}
```

has an SOS coefficient matrix. By linearity we may take $`v`$ to be the $`i`$-th unit vector. Write $`f_m(T)=(T-x_i)a(T)+b(T)`$, where $`a`$ and $`b`$ are the sums of $`p_A`$ over $`A\not\ni i`$ with $`|A|=m-1`$ and $`|A|=m`$. Then $`D_ve_m(T\mathbf 1-x)=a(T)`$ and (7) equals

```math
a(s)a(t)+\frac{b(s)a(t)-a(s)b(t)}{s-t}.
```

If $`m=n`$ then $`b=0`$. Otherwise the second term is the left side of (2) for the $`n-1`$ roots other than $`x_i`$. For $`m\lt n`$ the hyperbolicity cone of $`e_m`$ is larger than the nonnegative orthant, and we do not treat the other directions.

## 7. Relation to the square-graph cone

Alexandersson and Shapiro conjectured more: that the discriminant is a nonnegative combination of symmetrized products of squared differences. Riener and Shapiro showed that this fails for $`(n,k)=(23,19)`$. The determinants in (6) are in general not monomials in the differences, so there is no conflict.
