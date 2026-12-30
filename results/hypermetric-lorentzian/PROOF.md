# Proof

## 1. Statements

For an integer vector $`h=(h_1,\dots,h_n)`$ with $`\sum h_i=1`$ and a symmetric matrix $`P=(p_{ij})`$ with positive entries put

```math
R_h(P)=\prod_i p_{ii}^{h_i(h_i-1)/2}\prod_{i<j}p_{ij}^{h_ih_j},\qquad d(h)=\tfrac12\Big(\sum_i h_i^2-1\Big),\qquad C(h)=\sup_P R_h(P).
```

The supremum is over all symmetric $`P`$ with positive entries and exactly one positive eigenvalue ("positive Lorentzian matrices"). Tang and Wang conjecture $`C(h)\le 2^{d(h)}`$ for all $`h`$ with $`d(h)>0`$ ([arXiv:2612.38194v1](https://arxiv.org/abs/2612.38194v1), Conjecture 1.6). The *negative mass* of $`h`$ is $`s=\sum_{h_i<0}|h_i|`$. Let $`u_s=(1^{s+1},(-1)^s)`$, with positive indices $`0,\dots,s`$ and negative indices $`1',\dots,s'`$, so that

```math
R_{u_s}(P)=\frac{\prod_{0\le i<k\le s}p_{ik}\ \prod_{1\le j\le l\le s}p_{j'l'}}{\prod_{i=0}^{s}\prod_{j=1}^{s}p_{ij'}} .
```

**Theorem 1.** $`C(u_3)=8`$. Consequently $`C(h)\le 2^s\le 2^{d(h)}`$ for every $`n`$ and every integer vector $`h`$ of negative mass $`s\le 3`$ with $`d(h)>0`$.

**Theorem 2.** Let $`s\ge1`$, and let $`P`$ be a symmetric matrix of order $`2s+1`$ with exactly one positive eigenvalue, with $`p_{ii}=0`$ for the positive indices $`i=0,\dots,s`$ and all other entries positive. If the block $`(p_{ik})_{0\le i,k\le s}`$ has rank at most $`4`$, then $`R_{u_s}(P)\le 2^s`$.

The matrices of Theorem 2 lie in the closure of the positive Lorentzian matrices, and $`R_{u_s}`$ does not involve the entries that vanish. In geometric terms the positive indices are ideal points, and the negative ones interior points, of a hyperbolic space, and the rank condition says that the ideal points lie on the boundary of a hyperbolic subspace of dimension at most $`3`$. The condition holds automatically for $`s\le3`$. Section 2 reduces positive Lorentzian matrices to matrices with $`p_{ii}=0`$ for positive $`i`$, so Theorem 1 follows from Theorem 2 and the lower bound in Section 5. For $`s\ge4`$ this reduction produces blocks of full rank $`s+1`$, so there Theorem 2 covers only a part of the boundary, and says nothing by itself about $`C(u_s)`$.

**Theorem 3.** For $`2\times2`$ Hermitian matrices put $`\{M,N\}=\operatorname{tr}(\operatorname{adj}(M)N)`$. For $`\psi\in\mathbb C^2`$ let $`v(\psi)=(\psi_1^{s-k}\psi_2^{k})_{k=0}^{s}\in\mathbb C^{s+1}`$. Let $`M_1,\dots,M_s`$ be positive definite, and let $`H=H(M_1,\dots,M_s)`$ be the Hermitian $`(s+1)\times(s+1)`$ matrix with

```math
v(\psi)^*H\,v(\psi)=\prod_{j=1}^s\psi^*M_j\psi\qquad(\psi\in\mathbb C^2).
```

Then

```math
\det H\ \ge\ \prod_{j=1}^s\det M_j\prod_{1\le j<l\le s}\{M_j,M_l\}.
```

**What is not proved.** The conjecture for general $`h`$ of negative mass $`s\ge4`$. See Section 6.

## 2. Reductions

**Unit weights.** Let $`h`$ have negative mass $`s`$. Then $`\sum|h_i|=2s+1`$. Let $`P'`$ be the matrix of order $`2s+1`$ that repeats the index $`i`$ of $`P`$ exactly $`|h_i|`$ times, with the sign of $`h_i`$ attached to each copy, so that $`P'=EPE^{\mathsf T}`$ for a $`0/1`$ matrix $`E`$. It has positive entries and one positive eigenvalue. If $`h_i=m>0`$, the copies contribute $`p_{ii}^{\binom m2}`$ to $`R_{u_s}(P')`$. If $`h_i=-m<0`$, they contribute $`p_{ii}^{m+\binom m2}`$. Both exponents equal $`h_i(h_i-1)/2`$. Hence $`R_h(P)=R_{u_s}(P')`$ and $`C(h)\le C(u_s)`$. Moreover

```math
d(h)=\tfrac12\Big(\sum_i|h_i|-1\Big)+\sum_i\binom{|h_i|}2=s+\sum_i\binom{|h_i|}2\ \ge\ s .
```

If $`s=0`$, then $`h`$ is a unit vector and $`d(h)=0`$. This is Tang and Wang's Proposition 1.7. So Theorem 1 needs only $`C(u_s)\le 2^s`$ for $`s=1,2,3`$, and $`C(u_3)\ge8`$.

**Gram vectors.** Let $`s\ge1`$ and let $`P`$ be positive Lorentzian of order $`2s+1`$. Then $`P`$ is the Gram matrix of vectors in some $`\mathbb R^{1,m}`$, with form $`\langle\cdot,\cdot\rangle`$ of signature $`(1,m)`$. The diagonal entries are positive, so all vectors are timelike. All products are positive, so after a common sign change all vectors lie in the open forward cone. Write $`x_0,\dots,x_s`$ for the positive indices and $`V_1,\dots,V_s`$ for the negative ones.

The entries $`\langle x_i,x_i\rangle`$ do not occur in $`R_{u_s}`$. Add $`s+1`$ new spacelike dimensions with orthonormal vectors $`\varepsilon_i`$, $`\langle\varepsilon_i,\varepsilon_i\rangle=-1`$, and replace $`x_i`$ by $`x_i+\langle x_i,x_i\rangle^{1/2}\varepsilon_i`$. The new $`x_i`$ are null vectors in the closed forward cone, and all other products are unchanged. For a matrix as in Theorem 2 the $`x_i`$ are null from the start, the $`V_j`$ are timelike, and since all products $`\langle x_i,V_j\rangle`$, $`\langle V_j,V_l\rangle`$ are positive, all vectors are again forward after a common sign change. **From now on the $`x_i`$ are null and the $`V_j`$ timelike, all forward, with positive products.**

**Lemma 4 (projection).** Let $`W`$ be a linear subspace that contains $`x_0,\dots,x_s`$, and let $`U_j`$ be the orthogonal projection of $`V_j`$ to $`W`$. Then $`W`$ is nondegenerate with signature $`(1,\dim W-1)`$, the $`U_j`$ are timelike and forward, $`\langle x_i,U_j\rangle=\langle x_i,V_j\rangle`$, and

```math
\prod_{j\le l}\langle V_j,V_l\rangle\ \le\ \prod_{j\le l}\langle U_j,U_l\rangle .
```

*Proof.* Since $`\langle x_0,x_1\rangle>0`$ and both vectors are null, $`x_0+x_1`$ is timelike. So $`W`$ is nondegenerate of the stated signature and $`W^\perp`$ is negative definite. Write $`V_j=U_j+Z_j`$ with $`Z_j\in W^\perp`$, and let $`Z\cdot Z'=-\langle Z,Z'\rangle`$, a positive definite product on $`W^\perp`$. Then $`\langle U_j,U_j\rangle=\langle V_j,V_j\rangle+Z_j\cdot Z_j>0`$, and $`U_j`$ is forward because $`\langle x_0,U_j\rangle=\langle x_0,V_j\rangle>0`$.

Put $`\rho_j=\langle U_j,U_j\rangle^{1/2}`$, $`\beta_j=Z_j/\rho_j`$ and $`\kappa_{jl}=\rho_j\rho_l/\langle U_j,U_l\rangle`$, so $`\kappa_{jj}=1`$. Then

```math
\frac{\langle V_j,V_l\rangle}{\langle U_j,U_l\rangle}=1-\kappa_{jl}\,\beta_j\cdot\beta_l ,
```

and these numbers are positive. By $`1-t\le e^{-t}`$,

```math
\prod_{j\le l}\frac{\langle V_j,V_l\rangle}{\langle U_j,U_l\rangle}\le\exp\Big(-\tfrac12\sum_j|\beta_j|^2-\tfrac12\sum_{j,l}\kappa_{jl}\,\beta_j\cdot\beta_l\Big).
```

The matrix $`\kappa`$ is positive semidefinite. Indeed, write $`U_j/\rho_j=(w_j,y_j)`$ in orthonormal coordinates of $`W`$, with $`w_j>|y_j|`$. Then

```math
\kappa_{jl}=\frac1{w_jw_l-y_j\cdot y_l}=\frac1{w_jw_l}\sum_{r\ge0}\Big(\frac{y_j\cdot y_l}{w_jw_l}\Big)^r ,
```

a convergent sum of positive semidefinite matrices by Schur's product theorem. By the same theorem $`(\kappa_{jl}\,\beta_j\cdot\beta_l)_{j,l}`$ is positive semidefinite, so the sum of its entries is nonnegative. The exponential is at most $`1`$. ∎

In the half-space coordinates of Section 5 with $`x_0`$ at infinity, $`W`$ corresponds to an affine subspace that contains $`a_1,\dots,a_s`$, and $`V_{b,q}\mapsto U`$ is $`(b,q)\mapsto(\pi(b),q+|b-\pi(b)|^2)`$ with the orthogonal projection $`\pi`$. For $`s=3`$ this is Schubr's reduction, and Lemma 4 answers the question whether it holds for $`s\ge4`$.

Take $`W=\operatorname{span}(x_0,\dots,x_s)`$. It suffices to bound $`R_{u_s}`$ when the $`V_j`$ lie in $`W`$. Here $`\dim W\le s+1`$. The Gram matrix of the $`x_i`$ has rank $`\dim W`$, because $`W`$ is nondegenerate and spanned by them. For $`s\le 3`$ we get $`\dim W\le4`$. In Theorem 2 this is the hypothesis. In both cases we may take all vectors in $`\mathbb R^{1,3}`$.

## 3. Theorem 3 implies Theorem 2

Identify $`\mathbb R^{1,3}`$ with the $`2\times2`$ Hermitian matrices, with $`\langle X,Y\rangle=\tfrac12\{X,Y\}`$, so $`\langle X,X\rangle=\det X`$. The open forward cone is the set of positive definite matrices. Note that $`\{X,Y\}=\{Y,X\}=\operatorname{tr}(X\operatorname{adj}(Y))`$ and that $`\operatorname{adj}`$ preserves $`\{\cdot,\cdot\}`$ and $`\det`$.

A nonzero null vector in the closed forward cone is $`x_i=\psi_i\psi_i^*`$ with $`\psi_i\in\mathbb C^2`$. Let $`M_j=\operatorname{adj}(V_j)`$, which is positive definite. Then

```math
\{x_i,V_j\}=\psi_i^*M_j\psi_i,\qquad \{x_i,x_k\}=|\psi_i\wedge\psi_k|^2,\qquad \{V_j,V_l\}=\{M_j,M_l\},\qquad\langle V_j,V_j\rangle=\det M_j,
```

where $`\psi\wedge\varphi=\psi_1\varphi_2-\psi_2\varphi_1`$. The denominator of $`R_{u_s}`$ has $`s(s+1)`$ factors $`\langle x_i,V_j\rangle`$, and the numerator has $`\binom{s+1}2+\binom s2=s^2`$ factors $`\langle\cdot,\cdot\rangle`$ with distinct indices. The factors $`\tfrac12`$ therefore give

```math
R_{u_s}=2^{s}\cdot\frac{\prod_{i<k}|\psi_i\wedge\psi_k|^2\ \prod_j\det M_j\ \prod_{j<l}\{M_j,M_l\}}{\prod_{i,j}\psi_i^*M_j\psi_i}. \tag{1}
```

Let $`\Psi`$ be the $`(s+1)\times(s+1)`$ matrix with columns $`v(\psi_0),\dots,v(\psi_s)`$. By the homogeneous Vandermonde determinant, $`|\det\Psi|^2=\prod_{i<k}|\psi_i\wedge\psi_k|^2`$. The matrix $`H`$ is positive definite: with $`e_k`$ the sum of the standard basis tensors of $`(\mathbb C^2)^{\otimes s}`$ that contain the second basis vector exactly $`k`$ times, $`\psi^{\otimes s}=\sum_k v(\psi)_ke_k`$, so $`H_{kl}=e_k^*(M_1\otimes\cdots\otimes M_s)e_l`$ (a Hermitian form in $`v(\psi)`$ is determined by its values, since the monomials $`\bar\psi^\alpha\psi^\beta`$ are linearly independent). Hadamard's inequality for $`\Psi^*H\Psi`$ gives

```math
\prod_{i<k}|\psi_i\wedge\psi_k|^2\det H=\det(\Psi^*H\Psi)\le\prod_{i=0}^s v(\psi_i)^*Hv(\psi_i)=\prod_{i,j}\psi_i^*M_j\psi_i .
```

With Theorem 3 the fraction in (1) is at most $`1`$, so $`R_{u_s}\le2^s`$. This proves Theorem 2. ∎

## 4. Proof of Theorem 3

Induction on $`s`$. For $`s=1`$, $`H=M_1`$ and there is equality. Let $`s\ge2`$, fix positive definite $`M_2,\dots,M_s`$, write $`H'=H(M_2,\dots,M_s)`$, a positive definite $`s\times s`$ matrix, and let

```math
p(M)=\det H(M,M_2,\dots,M_s),\qquad M\in\operatorname{Herm}(2)\cong\mathbb R^4 .
```

$`H`$ is linear in $`M`$, so $`p`$ is a real homogeneous polynomial of degree $`s+1`$. It is positive when $`M`$ is positive definite.

**Step 1: $`p(M)=\det(M)\,g(M)`$ with $`g`$ homogeneous of degree $`s-1`$.** Let $`M=\psi\psi^*\neq0`$ and choose $`\varphi\ne0`$ with $`\psi^*\varphi=0`$. Then $`v(\varphi)^*Hv(\varphi)=0`$. As a limit of positive definite matrices $`H`$ is positive semidefinite, so $`Hv(\varphi)=0`$ and $`p(M)=0`$. By homogeneity $`p`$ vanishes on the whole cone $`\det M=0`$ in $`\mathbb R^4`$. The quadratic form $`\det`$ is irreducible and indefinite of signature $`(1,3)`$, so its real zeros are Zariski dense in its complex zero set, and $`\det`$ divides $`p`$.

**Step 2: for all $`\psi`$,**

```math
g(\psi\psi^*)=\det H'\ \prod_{l=2}^s\{\psi\psi^*,M_l\}. \tag{2}
```

For $`A\in GL_2(\mathbb C)`$ we have $`v(A\psi)=S(A)v(\psi)`$ with $`\det S(A)=(\det A)^{s(s+1)/2}`$. Hence $`H(A^*M_1A,\dots,A^*M_sA)=S(A)^*H(M_1,\dots,M_s)S(A)`$, and the determinant is multiplied by $`|\det A|^{s(s+1)}`$. Replacing all matrices by $`A^*(\cdot)A`$ therefore multiplies $`g`$ by $`|\det A|^{s(s+1)-2}`$. It multiplies $`\det H'\prod_{l\ge2}\{M,M_l\}`$ by $`|\det A|^{s(s-1)+2(s-1)}`$, which is the same factor. Both sides of (2) have degree $`s-1`$ in $`\psi\psi^*`$. So we may take $`\psi\psi^*=E_{11}`$. For $`M=E_{11}+\varepsilon E_{22}`$, using $`\psi_1\cdot\psi_1^{s-1-k}\psi_2^k=v(\psi)_k`$ and $`\psi_2\cdot\psi_1^{s-1-k}\psi_2^k=v(\psi)_{k+1}`$,

```math
H(M,M_2,\dots,M_s)=\begin{pmatrix}H'&0\\0&0\end{pmatrix}+\varepsilon\begin{pmatrix}0&0\\0&H'\end{pmatrix},
```

with blocks of sizes $`s,1`$ in the first matrix and $`1,s`$ in the second. The determinant is $`\varepsilon\,\det H'\cdot H'_{s-1,s-1}+O(\varepsilon^2)`$, and $`\det M=\varepsilon`$, so $`g(E_{11})=\det H'\cdot H'_{s-1,s-1}`$. The last diagonal entry of $`H'`$ is the coefficient of $`|\psi_2|^{2(s-1)}`$ in $`\prod_{l\ge2}\psi^*M_l\psi`$, which is $`\prod_{l\ge2}(M_l)_{22}=\prod_{l\ge2}\{E_{11},M_l\}`$.

**Step 3: for all positive definite $`M`$,**

```math
g(M)\ \ge\ \det H'\ \prod_{l=2}^s\{M,M_l\}. \tag{3}
```

By the equivariance in Step 2, with $`A^*MA=I`$, we may assume $`M=I`$. Let $`m=s-1\ge1`$.

*A determinantal formula.* For Hermitian $`N`$, the polynomial $`t\mapsto p(tI+N)=\det(tH(I,M_2,\dots)+H(N,M_2,\dots))`$ has only real zeros, since $`H(I,M_2,\dots)`$ is positive definite. So its factor $`g(tI+N)`$ has only real zeros, and $`g(I)=p(I)>0`$. Thus $`g`$ is hyperbolic with respect to $`I`$. Let $`\sigma_x=\begin{pmatrix}0&1\\1&0\end{pmatrix}`$ and $`\sigma_z=\begin{pmatrix}1&0\\0&-1\end{pmatrix}`$. By the theorem of Helton and Vinnikov, in the homogeneous form of Lewis, Parrilo and Ramana (the Lax conjecture), a hyperbolic polynomial in three variables is a definite determinant: there are real symmetric $`m\times m`$ matrices $`A,B`$ with

```math
g(tI+x\sigma_x+y\sigma_z)=g(I)\det(tI+xA+yB).
```

*The circle of null directions.* Let $`E_\theta=\cos\theta\,\sigma_x+\sin\theta\,\sigma_z`$, with eigenvalues $`\pm1`$, and $`Q_\theta=I+\cos\theta\,A+\sin\theta\,B`$. For $`0\le r<1`$ the matrix $`I+rE_\theta`$ is positive definite, so $`p`$, $`\det`$ and therefore $`g`$ are positive there. The matrix $`I+E_\theta`$ has eigenvalues $`2,0`$, so it is $`\psi\psi^*`$ for some $`\psi\neq0`$, and by (2)

```math
g(I)\det Q_\theta=g(I+E_\theta)=\det H'\prod_{l=2}^s\{I+E_\theta,M_l\}>0. \tag{4}
```

So $`\det(I+r(\cos\theta A+\sin\theta B))\ne0`$ for $`0\le r\le1`$, and $`Q_\theta`$ is positive definite.

*Factorization.* With $`\zeta=e^{i\theta}`$, $`Q_\theta`$ is a matrix trigonometric polynomial of degree at most $`1`$, positive definite on the unit circle. By the matrix Fejér–Riesz theorem (Rosenblatt; Rosenblum) there are complex $`m\times m`$ matrices $`X,Y`$ with

```math
Q_\theta=(X+\zeta Y)^*(X+\zeta Y)\quad(|\zeta|=1),\qquad X+\zeta Y\ \text{invertible for }|\zeta|\le1 .
```

Comparing constant terms, $`X^*X+Y^*Y=I`$. Put $`T=YX^{-1}`$, so $`X+\zeta Y=(I+\zeta T)X`$, and all eigenvalues of $`T`$ have modulus less than $`1`$. For the scalar factors, $`\operatorname{adj}(I+E_\theta)=I-E_\theta`$, so $`\{I+E_\theta,M_l\}=\operatorname{tr}M_l-\operatorname{tr}(E_\theta M_l)`$ is a positive trigonometric polynomial of degree at most $`1`$ with constant term $`\operatorname{tr}M_l=\{I,M_l\}`$. By the scalar Fejér–Riesz theorem

```math
\{I+E_\theta,M_l\}=\alpha_l|1+\lambda_l\zeta|^2,\qquad\alpha_l>0,\ |\lambda_l|<1,\qquad \{I,M_l\}=\alpha_l(1+|\lambda_l|^2).
```

Now (4) reads $`g(I)|\det X|^2\,|\det(I+\zeta T)|^2=\det H'\prod_l\alpha_l\,\prod_l|1+\lambda_l\zeta|^2`$ on $`|\zeta|=1`$. The polynomials $`\det(I+\zeta T)`$ and $`\prod_l(1+\lambda_l\zeta)`$ have no zeros in the closed unit disc and equal $`1`$ at $`\zeta=0`$. Their quotient is holomorphic without zeros there and has constant modulus on the circle, so it is constant, equal to $`1`$. Hence the $`\lambda_l`$ are the $`m`$ eigenvalues of $`T`$ with multiplicity, and

```math
g(I)\,|\det X|^2=\det H'\prod_{l=2}^s\alpha_l. \tag{5}
```

*Conclusion.* For every $`m\times m`$ matrix $`T`$ with eigenvalues $`\lambda_l`$,

```math
\det(I+T^*T)\ \ge\ \prod_l(1+|\lambda_l|^2). \tag{6}
```

By Schur's theorem we may take $`T`$ upper triangular. By Cauchy–Binet $`\det(I+T^*T)`$ is the sum of $`|\det T_{K,L}|^2`$ over all pairs of index sets with $`|K|=|L|`$, and the terms with $`K=L`$ already sum to $`\sum_K\prod_{k\in K}|\lambda_k|^2=\prod_l(1+|\lambda_l|^2)`$. Therefore

```math
1=\det(X^*X+Y^*Y)=|\det X|^2\det(I+T^*T)\ge|\det X|^2\prod_l(1+|\lambda_l|^2),
```

and with (5) $`g(I)\ge\det H'\prod_l\alpha_l(1+|\lambda_l|^2)=\det H'\prod_l\{I,M_l\}`$. This is (3).

**End of the induction.** By Step 1 and (3), $`\det H=\det M_1\cdot g(M_1)\ge\det M_1\prod_{l\ge2}\{M_1,M_l\}\,\det H'`$, and the induction hypothesis bounds $`\det H'`$. ∎

**The case $`s=3`$ without outside theorems.** Theorem 1 only needs Theorem 3 for $`s\le3`$. There Step 3, and with it the theorems of Helton–Vinnikov and Fejér–Riesz, can be replaced by an identity.

**Proposition 5.** For all $`2\times2`$ Hermitian matrices,

```math
\det H(M_1,M_2)=\det M_1\det M_2\,\{M_1,M_2\},
```

```math
\det H(M_1,M_2,M_3)=\delta\,\big(\{M_1,M_2\}\{M_1,M_3\}\{M_2,M_3\}+\delta\big),\qquad\delta=\det M_1\det M_2\det M_3 .
```

*Proof.* For $`s=2`$, $`g`$ is a linear form that agrees with $`\det M_2\,\{M,M_2\}`$ on all null $`M`$ by (2). Null matrices span $`\operatorname{Herm}(2)`$, so the two are equal. This holds for positive definite $`M_2`$ and hence, both sides being polynomials, for all $`M_2`$.

For $`s=3`$, $`\det H`$ is symmetric in the $`M_j`$ and by Step 1 divisible by each $`\det M_j`$ as a polynomial in the entries of all three matrices. (It vanishes when $`M_1`$ is real null and $`M_2,M_3`$ are positive definite. These points are Zariski dense in the irreducible variety $`\det M_1=0`$ in the space of triples.) The three determinants are pairwise coprime, so $`\det H=\delta\,q`$ for a polynomial $`q`$ of degree $`2`$ in each $`M_j`$. If $`M_1`$ is null, (2) and the case $`s=2`$ give $`q=\{M_1,M_2\}\{M_1,M_3\}\{M_2,M_3\}`$. So $`\det M_1`$ divides $`q-\{M_1,M_2\}\{M_1,M_3\}\{M_2,M_3\}`$, and by symmetry so do $`\det M_2`$ and $`\det M_3`$. By degree the difference is $`\gamma\delta`$ with a constant $`\gamma`$. For $`M_1=M_2=M_3=I`$ we have $`\prod\psi^*M_j\psi=(|\psi_1|^2+|\psi_2|^2)^3`$, so $`H=\operatorname{diag}(1,3,3,1)`$, $`\det H=9`$, $`\{I,I\}=2`$ and $`9=8+\gamma`$. ∎

In particular the bound $`R_{u_3}(P)<8`$ is strict for positive Lorentzian $`P`$, and the supremum is not attained: with $`B=\{M_1,M_2\}\{M_1,M_3\}\{M_2,M_3\}`$ for the projected points, (1) and Hadamard's inequality give $`R_{u_3}(P)\le 8B/(B+\delta)`$.

## 5. The lower bound

The bound $`C(u_s)\ge2^s`$ is Tang and Wang's (4.4). Here is a proof in the Euclidean coordinates of their Proposition 4.3. For $`b\in\mathbb R^d`$ and $`q\ge0`$ put

```math
V_{b,q}=\Big(\tfrac{1+|b|^2+q}2,\ b,\ \tfrac{|b|^2+q-1}2\Big)\in\mathbb R^{1,d+1},\qquad x_a=V_{a,0},\qquad x_\infty=(1,0,1).
```

These are forward vectors with $`\langle V_{b,q},V_{b,q}\rangle=q`$ and $`\langle x_\infty,V_{b,q}\rangle=1`$, and

```math
\langle x_a,x_{a'}\rangle=\tfrac12|a-a'|^2,\quad \langle x_a,V_{b,q}\rangle=\tfrac12(|a-b|^2+q),\quad\langle V_{b,q},V_{b',q'}\rangle=\tfrac12(|b-b'|^2+q+q').
```

Take distinct points $`a_0,a_1,\dots,a_s`$, and put $`b_j=a_j`$ and $`q_j=q`$ for $`j\ge1`$. The factors $`q^s`$ cancel. Let $`q\to0`$, and then $`a_0\to\infty`$. As in (1), $`R_{u_s}`$ is $`2^s`$ times

```math
\frac{\prod_jq_j\prod_{0\le i<k\le s}|a_i-a_k|^2\prod_{j<l}(|b_j-b_l|^2+q_j+q_l)}{\prod_{i=0}^s\prod_{j=1}^s(|a_i-b_j|^2+q_j)}\ \longrightarrow\ 1 .
```

Adding to each $`x_i`$ a small forward timelike vector gives matrices with positive entries whose ratio is as close to $`2^s`$ as we like. So $`C(u_s)\ge2^s`$, and Theorem 1 follows. ∎

## 6. What is missing for the full conjecture

By Lemma 4 the conjecture for negative mass $`s`$ is a statement about $`\mathbb R^{1,s}`$, and the open part is $`s\ge4`$ with null vectors $`x_0,\dots,x_s`$ spanning at least five dimensions. In the coordinates of Section 5 with $`a_0\to\infty`$ it follows from this inequality.

**Question.** Let $`a_1,\dots,a_s,b_1,\dots,b_s\in\mathbb R^d`$ and $`q_1,\dots,q_s>0`$. Is

```math
\det\Big(\prod_{j=1}^s\big((a_i-b_j)\cdot(a_k-b_j)+q_j\big)\Big)_{i,k=1}^s\ \ge\ \prod_jq_j\prod_{j<l}(|b_j-b_l|^2+q_j+q_l)\prod_{i<k}|a_i-a_k|^2\ ?
```

The matrix is positive semidefinite by Schur's product theorem and its diagonal entries are $`\prod_j(|a_i-b_j|^2+q_j)`$. A positive answer and Hadamard's inequality give the conjecture. We found no violation in numerical searches with $`s\le5`$, $`d\le4`$, which is evidence and not a proof.

The argument of Sections 3 and 4 does not extend directly. It uses that $`\prod_{i<k}\langle x_i,x_k\rangle`$ is the squared modulus of a determinant, which holds in $`\mathbb R^{1,3}`$ because null vectors are $`\psi\psi^*`$ with $`\psi\in\mathbb C^2`$. In higher dimensions the matrix in the Question need not be singular when one $`V_j`$ becomes null, so Step 1 fails.

**The equal-height case.** If all $`q_j`$ are equal, the conjectured bound holds for every $`s`$ and $`d`$. This is a theorem of [Stone](https://github.com/blakestone-x/math/tree/e0bf97efcc8cfc81db4b9085628145a8b0a39471/Algebra/Tang-Wang-Lorentzian-Hypermetric-Equal-Height-Spread-20261224) (24 December 2026), proved by a trace inequality for the Gaussian kernels $`e^{-t|x-y|^2/2}`$ integrated over $`t`$. The same integral cannot give the general case term by term. For $`a_{1,2}=\mp1`$, $`b_1=b_2=0`$, $`q=(1,12)`$ and $`e^{-t}=\tfrac34`$ the integrand has the wrong sign, although the normalized ratio $`2^{-s}R_{u_s}`$ is $`12/13`$.

## References

- J. W. Helton, V. Vinnikov, *Linear matrix inequality representation of sets*, Comm. Pure Appl. Math. 60 (2007), 654–674.
- A. S. Lewis, P. A. Parrilo, M. V. Ramana, *The Lax conjecture is true*, Proc. Amer. Math. Soc. 133 (2005), 2495–2499.
- M. Rosenblatt, *A multi-dimensional prediction problem*, Ark. Mat. 3 (1958), 407–424.
- M. Rosenblum, *Vectorial Toeplitz operators and the Fejér–Riesz theorem*, J. Math. Anal. Appl. 23 (1968), 139–147.
