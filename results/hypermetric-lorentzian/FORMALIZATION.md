# Lean formalization

Lean 4.35.0 with Mathlib v4.35.0. **Theorem 1 is proved in full**, from the definition of the ratio and of positive Lorentzian matrices. Of Theorems 2 and 3 and Lemma 4, Lean contains only the ingredients that Theorem 1 needs, in half-space coordinates and for $`s\le3`$. No published theorem is assumed, there is no `sorry` and no added axiom. The main theorems use only `propext`, `Classical.choice` and `Quot.sound`; [ProofAudit.lean](../../lean/ProofAudit.lean) prints this and CI checks it.

All names are in the namespace `HypermetricLorentzian`, all files in [lean/Conjectures/HypermetricLorentzian](../../lean/Conjectures/HypermetricLorentzian/).

| Written proof | Lean | File |
| --- | --- | --- |
| Definitions of $`R_h`$, $`d(h)`$, negative mass | `ratio`, `degree`, `negMass`, `PosLorentzian` | [Defs.lean](../../lean/Conjectures/HypermetricLorentzian/Defs.lean) |
| Reduction to unit weights, $`d(h)\ge s`$ | `exists_lists`, `two_log_ratio`, `le_degree` | [Weights.lean](../../lean/Conjectures/HypermetricLorentzian/Weights.lean) |
| Gram vectors, in half-space coordinates | `form_nonpos`, `exists_points`, `exists_config` | [Kernel.lean](../../lean/Conjectures/HypermetricLorentzian/Kernel.lean), [Main.lean](../../lean/Conjectures/HypermetricLorentzian/Main.lean) |
| The projection inequality of Lemma 4 that $`s=3`$ needs, for one plane through the ideal points | `exists_plane`, `raise`, `three` | [Space.lean](../../lean/Conjectures/HypermetricLorentzian/Space.lean) |
| Hadamard's inequality for positive semidefinite $`4\times4`$ matrices with positive diagonal | `det_le_diag` | [Planar.lean](../../lean/Conjectures/HypermetricLorentzian/Planar.lean) |
| Proposition 5, $`s=3`$, for $`(M_j)_{22}=1`$ | `det_coeffMatrix` | [Planar.lean](../../lean/Conjectures/HypermetricLorentzian/Planar.lean) |
| The bound for $`s=3`$ in the plane, with one ideal point at infinity | `planar` | [Planar.lean](../../lean/Conjectures/HypermetricLorentzian/Planar.lean) |
| **Theorem 1, upper bound** | `ratio_le_of_negMass_le_three`, `ratio_u₃_lt` | [Main.lean](../../lean/Conjectures/HypermetricLorentzian/Main.lean) |
| **Theorem 1, $`C(u_3)=8`$** | `isLUB_ratio_u₃` | [Sharp.lean](../../lean/Conjectures/HypermetricLorentzian/Sharp.lean) |

## The statements

```lean
def PosLorentzian (P : Matrix n n ℝ) : Prop :=
  (∀ i j, 0 < P i j) ∧ ∃ hP : P.IsHermitian, #{i | 0 < hP.eigenvalues i} ≤ 1

noncomputable def ratio [LinearOrder n] (h : n → ℤ) (P : Matrix n n ℝ) : ℝ :=
  (∏ i, P i i ^ (h i * (h i - 1) / 2)) * ∏ i, ∏ j with i < j, P i j ^ (h i * h j)

noncomputable def degree (h : n → ℤ) : ℝ := ((∑ i, h i ^ 2 - 1 : ℤ) : ℝ) / 2

def negMass (h : n → ℤ) : ℕ := ∑ i, (-h i).toNat

theorem ratio_le_of_negMass_le_three [LinearOrder n] (h : n → ℤ) (h1 : ∑ i, h i = 1)
    (h3 : negMass h ≤ 3) (P : Matrix n n ℝ) (hP : PosLorentzian P) :
    ratio h P ≤ 2 ^ negMass h ∧ ratio h P ≤ (2 : ℝ) ^ degree h

def u₃ : Fin 7 → ℤ := ![1, 1, 1, 1, -1, -1, -1]

theorem ratio_u₃_lt (P : Matrix (Fin 7) (Fin 7) ℝ) (hP : PosLorentzian P) : ratio u₃ P < 8

theorem isLUB_ratio_u₃ :
    IsLUB {r | ∃ P : Matrix (Fin 7) (Fin 7) ℝ, PosLorentzian P ∧ r = ratio u₃ P} 8
```

- `n` is any finite linearly ordered type. The order only selects one of $`p_{ij},p_{ji}`$ in the product.
- `h i * (h i - 1) / 2` is integer division, and the product is even, so it is exact.
- Eigenvalues are counted with multiplicity, as in `Matrix.IsHermitian.eigenvalues`. "At most one" positive eigenvalue is "exactly one" here, because the entries are positive and the index type is not empty when $`\sum h_i=1`$.
- `degree` is real-valued and the exponent of `2` is real, so no parity is hidden in the statement.

## Differences from the written proof

- Lean works in half-space coordinates from the start: the positive index $`0`$ is sent to infinity, and the other vectors become points of a Euclidean space with heights. The points come from the positive semidefinite matrix $`p_{i0}+p_{0j}-p_{00}-p_{ij}`$, after scaling, without a full Gram factorization in $`\mathbb R^{1,m}`$.
- The reduction to unit weights uses signed lists of indices and logarithms, not the repeated matrix.
- Positivity in the determinant argument comes from Schur's product theorem for three kernel matrices, not from the compression of a tensor product.
- The projection inequality is proved for $`s=3`$ pair by pair, as Schubr does, and not through the matrix $`\kappa`$.
- The case $`s=2`$ is obtained from $`s=3`$ by a limit, and $`s=1`$ directly.
- The lower bound uses the family `fam ε` of $`7\times7`$ matrices with polynomial entries. The positive indices sit at $`1/\varepsilon,1,2,3`$ on a line with $`q=\varepsilon^2`$, the negative ones at $`1,2,3`$ with $`q=\varepsilon`$. If $`G`$ is their Gram matrix in Section 5, then `fam ε` is $`2DGD`$ with $`D=\operatorname{diag}(\varepsilon^2,1,\dots,1)`$. So both limits of Section 5 and the perturbation to positive diagonal entries are taken together.

## Not formalized

Theorem 3 for general $`s`$ uses the Helton–Vinnikov theorem on hyperbolic polynomials in three variables and the matrix Fejér–Riesz theorem. We found neither in Mathlib. Lemma 4 and Theorem 2 for general $`s`$ are not formalized either.

## Build

```bash
cd lean
lake exe cache get
lake build
lake env lean ProofAudit.lean
```
