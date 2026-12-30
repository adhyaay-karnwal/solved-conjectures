import Mathlib

/-! The inequality in the plane: three ideal points, a fourth one at infinity, and three interior
points of hyperbolic 3-space. The proof is Hadamard's inequality and a determinant identity. -/

namespace HypermetricLorentzian

open Matrix Finset
open scoped ComplexOrder

/-- The matrix of the form `∏ j, (n j + x j * a + y j * a' + a' * a)` in the monomials
`a' ^ k * a ^ l`. -/
def coeffMatrix (n₁ n₂ n₃ x₁ x₂ x₃ y₁ y₂ y₃ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![n₁*n₂*n₃, n₁*n₂*x₃ + n₁*x₂*n₃ + x₁*n₂*n₃, n₁*x₂*x₃ + x₁*n₂*x₃ + x₁*x₂*n₃, x₁*x₂*x₃;
    n₁*n₂*y₃ + n₁*y₂*n₃ + y₁*n₂*n₃,
      n₂*n₃ + n₁*n₃ + n₁*n₂ + y₁*x₂*n₃ + y₁*x₃*n₂ + y₂*x₁*n₃ + y₂*x₃*n₁ + y₃*x₁*n₂ + y₃*x₂*n₁,
      x₂*n₃ + x₃*n₂ + x₁*n₃ + x₃*n₁ + x₁*n₂ + x₂*n₁ + y₁*x₂*x₃ + y₂*x₁*x₃ + y₃*x₁*x₂,
      x₂*x₃ + x₁*x₃ + x₁*x₂;
    n₁*y₂*y₃ + y₁*n₂*y₃ + y₁*y₂*n₃,
      y₂*n₃ + y₃*n₂ + y₁*n₃ + y₃*n₁ + y₁*n₂ + y₂*n₁ + x₁*y₂*y₃ + x₂*y₁*y₃ + x₃*y₁*y₂,
      n₁ + n₂ + n₃ + y₁*x₂ + y₁*x₃ + y₂*x₁ + y₂*x₃ + y₃*x₁ + y₃*x₂, x₁ + x₂ + x₃;
    y₁*y₂*y₃, y₂*y₃ + y₁*y₃ + y₁*y₂, y₁ + y₂ + y₃, 1]

set_option maxHeartbeats 4000000 in
/-- Proposition 5 for matrices with lower right entry `1`. -/
theorem det_coeffMatrix (n₁ n₂ n₃ x₁ x₂ x₃ y₁ y₂ y₃ : ℂ) :
    (coeffMatrix n₁ n₂ n₃ x₁ x₂ x₃ y₁ y₂ y₃).det =
      ((n₁ - x₁*y₁) * (n₂ - x₂*y₂) * (n₃ - x₃*y₃)) *
        ((n₁ + n₂ - x₁*y₂ - x₂*y₁) * (n₁ + n₃ - x₁*y₃ - x₃*y₁) * (n₂ + n₃ - x₂*y₃ - x₃*y₂) +
          (n₁ - x₁*y₁) * (n₂ - x₂*y₂) * (n₃ - x₃*y₃)) := by
  simp only [coeffMatrix, det_succ_row_zero, Fin.sum_univ_succ, submatrix, Fin.succAbove]
  simp
  ring

/-- Hadamard's inequality for positive semidefinite `4 × 4` matrices with positive diagonal. -/
theorem det_le_diag {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.PosSemidef)
    (hd : ∀ i, 0 < (A i i).re) : A.det.re ≤ ∏ i, (A i i).re := by
  set c : Fin 4 → ℝ := fun i => (√(A i i).re)⁻¹ with hc
  have hc2 : ∀ i, c i * c i * (A i i).re = 1 := fun i => by
    have h := Real.mul_self_sqrt (hd i).le
    have h0 : √(A i i).re ≠ 0 := (Real.sqrt_pos.2 (hd i)).ne'
    simp only [hc]
    field_simp
    nlinarith
  set d : Matrix (Fin 4) (Fin 4) ℂ := diagonal fun i => (c i : ℂ) with hddef
  have hdH : dᴴ = d := by
    ext i j
    by_cases h : i = j
    · subst h; simp [hddef]
    · simp [hddef, h, Ne.symm h]
  have hB : (d * A * d).PosSemidef := by
    have := hA.conjTranspose_mul_mul_same d
    rwa [hdH] at this
  have him : ∀ i, (A i i).im = 0 := fun i => by
    have := congrArg Complex.im (hA.isHermitian.apply i i)
    simp at this; linarith
  have htr : ∑ i, hB.isHermitian.eigenvalues i = 4 := by
    have h := congrArg Complex.re hB.isHermitian.trace_eq_sum_eigenvalues
    have h2 : (d * A * d).trace.re = 4 := by
      simp only [trace, Matrix.diag, hddef, mul_diagonal, diagonal_mul, Complex.re_sum]
      rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ))]
      · simp
      · intro i _
        simp [him i]
        linarith [hc2 i]
    rw [h2] at h
    simpa using h.symm
  have hdet : (d * A * d).det.re = ∏ i, hB.isHermitian.eigenvalues i := by
    rw [hB.isHermitian.det_eq_prod_eigenvalues]
    norm_cast
  have hnn := hB.eigenvalues_nonneg
  have hle : ∏ i, hB.isHermitian.eigenvalues i ≤ 1 := by
    generalize hB.isHermitian.eigenvalues = e at *
    simp only [Fin.prod_univ_four, Fin.sum_univ_four] at *
    have h1 : e 0 * e 1 ≤ ((e 0 + e 1) / 2) ^ 2 := by nlinarith [sq_nonneg (e 0 - e 1)]
    have h2 : e 2 * e 3 ≤ ((e 2 + e 3) / 2) ^ 2 := by nlinarith [sq_nonneg (e 2 - e 3)]
    have h3 : ((e 0 + e 1) / 2) * ((e 2 + e 3) / 2) ≤ 1 := by
      nlinarith [sq_nonneg (e 0 + e 1 - e 2 - e 3)]
    have h4 : 0 ≤ ((e 0 + e 1) / 2) * ((e 2 + e 3) / 2) := by
      have := hnn 0; have := hnn 1; have := hnn 2; have := hnn 3; positivity
    calc e 0 * e 1 * e 2 * e 3 = (e 0 * e 1) * (e 2 * e 3) := by ring
      _ ≤ ((e 0 + e 1) / 2) ^ 2 * ((e 2 + e 3) / 2) ^ 2 :=
        mul_le_mul h1 h2 (mul_nonneg (hnn 2) (hnn 3)) (sq_nonneg _)
      _ = (((e 0 + e 1) / 2) * ((e 2 + e 3) / 2)) ^ 2 := by ring
      _ ≤ 1 := pow_le_one₀ h4 h3
  rw [← hdet, det_mul, det_mul, hddef, det_diagonal] at hle
  have hP : (∏ i, (c i : ℂ)) = ((∏ i, c i : ℝ) : ℂ) := by push_cast; rfl
  rw [hP, mul_comm, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul] at hle
  have hone : (∏ i, c i) * (∏ i, c i) * ∏ i, (A i i).re = 1 := by
    rw [← prod_mul_distrib, ← prod_mul_distrib, prod_congr rfl fun i _ => hc2 i]; simp
  have hpos : 0 < ∏ i, (A i i).re := prod_pos fun i _ => hd i
  have hcp : 0 < (∏ i, c i) * (∏ i, c i) := by
    by_contra h
    push Not at h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h hpos.le]
  nlinarith

/-- The kernel of one interior point `(b, q)` on three finite ideal points and the one at
infinity. -/
def kernelMatrix (a : Fin 3 → ℂ) (b : ℂ) (q : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let f : Fin 4 → ℂ := ![a 0 - b, a 1 - b, a 2 - b, 1]
  let g : Fin 4 → ℂ := ![1, 1, 1, 0]
  vecMulVec (star f) f + (q : ℂ) • vecMulVec (star g) g

theorem kernelMatrix_posSemidef (a : Fin 3 → ℂ) (b : ℂ) {q : ℝ} (hq : 0 < q) :
    (kernelMatrix a b q).PosSemidef := by
  refine (posSemidef_vecMulVec_star_self _).add ((posSemidef_vecMulVec_star_self _).smul ?_)
  exact_mod_cast hq.le

/-- The monomials `1, a, a ^ 2, a ^ 3` at the four ideal points. -/
def monomials (a : Fin 3 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 1, 1, 0; a 0, a 1, a 2, 0; a 0 ^ 2, a 1 ^ 2, a 2 ^ 2, 0; a 0 ^ 3, a 1 ^ 3, a 2 ^ 3, 1]

theorem det_monomials (a : Fin 3 → ℂ) :
    (monomials a).det = (a 1 - a 0) * (a 2 - a 0) * (a 2 - a 1) := by
  simp only [monomials, det_succ_row_zero, Fin.sum_univ_succ, submatrix, Fin.succAbove]
  simp
  ring

/-- The interior point as an entry of a `2 × 2` matrix with lower right entry `1`. -/
def nn (b : ℂ) (q : ℝ) : ℂ := star b * b + q

set_option maxHeartbeats 4000000 in
theorem hadamard_eq (a b : Fin 3 → ℂ) (q : Fin 3 → ℝ) :
    kernelMatrix a (b 0) (q 0) ⊙ kernelMatrix a (b 1) (q 1) ⊙ kernelMatrix a (b 2) (q 2) =
      (monomials a)ᴴ * coeffMatrix (nn (b 0) (q 0)) (nn (b 1) (q 1)) (nn (b 2) (q 2))
        (-star (b 0)) (-star (b 1)) (-star (b 2)) (-b 0) (-b 1) (-b 2) * monomials a := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [kernelMatrix, monomials, coeffMatrix, nn, mul_apply, Fin.sum_univ_succ,
      conjTranspose_apply, hadamard_apply] <;> ring

/-- `|z| ^ 2` for complex `z`. -/
abbrev nsq (z : ℂ) : ℝ := Complex.normSq z

/-- The pairing of two interior points. -/
def pr (b b' : ℂ) (q q' : ℝ) : ℝ := nsq (b - b') + q + q'

theorem star_mul_self_eq (z : ℂ) : star z * z = ((nsq z : ℝ) : ℂ) := by
  rw [mul_comm]; exact Complex.mul_conj z

theorem nn_pair (b b' : ℂ) (q q' : ℝ) :
    nn b q + nn b' q' - -star b * -b' - -star b' * -b = ((pr b b' q q' : ℝ) : ℂ) := by
  have h := star_mul_self_eq (b - b')
  simp only [pr, nn, Complex.ofReal_add, ← h, star_sub]
  ring

theorem nn_self (b : ℂ) (q : ℝ) : nn b q - -star b * -b = (q : ℂ) := by
  simp only [nn]; ring

/-- The inequality in the plane, with the term that makes it strict. -/
theorem planar (a b : Fin 3 → ℂ) (q : Fin 3 → ℝ) (hq : ∀ j, 0 < q j) :
    (nsq (a 1 - a 0) * nsq (a 2 - a 0) * nsq (a 2 - a 1)) *
        ((q 0 * q 1 * q 2) *
          (pr (b 0) (b 1) (q 0) (q 1) * pr (b 0) (b 2) (q 0) (q 2) * pr (b 1) (b 2) (q 1) (q 2) +
            q 0 * q 1 * q 2)) ≤
      ∏ i, ∏ j, (nsq (a i - b j) + q j) := by
  set K := kernelMatrix a (b 0) (q 0) ⊙ kernelMatrix a (b 1) (q 1) ⊙
    kernelMatrix a (b 2) (q 2) with hK
  have hpsd : K.PosSemidef :=
    ((kernelMatrix_posSemidef a _ (hq 0)).hadamard (kernelMatrix_posSemidef a _ (hq 1))).hadamard
      (kernelMatrix_posSemidef a _ (hq 2))
  have hfin : ∀ i : Fin 3, K i.castSucc i.castSucc =
      ((∏ j, (nsq (a i - b j) + q j) : ℝ) : ℂ) := fun i => by
    simp only [Fin.prod_univ_three, Complex.ofReal_mul, Complex.ofReal_add, ← star_mul_self_eq]
    fin_cases i <;> simp [hK, kernelMatrix, hadamard_apply]
  have hlast : K 3 3 = 1 := by simp [hK, kernelMatrix, hadamard_apply]
  have hpos : ∀ i j, 0 < nsq (a i - b j) + q j := fun i j =>
    add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (hq j)
  have hd : ∀ i, 0 < (K i i).re := by
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · change 0 < (K 3 3).re; rw [hlast]; simp
    · rw [hfin, Complex.ofReal_re]; exact prod_pos fun j _ => hpos i j
  have h := det_le_diag hpsd hd
  rw [Fin.prod_univ_castSucc] at h
  change _ ≤ _ * (K 3 3).re at h
  simp only [hfin, Complex.ofReal_re, hlast, Complex.one_re, mul_one] at h
  refine le_of_eq_of_le ?_ h
  rw [hK, hadamard_eq, det_mul, det_mul, det_conjTranspose, det_coeffMatrix, det_monomials]
  simp only [nn_pair, nn_self]
  have key : ∀ z w : ℂ, star z * w * z = ((nsq z : ℝ) : ℂ) * w := fun z w => by
    rw [← star_mul_self_eq]; ring
  rw [key]
  simp only [nsq, map_mul]
  norm_cast

end HypermetricLorentzian
