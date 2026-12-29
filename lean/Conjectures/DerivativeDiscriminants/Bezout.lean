import Conjectures.DerivativeDiscriminants.Gram

/-!
# From a sum of squares for the Bezoutian to one for the Hermite matrix

For a monic polynomial `f` of degree `m` with roots `θ`, the coefficient matrix of
`(f(s) f'(t) - f'(s) f(t)) / (s - t)` equals `U H U`, where `H i j = ∑ θ ^ (i + j)` is the Hermite
matrix and `U i j = f.coeff (i + j + 1)`. The matrix `U` is invertible over the coefficient ring.
-/

open Finset Matrix Polynomial

namespace DerivativeDiscriminants

variable {R : Type*} [CommRing R]

/-- The change of basis from monomials to the Horner polynomials of `f`. -/
def horner (f : R[X]) (m : ℕ) : Matrix (Fin m) (Fin m) R := of fun i j => f.coeff (i + j + 1)

lemma horner_transpose (f : R[X]) (m : ℕ) : (horner f m)ᵀ = horner f m := by
  ext i j; simp [horner, add_comm]

lemma isUnit_horner {f : R[X]} {m : ℕ} (hf : f.Monic) (hm : f.natDegree = m) :
    IsUnit (horner f m) := by
  rw [← Matrix.isUnit_submatrix_equiv Fin.revPerm (Equiv.refl _), Matrix.isUnit_iff_isUnit_det,
    det_of_isLowerTriangular]
  · have : ∀ i : Fin m, (horner f m).submatrix Fin.revPerm (Equiv.refl _) i i = 1 := by
      intro i
      have : m - (i + 1) + i + 1 = f.natDegree := by omega
      simp only [horner, submatrix_apply, Fin.revPerm_apply, Equiv.refl_apply, of_apply,
        Fin.val_rev, this]
      exact hf
    rw [prod_congr rfl fun i _ => this i]; simp
  · intro i j hij
    have hij' : (i : ℕ) < j := by simpa using hij
    simp only [horner, submatrix_apply, Fin.revPerm_apply, Equiv.refl_apply, of_apply, Fin.val_rev]
    exact coeff_eq_zero_of_natDegree_lt (by omega)

lemma coeff_prod_erase [IsDomain R] {m : ℕ} (θ : Fin m → R) (l : Fin m) (j : ℕ) :
    (∏ i ∈ univ.erase l, (X - C (θ i))).coeff j =
      ∑ i : Fin m, (∏ i, (X - C (θ i))).coeff (j + i + 1) * θ l ^ (i : ℕ) := by
  set f := ∏ i, (X - C (θ i)) with hf
  have hdeg : f.natDegree = m := by
    rw [hf, natDegree_prod_of_monic _ _ fun l _ => monic_X_sub_C _]; simp
  have h1 : f = (X - C (θ l)) * ∏ i ∈ univ.erase l, (X - C (θ i)) :=
    (mul_prod_erase univ (fun i => X - C (θ i)) (mem_univ l)).symm
  have h2 : ∏ i ∈ univ.erase l, (X - C (θ i)) = f /ₘ (X - C (θ l)) := by
    rw [h1, mul_divByMonic_cancel_left _ (monic_X_sub_C _)]
  rw [h2, coeff_divByMonic_X_sub_C, hdeg,
    Fin.sum_univ_eq_sum_range (fun i => f.coeff (j + i + 1) * θ l ^ i) m]
  have h3 : ∀ i ∈ range m, i ∉ (range (m - j)) → f.coeff (j + i + 1) * θ l ^ i = 0 := by
    intro i _ hi
    rw [coeff_eq_zero_of_natDegree_lt (by simp only [mem_range] at hi; omega), zero_mul]
  rw [← sum_subset (range_subset_range.2 (Nat.sub_le m j)) h3]
  refine sum_bij' (fun i _ => i - (j + 1)) (fun i _ => j + i + 1) ?_ ?_ ?_ ?_ ?_
  · intro i hi; simp only [mem_Icc, mem_range] at hi ⊢; omega
  · intro i hi; simp only [mem_Icc, mem_range] at hi ⊢; omega
  · intro i hi; simp only [mem_Icc] at hi; omega
  · intro i _; omega
  · intro i hi
    simp only [mem_Icc] at hi
    rw [mul_comm, show j + (i - (j + 1)) + 1 = i by omega]

/-- The Bezoutian of a split polynomial, in two variables `s = C X` and `t = X`. -/
lemma bezout_split [IsDomain R] {m : ℕ} (θ : Fin m → R) :
    let f := ∏ i, (X - C (θ i))
    C f * f.derivative.map C - C f.derivative * f.map C =
      (C X - X) * ∑ l, C (∏ i ∈ univ.erase l, (X - C (θ i))) *
        (∏ i ∈ univ.erase l, (X - C (θ i))).map (C : R →+* R[X]) := by
  intro f
  have hd : f.derivative = ∑ l, ∏ i ∈ univ.erase l, (X - C (θ i)) := by
    simp only [f, derivative_prod_finset, derivative_X_sub_C, mul_one]
  have hl : ∀ l, f = (X - C (θ l)) * ∏ i ∈ univ.erase l, (X - C (θ i)) := fun l =>
    (mul_prod_erase univ (fun i => X - C (θ i)) (mem_univ l)).symm
  rw [hd, Polynomial.map_sum, map_sum, mul_sum, sum_mul, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  generalize hg : ∏ i ∈ univ.erase l, (X - C (θ i)) = g
  rw [hl l, hg]
  simp only [map_mul, Polynomial.map_mul, map_sub, Polynomial.map_sub, map_X, map_C]
  ring

/-- If the Bezoutian of the monic polynomial `f` with its derivative is a sum of squares
`∑ G J (s) * G J (t)`, then `(Φ U⁻¹)ᵀ (Φ U⁻¹)` is the Hermite matrix of `f`, where `Φ` holds the
coefficients of the `G J`. -/
theorem hermite_of_bezout {κ : Type*} [Fintype κ] {f : R[X]} {m : ℕ} (hf : f.Monic)
    (hm : f.natDegree = m) (G : κ → R[X])
    (h : C f * f.derivative.map C - C f.derivative * f.map C =
      (C X - X) * ∑ J, C (G J) * (G J).map (C : R →+* R[X]))
    {K : Type*} [Field K] (φ : R →+* K) (θ : Fin m → K) (hθ : f.map φ = ∏ l, (X - C (θ l))) :
    let A : Matrix κ (Fin m) R := (of fun J (i : Fin m) => (G J).coeff i) * (horner f m)⁻¹
    (Aᵀ * A).map φ = (vandermonde θ)ᵀ * vandermonde θ := by
  intro A
  set Φ : Matrix κ (Fin m) R := of fun J (i : Fin m) => (G J).coeff i with hΦ
  have hU := (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_horner hf hm)
  have hUi : horner f m * (horner f m)⁻¹ = 1 := mul_nonsing_inv _ hU
  have hUi' : ((horner f m)⁻¹)ᵀ * horner f m = 1 := by
    have := congrArg Matrix.transpose hUi
    rwa [transpose_mul, horner_transpose, transpose_one] at this
  -- compare the two expressions for the Bezoutian over `K`
  have key : ∑ J, C ((G J).map φ) * ((G J).map φ).map (C : K →+* K[X]) =
      ∑ l, C (∏ i ∈ univ.erase l, (X - C (θ i))) *
        (∏ i ∈ univ.erase l, (X - C (θ i))).map (C : K →+* K[X]) := by
    have h1 := congrArg (Polynomial.map (mapRingHom φ)) h
    have hc : ∀ g : R[X], (g.map (C : R →+* R[X])).map (mapRingHom φ) = (g.map φ).map C := by
      intro g; rw [Polynomial.map_map, Polynomial.map_map]; congr 1; ext x; simp
    have hd : f.derivative.map φ = derivative (∏ l, (X - C (θ l))) := by
      rw [← derivative_map, hθ]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_sum, map_C, map_X, hc,
      coe_mapRingHom, hd, hθ] at h1
    have h2 := bezout_split θ
    simp only at h2
    rw [h2] at h1
    refine (mul_left_cancel₀ ?_ h1).symm
    intro h0
    have := congrArg (fun p => p.coeff 1) h0
    simp [coeff_X] at this
  have hB : (Φᵀ * Φ).map φ =
      (horner f m).map φ * ((vandermonde θ)ᵀ * vandermonde θ) * (horner f m).map φ := by
    have hV : (of fun (l : Fin m) (j : Fin m) => (∏ i ∈ univ.erase l, (X - C (θ i))).coeff j) =
        vandermonde θ * (horner f m).map φ := by
      ext l j
      rw [of_apply, coeff_prod_erase, Matrix.mul_apply]
      refine sum_congr rfl fun i _ => ?_
      rw [vandermonde_apply, map_apply, horner, of_apply, ← hθ, coeff_map, mul_comm,
        show (j : ℕ) + i + 1 = i + j + 1 by omega]
    have hVt : (horner f m).map φ * (vandermonde θ)ᵀ = (vandermonde θ * (horner f m).map φ)ᵀ := by
      rw [transpose_mul, ← transpose_map, horner_transpose]
    rw [← Matrix.mul_assoc, hVt, Matrix.mul_assoc, ← hV]
    ext i j
    have h3 := congrArg (fun p => (p.coeff j).coeff i) key
    simp only [finsetSum_coeff, coeff_C_mul, coeff_map, coeff_mul_C] at h3
    simpa [Matrix.mul_apply, hΦ] using h3
  have hA : Aᵀ * A = ((horner f m)⁻¹)ᵀ * (Φᵀ * Φ) * (horner f m)⁻¹ := by
    have : A = Φ * (horner f m)⁻¹ := rfl
    rw [this, transpose_mul]; simp only [Matrix.mul_assoc]
  have m1 : ((horner f m)⁻¹)ᵀ.map φ * (horner f m).map φ = 1 := by
    rw [← Matrix.map_mul, hUi', Matrix.map_one _ φ.map_zero φ.map_one]
  have m2 : (horner f m).map φ * ((horner f m)⁻¹).map φ = 1 := by
    rw [← Matrix.map_mul, hUi, Matrix.map_one _ φ.map_zero φ.map_one]
  rw [hA, Matrix.map_mul, Matrix.map_mul, hB]
  calc _ = (((horner f m)⁻¹)ᵀ.map φ * (horner f m).map φ) *
        ((vandermonde θ)ᵀ * vandermonde θ) * ((horner f m).map φ * ((horner f m)⁻¹).map φ) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [m1, m2, Matrix.one_mul, Matrix.mul_one]

end DerivativeDiscriminants
