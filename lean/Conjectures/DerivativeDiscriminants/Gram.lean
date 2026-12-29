import Mathlib

/-!
# Two facts about determinants

* `factorial_mul_det_gram`: the determinant of `Aᵀ * A`, multiplied by `m!`, is the sum of the
  squares of the determinants of all matrices formed from `m` rows of `A`. Rows may repeat,
  which adds zeros. This is the Cauchy–Binet formula for a Gram matrix.
* `discr_eq_vandermonde_sq`: the discriminant of a split polynomial is the square of a
  Vandermonde determinant times a power of the leading coefficient.
-/

open Finset Matrix

namespace DerivativeDiscriminants

variable {R : Type*} [CommRing R]

lemma det_gram_expand {κ m : Type*} [Fintype κ] [Fintype m] [DecidableEq m] [DecidableEq κ]
    (A : Matrix κ m R) :
    (Aᵀ * A).det = ∑ f : m → κ, (∏ i, A (f i) i) * (A.submatrix f id).det := by
  have h : (Aᵀ * A) = fun i => ∑ l, A l i • A l := by
    ext i j; simp [Matrix.mul_apply, Finset.sum_apply]
  rw [h]
  change (detRowAlternating (n := m) (R := R)).toMultilinearMap (fun i => ∑ l, A l i • A l) = _
  rw [MultilinearMap.map_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [MultilinearMap.map_smul_univ]
  rfl

theorem factorial_mul_det_gram {κ m : Type*} [Fintype κ] [Fintype m] [DecidableEq m]
    [DecidableEq κ] (A : Matrix κ m R) :
    ((Fintype.card m).factorial : R) * (Aᵀ * A).det =
      ∑ f : m → κ, (A.submatrix f id).det ^ 2 := by
  have h : ∀ σ : Equiv.Perm m,
      ∑ f : m → κ, ((Equiv.Perm.sign σ : ℤ) : R) * (∏ i, A (f (σ i)) i) * (A.submatrix f id).det =
        (Aᵀ * A).det := by
    intro σ
    rw [det_gram_expand]
    refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl κ)) _ _ fun f => ?_
    have h1 : A.submatrix (Equiv.arrowCongr σ.symm (Equiv.refl κ) f) id =
        (A.submatrix f id).submatrix σ id := by ext i j; simp [Equiv.arrowCongr]
    rw [h1, det_permute]
    simp only [Equiv.arrowCongr_apply, Equiv.symm_symm, Function.comp_apply, Equiv.refl_apply]
    ring
  calc _ = ∑ σ : Equiv.Perm m, (Aᵀ * A).det := by
        rw [sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul]
    _ = _ := by
        rw [← sum_congr rfl fun σ _ => h σ, sum_comm]
        refine sum_congr rfl fun f _ => ?_
        rw [sq, ← sum_mul]
        congr 1
        rw [det_apply']
        rfl

open Polynomial in
lemma prod_eval_erase {K : Type*} [CommRing K] {m : ℕ} (θ : Fin m → K) :
    ∏ l, ∏ i ∈ univ.erase l, (θ l - θ i) =
      (-1) ^ (m * (m - 1) / 2) * (vandermonde θ).det ^ 2 := by
  have h : ∀ l : Fin m, ∏ i ∈ univ.erase l, (θ l - θ i) =
      (∏ i ∈ Ioi l, (θ l - θ i)) * ∏ i ∈ Iio l, (θ l - θ i) := by
    intro l
    rw [← prod_union (disjoint_left.2 fun i h1 h2 => by
      simp only [mem_Ioi, mem_Iio] at h1 h2; exact absurd h1 (not_lt.2 h2.le))]
    refine prod_congr ?_ fun _ _ => rfl
    ext i; simp only [mem_erase, mem_univ, and_true, mem_union, mem_Ioi, mem_Iio]
    exact ⟨fun h => (lt_or_gt_of_ne h).symm.imp id id, fun h => h.elim (·.ne') (·.ne)⟩
  rw [prod_congr rfl fun l _ => h l, prod_mul_distrib, det_vandermonde, sq, ← mul_assoc]
  congr 1
  · have : ∀ l : Fin m, ∏ i ∈ Ioi l, (θ l - θ i) =
        (-1) ^ (m - 1 - (l : ℕ)) * ∏ i ∈ Ioi l, (θ i - θ l) := by
      intro l
      rw [← Fin.card_Ioi, ← prod_const, ← prod_mul_distrib]
      exact prod_congr rfl fun i _ => by ring
    rw [prod_congr rfl fun l _ => this l, prod_mul_distrib, prod_pow_eq_pow_sum,
      Fin.sum_univ_eq_sum_range (fun l => m - 1 - l) m, sum_range_reflect (fun l => l) m,
      sum_range_id]
  · rw [prod_sigma', prod_sigma']
    refine prod_bij' (fun p _ => ⟨p.2, p.1⟩) (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_ <;> simp

open Polynomial in
/-- The discriminant of a split polynomial. -/
theorem discr_eq_vandermonde_sq {K : Type*} [Field K] {m : ℕ} (hm : 0 < m) (c : K) (hc : c ≠ 0)
    (θ : Fin m → K) :
    (C c * ∏ l, (X - C (θ l))).discr = c ^ (2 * (m - 1)) * (vandermonde θ).det ^ 2 := by
  set f := C c * ∏ l, (X - C (θ l)) with hf
  have hmon : (∏ l, (X - C (θ l))).Monic := monic_prod_of_monic _ _ fun l _ => monic_X_sub_C _
  have hdeg0 : (∏ l, (X - C (θ l))).natDegree = m := by
    rw [natDegree_prod_of_monic _ _ fun l _ => monic_X_sub_C _]; simp
  have hdeg : f.natDegree = m := by rw [hf, natDegree_C_mul hc, hdeg0]
  have hlead : f.leadingCoeff = c := by rw [hf, leadingCoeff_mul, hmon.leadingCoeff]; simp
  have hroots : f.roots = univ.val.map θ := by
    have h1 : ∏ l, (X - C (θ l)) = ((univ.val.map θ).map fun a => X - C a).prod := by
      rw [Multiset.map_map]; rfl
    rw [hf, roots_C_mul _ hc, h1, roots_multiset_prod_X_sub_C]
  have hsplit : f.Splits := by
    refine (Splits.C c).mul (Splits.prod fun l _ => Splits.X_sub_C _)
  have hd : ∀ l, f.derivative.eval (θ l) = c * ∏ i ∈ univ.erase l, (θ l - θ i) := by
    intro l
    rw [hf, derivative_C_mul, eval_mul, eval_C, derivative_prod_finset, eval_finsetSum,
      sum_eq_single l]
    · simp [eval_prod]
    · intro i _ hi
      rw [derivative_X_sub_C, mul_one, eval_prod]
      exact prod_eq_zero (mem_erase.2 ⟨hi.symm, mem_univ l⟩) (by simp)
    · simp
  have key := resultant_deriv (f := f) (by rw [← natDegree_pos_iff_degree_pos, hdeg]; exact hm)
  rw [resultant_eq_prod_eval _ _ _ (natDegree_derivative_le f) hsplit, hroots, hlead, hdeg] at key
  simp only [Multiset.map_map, Function.comp_def] at key
  change c ^ (m - 1) * ∏ l, f.derivative.eval (θ l) = _ at key
  rw [prod_congr rfl fun l _ => hd l, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    prod_eval_erase] at key
  have hs : ((-1 : K) ^ (m * (m - 1) / 2)) * c ≠ 0 := mul_ne_zero (pow_ne_zero _ (by simp)) hc
  apply mul_left_cancel₀ hs
  rw [← key]
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

end DerivativeDiscriminants
