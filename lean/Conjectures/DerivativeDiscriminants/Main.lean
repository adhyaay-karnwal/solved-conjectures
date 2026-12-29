import Conjectures.DerivativeDiscriminants.Identity
import Conjectures.DerivativeDiscriminants.Bezout

/-!
# Discriminants of derivatives are sums of squares

Let `P = ∏ (T - x i)` with independent roots `x 0, ..., x (n - 1)`.

* `hermiteMatrix_sos`: for every `k < n` the Hermite matrix of the monic multiple of the `k`-th
  derivative of `P` equals `Aᵀ * A` for a matrix `A` of real polynomials in the roots.
* `discr_iterate_derivative_sos`: for every `k < n` the discriminant of the `k`-th derivative
  of `P` is a sum of squares of real polynomials in the differences `x i - x j`.
-/

open Finset Matrix Polynomial

namespace DerivativeDiscriminants

/-- Real polynomials in the roots `x 0, ..., x (n - 1)`. -/
abbrev Roots (n : ℕ) := MvPolynomial (Fin n) ℝ

/-- The generic polynomial `∏ (T - x i)`. -/
noncomputable def genericPoly (n : ℕ) : (Roots n)[X] := ∏ i, (X - C (MvPolynomial.X i))

/-- The monic multiple of the `k`-th derivative of the generic polynomial. -/
noncomputable def normalizedDerivative (n k : ℕ) : (Roots n)[X] :=
  C (MvPolynomial.C (((n - k).factorial : ℝ) / n.factorial)) * derivative^[k] (genericPoly n)

/-- The sum of `∏ i ∈ A, (T - x i)` over all `A` of size `a`. -/
noncomputable def sumPoly (n a : ℕ) : (Roots n)[X] :=
  E a fun i : Fin n => (X - C (MvPolynomial.X i) : (Roots n)[X])

/-- The same sum over the sets `A` disjoint from `J`. -/
noncomputable def subsetPoly (n a : ℕ) (J : Finset (Fin n)) : (Roots n)[X] :=
  F a J fun i : Fin n => (X - C (MvPolynomial.X i) : (Roots n)[X])

lemma iterate_derivative_genericPoly {n k : ℕ} (hk : k ≤ n) :
    derivative^[k] (genericPoly n) = C (MvPolynomial.C (k.factorial : ℝ)) * sumPoly n (n - k) := by
  let e : Fin n ↪ Roots n := ⟨MvPolynomial.X, MvPolynomial.X_injective⟩
  have h1 : genericPoly n = ∏ a ∈ univ.map e, (X - C a) := by rw [prod_map]; rfl
  have h2 : #(univ.map e) = n := by simp
  rw [h1, iterate_derivative_prod_X_sub_C (by rw [h2]; exact hk), h2, powersetCard_map, sum_map]
  simp [sumPoly, E, e, prod_map]

lemma coeff_sumPoly (n a : ℕ) : (sumPoly n a).coeff a = (n.choose a : Roots n) := by
  have : ∀ A ∈ powersetCard a (univ : Finset (Fin n)),
      (∏ i ∈ A, (X - C (MvPolynomial.X i) : (Roots n)[X])).coeff a = 1 := by
    intro A hA
    have hd : (∏ i ∈ A, (X - C (MvPolynomial.X i) : (Roots n)[X])).natDegree = a := by
      rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
      simp [(mem_powersetCard.1 hA).2]
    have hm : (∏ i ∈ A, (X - C (MvPolynomial.X i) : (Roots n)[X])).Monic :=
      monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
    rw [Monic, leadingCoeff, hd] at hm
    exact hm
  rw [sumPoly, E, finsetSum_coeff, sum_congr rfl this]
  simp

lemma natDegree_sumPoly_le (n a : ℕ) : (sumPoly n a).natDegree ≤ a := by
  rw [sumPoly, E]
  refine natDegree_sum_le_of_forall_le (S := Roots n) _ _ fun A hA => ?_
  change (∏ i ∈ A, (X - C (MvPolynomial.X i) : (Roots n)[X])).natDegree ≤ a
  rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
  simp [(mem_powersetCard.1 hA).2]

lemma normalizedDerivative_eq {n k : ℕ} (hk : k ≤ n) :
    normalizedDerivative n k =
      C (MvPolynomial.C (1 / (n.choose k) : ℝ)) * sumPoly n (n - k) := by
  rw [normalizedDerivative, iterate_derivative_genericPoly hk, ← mul_assoc, ← C_mul,
    ← MvPolynomial.C_mul]
  congr 3
  have h : (n.choose k : ℝ) * k.factorial * (n - k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have h1 : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  have h2 : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [div_mul_eq_mul_div, div_eq_div_iff h2 h1, ← h]; ring

lemma normalizedDerivative_monic {n k : ℕ} (hk : k ≤ n) :
    (normalizedDerivative n k).Monic ∧ (normalizedDerivative n k).natDegree = n - k := by
  have h1 : (normalizedDerivative n k).natDegree ≤ n - k := by
    rw [normalizedDerivative_eq hk]
    exact (natDegree_C_mul_le _ _).trans (natDegree_sumPoly_le _ _)
  have h2 : (normalizedDerivative n k).coeff (n - k) = 1 := by
    have h3 : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
    rw [normalizedDerivative_eq hk, coeff_C_mul, coeff_sumPoly, Nat.choose_symm hk,
      ← map_natCast (MvPolynomial.C (σ := Fin n) (R := ℝ)), ← MvPolynomial.C_mul,
      one_div_mul_cancel h3, MvPolynomial.C_1]
  refine ⟨monic_of_natDegree_le_of_coeff_eq_one _ h1 h2, le_antisymm h1 ?_⟩
  exact le_natDegree_of_ne_zero (by rw [h2]; exact one_ne_zero)

/-- The polynomials whose squares certify the Bezoutian of the `k`-th derivative. -/
noncomputable def certificate (n k : ℕ) (J : Finset (Fin n)) : (Roots n)[X] :=
  C (MvPolynomial.C (if J.Nonempty then
    √((k + 1) / (n.choose k) ^ 2 * (1 / (k + 1).choose #J)) else 0)) * subsetPoly n (n - k - 1) J

lemma scale_identity {S : Type*} [CommRing S] {α β s₁ s₀ t₁ t₀ d r : S}
    (h : s₁ * t₀ - s₀ * t₁ = d * r) :
    α * s₁ * (β * t₀) - β * s₀ * (α * t₁) = d * (α * β * r) := by
  linear_combination α * β * h

lemma scale_square {S : Type*} [CommRing S] {s c w x y : S} (h : s * s = c * w) :
    s * x * (s * y) = c * (w * (x * y)) := by
  linear_combination x * y * h

lemma bezout_normalizedDerivative {n k : ℕ} (hk : k < n) :
    C (normalizedDerivative n k) * (normalizedDerivative n k).derivative.map C -
      C (normalizedDerivative n k).derivative * (normalizedDerivative n k).map C =
    (C X - X) * ∑ J, C (certificate n k J) *
      (certificate n k J).map (C : Roots n →+* (Roots n)[X]) := by
  obtain ⟨a, ha⟩ : ∃ a, n - k = a + 1 := ⟨n - k - 1, by omega⟩
  have ha' : n - (k + 1) = a := by omega
  have ha2 : n - k - 1 = a := by omega
  have hr : ∀ q : ℚ, algebraMap ℚ (Roots n)[X][X] q = C (C (MvPolynomial.C (q : ℝ))) := by
    intro q
    exact RingHom.congr_fun (Subsingleton.elim (algebraMap ℚ (Roots n)[X][X])
      (((C.comp C).comp MvPolynomial.C).comp (algebraMap ℚ ℝ))) q
  have hf := normalizedDerivative_eq hk.le
  have hf' : (normalizedDerivative n k).derivative =
      C (MvPolynomial.C ((k + 1) / (n.choose k) : ℝ)) * sumPoly n a := by
    have h1 : derivative^[k + 1] (genericPoly n) = derivative (derivative^[k] (genericPoly n)) :=
      Function.iterate_succ_apply' _ _ _
    rw [normalizedDerivative, derivative_C_mul, ← h1, iterate_derivative_genericPoly hk, ha',
      ← mul_assoc, ← C_mul, ← MvPolynomial.C_mul]
    congr 3
    have h : (n.choose k : ℝ) * k.factorial * (n - k).factorial = n.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk.le
    have h1 : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk.le).ne'
    have h2 : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    rw [div_mul_eq_mul_div, div_eq_div_iff h2 h1, ← h, Nat.factorial_succ]; push_cast; ring
  rw [ha] at hf
  have key := bezoutian_identity (ι := Fin n) (R := (Roots n)[X][X]) a
    (fun i => C (X - C (MvPolynomial.X i))) (fun i => X - C (C (MvPolynomial.X i))) (C X - X)
    (fun i => by simp only [map_sub]; ring)
  have hEx : ∀ b, E b (fun i : Fin n => (C (X - C (MvPolynomial.X i)) : (Roots n)[X][X])) =
      C (sumPoly n b) := by intro b; simp only [E, sumPoly, map_sum, map_prod]
  have hEy : ∀ b, E b (fun i : Fin n => (X - C (C (MvPolynomial.X i)) : (Roots n)[X][X])) =
      (sumPoly n b).map C := by
    intro b
    simp only [E, sumPoly, Polynomial.map_sum, Polynomial.map_prod, Polynomial.map_sub, map_X,
      map_C]
  have hFx : ∀ J, F a J (fun i : Fin n => (C (X - C (MvPolynomial.X i)) : (Roots n)[X][X])) =
      C (subsetPoly n a J) := by intro J; simp only [F, subsetPoly, map_sum, map_prod]
  have hFy : ∀ J, F a J (fun i : Fin n => (X - C (C (MvPolynomial.X i)) : (Roots n)[X][X])) =
      (subsetPoly n a J).map C := by
    intro J
    simp only [F, subsetPoly, Polynomial.map_sum, Polynomial.map_prod, Polynomial.map_sub, map_X,
      map_C]
  simp only [hEx, hEy, hFx, hFy, hr] at key
  have hN : Fintype.card (Fin n) - a = k + 1 := by rw [Fintype.card_fin]; omega
  rw [hN, sum_filter] at key
  set c : ℝ := (k + 1) / (n.choose k) ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  have hsum : ∑ J, C (certificate n k J) *
      (certificate n k J).map (C : Roots n →+* (Roots n)[X]) =
      C (C (MvPolynomial.C c)) * ∑ J : Finset (Fin n), if J.Nonempty then
        C (C (MvPolynomial.C (((1 / ((k + 1).choose #J) : ℚ) : ℝ)))) *
          (C (subsetPoly n a J) * (subsetPoly n a J).map C) else 0 := by
    rw [mul_sum]
    refine sum_congr rfl fun J _ => ?_
    by_cases hJ : J.Nonempty
    · have hs : √(c * (1 / (k + 1).choose #J)) * √(c * (1 / (k + 1).choose #J)) =
          c * ((1 / ((k + 1).choose #J) : ℚ) : ℝ) := by
        rw [Real.mul_self_sqrt (by positivity)]; push_cast; ring
      have hs' := congrArg (fun r : ℝ => (C (C (MvPolynomial.C r)) : (Roots n)[X][X])) hs
      simp only [map_mul] at hs'
      simp only [certificate, hJ, ite_true, ha2, map_mul, Polynomial.map_mul, map_C]
      exact scale_square (S := (Roots n)[X][X]) hs'
    · simp [certificate, hJ]
  rw [hsum, hf', hf]
  have hcc : (C (C (MvPolynomial.C c)) : (Roots n)[X][X]) =
      C (C (MvPolynomial.C (1 / (n.choose k) : ℝ))) *
        C (C (MvPolynomial.C ((k + 1) / (n.choose k) : ℝ))) := by
    simp only [← C_mul, ← MvPolynomial.C_mul]; congr 3; rw [hc]; ring
  simp only [map_mul, Polynomial.map_mul, map_C]
  rw [hcc]
  exact scale_identity key

/-- The matrix that factors the Hermite matrix. -/
noncomputable def hermiteFactor (n k : ℕ) : Matrix (Finset (Fin n)) (Fin (n - k)) (Roots n) :=
  (of fun J (i : Fin (n - k)) => (certificate n k J).coeff i) *
    (horner (normalizedDerivative n k) (n - k))⁻¹

lemma hermiteFactor_spec {n k : ℕ} (hk : k < n) {K : Type*} [Field K] (φ : Roots n →+* K)
    (θ : Fin (n - k) → K) (hθ : (normalizedDerivative n k).map φ = ∏ l, (X - C (θ l))) :
    ((hermiteFactor n k)ᵀ * hermiteFactor n k).map φ = (vandermonde θ)ᵀ * vandermonde θ :=
  hermite_of_bezout (normalizedDerivative_monic hk.le).1 (normalizedDerivative_monic hk.le).2 _
    (bezout_normalizedDerivative hk) φ θ hθ

/-- **The Hermite-matrix conjecture.** For every `k < n` there is a matrix `A` of real polynomials
in the roots such that `Aᵀ * A` is the Hermite matrix of the monic multiple of the `k`-th
derivative: its `(i, j)` entry is the power sum of degree `i + j` of the roots `θ`, in every field
over which the derivative splits. -/
theorem hermiteMatrix_sos (n k : ℕ) (hk : k < n) :
    ∃ A : Matrix (Finset (Fin n)) (Fin (n - k)) (MvPolynomial (Fin n) ℝ),
      ∀ (K : Type*) [Field K] (φ : MvPolynomial (Fin n) ℝ →+* K) (θ : Fin (n - k) → K),
        (normalizedDerivative n k).map φ = ∏ l, (X - C (θ l)) →
        ∀ i j, φ ((Aᵀ * A) i j) = ∑ l, θ l ^ ((i : ℕ) + j) := by
  refine ⟨hermiteFactor n k, fun K _ φ θ hθ i j => ?_⟩
  have := congrFun (congrFun (hermiteFactor_spec hk φ θ hθ) i) j
  rw [vandermonde_transpose_mul_vandermonde] at this
  exact this

lemma exists_roots {K : Type*} [Field K] [IsAlgClosed K] {m : ℕ} {g : K[X]} (hg : g.Monic)
    (hm : g.natDegree = m) : ∃ θ : Fin m → K, g = ∏ l, (X - C (θ l)) := by
  have hs := IsAlgClosed.splits g
  have hl : g.roots.toList.length = m := by
    rw [Multiset.length_toList, ← hs.natDegree_eq_card_roots, hm]
  subst hl
  refine ⟨g.roots.toList.get, ?_⟩
  have h1 : g = (g.roots.map fun a => X - C a).prod := by
    have := hs.eq_prod_roots
    rwa [hg.leadingCoeff, C_1, one_mul] at this
  conv_lhs => rw [h1, ← Multiset.coe_toList g.roots, Multiset.map_coe, Multiset.prod_coe]
  rw [← List.prod_ofFn, ← List.ofFn_get (g.roots.toList), List.map_ofFn]
  simp

lemma discr_map {R S : Type*} [CommRing R] [CommRing S] [IsDomain S] (φ : R →+* S) (f : R[X])
    (h0 : 0 < f.natDegree) (h : φ f.leadingCoeff ≠ 0) : φ f.discr = (f.map φ).discr := by
  have hd : (f.map φ).natDegree = f.natDegree := natDegree_map_of_leadingCoeff_ne_zero φ h
  have h1 := congrArg φ (resultant_deriv (f := f) (natDegree_pos_iff_degree_pos.1 h0))
  have h2 := resultant_deriv (f := f.map φ) (natDegree_pos_iff_degree_pos.1 (by rwa [hd]))
  rw [derivative_map, hd, resultant_map_map, h1, leadingCoeff_map_of_leadingCoeff_ne_zero φ h] at h2
  simp only [map_mul, map_pow, map_neg, map_one] at h2
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) h) h2

/-- **The sum-of-squares conjecture.** For every `k < n`, the discriminant of the `k`-th derivative
of `∏ (T - x i)` is a sum of squares of real polynomials in the differences `x i - x j`. -/
theorem discr_iterate_derivative_sos (n k : ℕ) (hk : k < n) :
    ∃ (N : ℕ) (q : Fin N → MvPolynomial (Fin n) ℝ),
      (∀ a, q a ∈ Algebra.adjoin ℝ
        {g | ∃ i j : Fin n, g = MvPolynomial.X i - MvPolynomial.X j}) ∧
      (derivative^[k] (∏ i : Fin n, (X - C (MvPolynomial.X i : MvPolynomial (Fin n) ℝ)))).discr =
        ∑ a, q a ^ 2 := by
  change ∃ (N : ℕ) (q : Fin N → Roots n), _ ∧ (derivative^[k] (genericPoly n)).discr = _
  set m := n - k with hm
  have hm0 : 0 < m := by omega
  set Q := derivative^[k] (genericPoly n) with hQ
  set f := normalizedDerivative n k with hf
  obtain ⟨hmon, hdeg⟩ := normalizedDerivative_monic hk.le
  let x₀ : Roots n := MvPolynomial.X ⟨0, by omega⟩
  let ψ : Roots n →ₐ[ℝ] Roots n := MvPolynomial.aeval fun i => MvPolynomial.X i - x₀
  let c : ℝ := n.factorial / m.factorial
  have hc : c ≠ 0 := by positivity
  have hQf : Q = C (MvPolynomial.C c) * f := by
    rw [hf, normalizedDerivative, ← mul_assoc, ← C_mul, ← MvPolynomial.C_mul]
    have : c * ((n - k).factorial / n.factorial : ℝ) = 1 := by
      simp only [c, ← hm]; field_simp
    rw [this, MvPolynomial.C_1, C_1, one_mul]
  have hcR : (MvPolynomial.C c : Roots n) ≠ 0 := by simpa using hc
  have hQdeg : Q.natDegree = m := by rw [hQf, natDegree_C_mul hcR, hdeg]
  have hQlead : Q.leadingCoeff = MvPolynomial.C c := by
    rw [hQf, leadingCoeff_mul, hmon.leadingCoeff]; simp
  -- pass to an algebraically closed field
  let K := AlgebraicClosure (FractionRing (Roots n))
  let φ : Roots n →+* K := (algebraMap (FractionRing (Roots n)) K).comp
    (algebraMap (Roots n) (FractionRing (Roots n)))
  have hφ : Function.Injective φ :=
    (algebraMap (FractionRing (Roots n)) K).injective.comp (IsFractionRing.injective _ _)
  obtain ⟨θ, hθ⟩ := exists_roots (hmon.map φ) ((hmon.natDegree_map φ).trans hdeg)
  have hcK : φ (MvPolynomial.C c) ≠ 0 := by rw [Ne, map_eq_zero_iff φ hφ]; exact hcR
  have hQK : Q.map φ = C (φ (MvPolynomial.C c)) * ∏ l, (X - C (θ l)) := by
    rw [hQf, Polynomial.map_mul, map_C, hθ]
  have hφD : φ Q.discr = φ (MvPolynomial.C c) ^ (2 * (m - 1)) * (vandermonde θ).det ^ 2 := by
    rw [discr_map φ Q (by omega) (by rwa [hQlead]), hQK, discr_eq_vandermonde_sq hm0 _ hcK]
  -- the discriminant in terms of the Gram matrix
  set A := hermiteFactor n k with hA
  have hD : Q.discr = MvPolynomial.C c ^ (2 * (m - 1)) * (Aᵀ * A).det := by
    apply hφ
    have h1 : φ (Aᵀ * A).det = (vandermonde θ).det ^ 2 := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hermiteFactor_spec hk φ θ hθ, det_mul,
        det_transpose, sq]
    rw [hφD, map_mul, map_pow, h1]
  -- the discriminant is invariant under translation
  have hψ : ψ Q.discr = Q.discr := by
    have hP : (genericPoly n).map (ψ : Roots n →+* Roots n) = (genericPoly n).comp (X + C x₀) := by
      rw [genericPoly, Polynomial.map_prod, Polynomial.prod_comp]
      refine prod_congr rfl fun i _ => ?_
      simp [ψ]; ring
    have hcomp : ∀ (j : ℕ) (g : (Roots n)[X]),
        derivative^[j] (g.comp (X + C x₀)) = (derivative^[j] g).comp (X + C x₀) := by
      intro j g
      induction j generalizing g with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
        simp [derivative_comp]
    have hQψ : Q.map (ψ : Roots n →+* Roots n) = Q.comp (X + C x₀) := by
      rw [hQ, ← iterate_derivative_map, hP, hcomp]
    have hψc : (ψ : Roots n →+* Roots n) (MvPolynomial.C c) = MvPolynomial.C c :=
      ψ.commutes c
    have h1 : (ψ : Roots n →+* Roots n) Q.discr = (Q.map (ψ : Roots n →+* Roots n)).discr :=
      discr_map _ Q (by omega) (by rw [hQlead, hψc]; exact hcR)
    have h2 : (Q.comp (X + C x₀)).map φ =
        C (φ (MvPolynomial.C c)) * ∏ l, (X - C (θ l - φ x₀)) := by
      rw [Polynomial.map_comp, hQK, mul_comp, C_comp, Polynomial.prod_comp]
      congr 1
      refine prod_congr rfl fun l _ => ?_
      simp; ring
    have h3 : (Q.comp (X + C x₀)).natDegree = m := by
      rw [natDegree_comp, hQdeg]; simp
    have h4 : (Q.comp (X + C x₀)).leadingCoeff = MvPolynomial.C c := by
      rw [leadingCoeff_comp (by simp), hQlead]; simp
    change (ψ : Roots n →+* Roots n) Q.discr = _
    rw [h1, hQψ]
    apply hφ
    rw [discr_map φ _ (by omega) (by rwa [h4]), h2, discr_eq_vandermonde_sq hm0 _ hcK, hφD,
      det_vandermonde_sub]
  -- expand by Cauchy–Binet and translate
  let r : ℝ := √(1 / m.factorial)
  have hr : r ^ 2 * m.factorial = 1 := by
    simp only [r]; rw [Real.sq_sqrt (by positivity)]; field_simp
  let q : (Fin m → Finset (Fin n)) → Roots n := fun g =>
    MvPolynomial.C (r * c ^ (m - 1)) * (A.submatrix g id).det
  have hsum : Q.discr = ∑ g, q g ^ 2 := by
    have h1 := factorial_mul_det_gram A
    rw [Fintype.card_fin] at h1
    have h2 : ∑ g, q g ^ 2 = MvPolynomial.C (r * c ^ (m - 1)) ^ 2 *
        ∑ g : Fin m → Finset (Fin n), (A.submatrix g id).det ^ 2 := by
      rw [mul_sum]; exact sum_congr rfl fun g _ => mul_pow _ _ _
    have h3 : (MvPolynomial.C (r * c ^ (m - 1)) ^ 2 * (m.factorial : Roots n)) =
        MvPolynomial.C c ^ (2 * (m - 1)) := by
      rw [← map_natCast (MvPolynomial.C (σ := Fin n) (R := ℝ)), ← map_pow, ← map_mul, ← map_pow]
      congr 1
      rw [mul_pow, ← pow_mul, mul_comm (m - 1) 2]
      linear_combination c ^ (2 * (m - 1)) * hr
    rw [h2, ← h1, ← mul_assoc, h3, hD]
  let ε := Fintype.equivFin (Fin m → Finset (Fin n))
  refine ⟨Fintype.card (Fin m → Finset (Fin n)), fun a => ψ (q (ε.symm a)), fun a => ?_, ?_⟩
  · have h1 : ψ (q (ε.symm a)) ∈ (MvPolynomial.aeval (R := ℝ)
        fun i : Fin n => (MvPolynomial.X i - x₀ : Roots n)).range := ⟨_, rfl⟩
    rw [← Algebra.adjoin_range_eq_range_aeval] at h1
    refine Algebra.adjoin_mono ?_ h1
    rintro _ ⟨i, rfl⟩
    exact ⟨i, _, rfl⟩
  · rw [ε.symm.sum_comp fun g => ψ (q g) ^ 2]
    conv_lhs => rw [← hψ, hsum, map_sum]
    exact sum_congr rfl fun g _ => map_pow _ _ _

end DerivativeDiscriminants
