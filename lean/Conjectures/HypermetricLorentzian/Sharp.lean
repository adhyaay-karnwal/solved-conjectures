import Conjectures.HypermetricLorentzian.Main

/-! Theorem 1, lower bound: the constant `8` for seven indices is best possible. -/

namespace HypermetricLorentzian

open Finset Matrix Filter Topology
open scoped RealInnerProductSpace

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A rank-one form minus a sum of squares has at most one positive eigenvalue. -/
theorem card_pos_le_one {P : Matrix n n ℝ} (hP : P.IsHermitian) {m : ℕ} (t : n → ℝ)
    (y : Fin m → n → ℝ) (h : ∀ i j, P i j = t i * t j - ∑ k, y k i * y k j) :
    #{i | 0 < hP.eigenvalues i} ≤ 1 := by
  refine card_le_one.2 fun i hi j hj => ?_
  by_contra hij
  simp only [mem_filter, mem_univ, true_and] at hi hj
  set u : n → ℝ := ⇑(hP.eigenvectorBasis i) with hu
  set v : n → ℝ := ⇑(hP.eigenvectorBasis j) with hv
  have hdot : ∀ k l, ⇑(hP.eigenvectorBasis k) ⬝ᵥ ⇑(hP.eigenvectorBasis l) =
      if k = l then 1 else 0 := fun k l => by
    have := orthonormal_iff_ite.1 hP.eigenvectorBasis.orthonormal k l
    rw [← this]; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have huu : u ⬝ᵥ u = 1 := by simpa using hdot i i
  have hvv : v ⬝ᵥ v = 1 := by simpa using hdot j j
  have huv : u ⬝ᵥ v = 0 := by simpa [hij] using hdot i j
  have hvu : v ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact huv
  have hPu : P *ᵥ u = hP.eigenvalues i • u := hP.mulVec_eigenvectorBasis i
  have hPv : P *ᵥ v = hP.eigenvalues j • v := hP.mulVec_eigenvectorBasis j
  set α := t ⬝ᵥ v
  set β := t ⬝ᵥ u
  set w : n → ℝ := α • u - β • v with hw
  have hneg : ∀ x : n → ℝ, t ⬝ᵥ x = 0 → x ⬝ᵥ (P *ᵥ x) ≤ 0 := fun x hx => by
    have e : x ⬝ᵥ (P *ᵥ x) = (t ⬝ᵥ x) ^ 2 - ∑ k, (y k ⬝ᵥ x) ^ 2 := by
      have e1 : ∀ z : n → ℝ, (z ⬝ᵥ x) ^ 2 = ∑ a, ∑ b, (z a * x a) * (z b * x b) := fun z => by
        rw [sq]; exact sum_mul_sum ..
      have e2 : ∑ k, ∑ a, ∑ b, (y k a * x a) * (y k b * x b) =
          ∑ a, ∑ b, ∑ k, (y k a * x a) * (y k b * x b) := by
        rw [sum_comm]; exact sum_congr rfl fun a _ => sum_comm
      simp only [e1]
      rw [e2, ← sum_sub_distrib]
      refine sum_congr rfl fun a _ => ?_
      rw [← sum_sub_distrib]
      change x a * ∑ b, P a b * x b = _
      rw [mul_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [h, sub_mul, mul_sub, sum_mul, mul_sum]
      congr 1
      · ring
      · exact sum_congr rfl fun k _ => by ring
    rw [e, hx]
    have : 0 ≤ ∑ k, (y k ⬝ᵥ x) ^ 2 := sum_nonneg fun k _ => sq_nonneg _
    linarith
  have hww : w ⬝ᵥ (P *ᵥ w) = α ^ 2 * hP.eigenvalues i + β ^ 2 * hP.eigenvalues j := by
    simp only [hw, mulVec_sub, mulVec_smul, hPu, hPv, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, huu, hvv, huv, hvu, smul_eq_mul]
    ring
  have h1 := hneg w (by
    simp only [hw, dotProduct_sub, dotProduct_smul, smul_eq_mul]; ring)
  rw [hww] at h1
  have h2 : α = 0 := by
    by_contra hα
    have : 0 < α ^ 2 := by positivity
    nlinarith [mul_pos this hi, mul_nonneg (sq_nonneg β) hj.le]
  have h3 := hneg v h2
  rw [hPv, dotProduct_smul, hvv, smul_eq_mul, mul_one] at h3
  linarith

/-- Positions, normalisations and heights of the extremal family. -/
def xi (ε : ℝ) : Fin 7 → ℝ := ![ε, 1, 2, 3, 1, 2, 3]
def ka (ε : ℝ) : Fin 7 → ℝ := ![ε ^ 2, 1, 1, 1, 1, 1, 1]
def nu (ε : ℝ) : Fin 7 → ℝ :=
  ![1 + ε ^ 4, 1 + ε ^ 2, 4 + ε ^ 2, 9 + ε ^ 2, 1 + ε, 4 + ε, 9 + ε]

/-- The extremal family: the ratio tends to `8` as `ε → 0`. -/
def fam (ε : ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  fun i j => nu ε i * ka ε j + nu ε j * ka ε i - 2 * xi ε i * xi ε j

theorem fam_posLorentzian {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 10) : PosLorentzian (fam ε) := by
  have hH : (fam ε).IsHermitian := by
    ext i j; simp only [conjTranspose_apply, star_trivial, fam]; ring
  refine ⟨fun i j => ?_, hH, ?_⟩
  · have h2 : 0 < ε ^ 2 := by positivity
    have h4 : 0 < ε ^ 4 := by positivity
    fin_cases i <;> fin_cases j <;> simp [fam, nu, ka, xi] <;> nlinarith
  · refine card_pos_le_one hH (fun i => (nu ε i + ka ε i) / √2)
      ![fun i => (nu ε i - ka ε i) / √2, fun i => √2 * xi ε i] fun i j => ?_
    have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h3 : √2 ≠ 0 := by positivity
    simp only [Fin.sum_univ_two, cons_val_zero, cons_val_one, fam, div_mul_div_comm, h2]
    have : √2 * xi ε i * (√2 * xi ε j) = 2 * xi ε i * xi ε j := by
      calc _ = (√2 * √2) * xi ε i * xi ε j := by ring
        _ = _ := by rw [h2]
    rw [this]; ring

/-- The ratio of the family, with the common factor `ε ^ 3` cancelled. -/
noncomputable def famRatio (ε : ℝ) : ℝ :=
  (fam ε 0 1 * fam ε 0 2 * fam ε 0 3 * fam ε 1 2 * fam ε 1 3 * fam ε 2 3) *
    (2 * 2 * 2 * fam ε 4 5 * fam ε 4 6 * fam ε 5 6) /
    ((fam ε 0 4 * fam ε 0 5 * fam ε 0 6) * ((1 + ε) * fam ε 1 5 * fam ε 1 6) *
      (fam ε 2 4 * (1 + ε) * fam ε 2 6) * (fam ε 3 4 * fam ε 3 5 * (1 + ε)))

theorem ratio_fam {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 10) : ratio u₃ (fam ε) = famRatio ε := by
  have hP := fam_posLorentzian h0 h1
  rw [ratio_three lists_u₃ hP]
  have d4 : fam ε 4 4 = 2 * ε := by simp [fam, nu, ka, xi]; ring
  have d5 : fam ε 5 5 = 2 * ε := by simp [fam, nu, ka, xi]; ring
  have d6 : fam ε 6 6 = 2 * ε := by simp [fam, nu, ka, xi]; ring
  have e1 : fam ε 1 4 = ε * (1 + ε) := by simp [fam, nu, ka, xi]; ring
  have e2 : fam ε 2 5 = ε * (1 + ε) := by simp [fam, nu, ka, xi]; ring
  have e3 : fam ε 3 6 = ε * (1 + ε) := by simp [fam, nu, ka, xi]; ring
  have hne : ∀ i j, fam ε i j ≠ 0 := fun i j => (hP.1 i j).ne'
  have h2 : 1 + ε ≠ 0 := by positivity
  simp only [famRatio, Fin.prod_univ_three, Fin.prod_univ_four, cons_val_zero, cons_val_one,
    Matrix.cons_val, d4, d5, d6, e1, e2, e3]
  rw [div_eq_div_iff (by simp [hne, h2, h0.ne']) (by simp [hne, h2])]
  ring

theorem famRatio_tendsto : Tendsto famRatio (𝓝[>] 0) (𝓝 8) := by
  have hc : ContinuousAt famRatio 0 := by
    unfold famRatio
    have hf : ∀ i j, Continuous fun ε => fam ε i j := fun i j => by
      unfold fam nu ka xi
      fin_cases i <;> fin_cases j <;> simp <;> fun_prop
    refine ContinuousAt.div ?_ ?_ ?_
    · have := hf; fun_prop
    · have := hf; fun_prop
    · simp [fam, nu, ka, xi]; norm_num
  have h8 : famRatio 0 = 8 := by simp [famRatio, fam, nu, ka, xi]; norm_num
  have := hc.tendsto
  rw [h8] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- **The sharp constant for seven indices is `8`.** -/
theorem isLUB_ratio_u₃ :
    IsLUB {r | ∃ P : Matrix (Fin 7) (Fin 7) ℝ, PosLorentzian P ∧ r = ratio u₃ P} 8 := by
  refine ⟨?_, fun B hB => ?_⟩
  · rintro r ⟨P, hP, rfl⟩; exact (ratio_u₃_lt P hP).le
  · refine le_of_tendsto famRatio_tendsto ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 10 by norm_num)] with ε hε
    exact hB ⟨fam ε, fam_posLorentzian hε.1 hε.2, (ratio_fam hε.1 hε.2).symm⟩

end HypermetricLorentzian
