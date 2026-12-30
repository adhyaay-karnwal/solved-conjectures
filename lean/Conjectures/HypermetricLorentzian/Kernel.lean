import Conjectures.HypermetricLorentzian.Defs

/-! Matrices with one positive eigenvalue and points of a Euclidean space. -/

namespace HypermetricLorentzian

open Finset Matrix
open scoped RealInnerProductSpace

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The bilinear form of a matrix. -/
def form (P : Matrix n n ℝ) (x y : n → ℝ) : ℝ := x ⬝ᵥ (P *ᵥ y)

theorem form_eq_sum {P : Matrix n n ℝ} (hP : P.IsHermitian) (x y : n → ℝ) :
    form P x y = ∑ k, hP.eigenvalues k *
      (⟪hP.eigenvectorBasis k, WithLp.toLp 2 x⟫ * ⟪hP.eigenvectorBasis k, WithLp.toLp 2 y⟫) := by
  have h1 : form P x y = ⟪WithLp.toLp 2 x, WithLp.toLp 2 (P *ᵥ y)⟫ := by
    simp [form, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [h1, ← hP.eigenvectorBasis.sum_inner_mul_inner]
  refine sum_congr rfl fun k _ => ?_
  have h2 : ⟪hP.eigenvectorBasis k, WithLp.toLp 2 (P *ᵥ y)⟫ =
      hP.eigenvalues k * ⟪hP.eigenvectorBasis k, WithLp.toLp 2 y⟫ := by
    have h3 : ⟪hP.eigenvectorBasis k, WithLp.toLp 2 (P *ᵥ y)⟫ =
        (P *ᵥ (hP.eigenvectorBasis k)) ⬝ᵥ y := by
      have hT : Pᵀ = P := by simpa [conjTranspose_eq_transpose_of_trivial] using hP.eq
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hT]
    rw [h3, hP.mulVec_eigenvectorBasis]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [h2, real_inner_comm]; ring

/-- If `P` has at most one positive eigenvalue, it is nonpositive on the orthogonal complement of
a positive vector. -/
theorem form_nonpos {P : Matrix n n ℝ} (hP : P.IsHermitian)
    (h1 : #{i | 0 < hP.eigenvalues i} ≤ 1) {x y : n → ℝ} (hx : 0 < form P x x)
    (hxy : form P x y = 0) : form P y y ≤ 0 := by
  by_contra hy
  push Not at hy
  rw [form_eq_sum hP] at hx hxy hy
  set X := fun k => ⟪hP.eigenvectorBasis k, WithLp.toLp 2 x⟫
  set Y := fun k => ⟪hP.eigenvectorBasis k, WithLp.toLp 2 y⟫
  set e := hP.eigenvalues
  obtain ⟨k, -, hk⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => (0 : ℝ))
    (g := fun k => e k * (X k * X k)) (by simpa using hx)
  have hek : 0 < e k := by
    by_contra h; push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg h (mul_self_nonneg (X k)); linarith
  have hneg : ∀ l ≠ k, e l ≤ 0 := fun l hl => by
    by_contra h; push Not at h
    exact hl (card_le_one.1 h1 l (by simp [e, h]) k (by simp [e, hek]))
  have split : ∀ U V : n → ℝ, ∑ l, e l * (U l * V l) =
      e k * (U k * V k) - ∑ l ∈ univ.erase k, (-e l) * (U l * V l) := fun U V => by
    rw [← add_sum_erase _ _ (mem_univ k)]; simp [sum_neg_distrib]
  have hw : ∀ l ∈ univ.erase k, 0 ≤ -e l := fun l hl => by
    have := hneg l (ne_of_mem_erase hl); linarith
  have cs : (∑ l ∈ univ.erase k, (-e l) * (X l * Y l)) ^ 2 ≤
      (∑ l ∈ univ.erase k, (-e l) * (X l * X l)) * ∑ l ∈ univ.erase k, (-e l) * (Y l * Y l) := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun l hl => ?_) (fun l hl => ?_) fun l _ => ?_
    · exact mul_nonneg (hw l hl) (mul_self_nonneg _)
    · exact mul_nonneg (hw l hl) (mul_self_nonneg _)
    · exact le_of_eq (by ring)
  have nx : 0 ≤ ∑ l ∈ univ.erase k, (-e l) * (X l * X l) :=
    sum_nonneg fun l hl => mul_nonneg (hw l hl) (mul_self_nonneg _)
  have ny : 0 ≤ ∑ l ∈ univ.erase k, (-e l) * (Y l * Y l) :=
    sum_nonneg fun l hl => mul_nonneg (hw l hl) (mul_self_nonneg _)
  rw [split X X] at hx
  rw [split X Y] at hxy
  rw [split Y Y] at hy
  have := mul_lt_mul'' (sub_pos.1 hx) (sub_pos.1 hy) nx ny
  have e1 := sub_eq_zero.1 hxy
  rw [← e1] at cs
  have : e k * (X k * X k) * (e k * (Y k * Y k)) = (e k * (X k * Y k)) ^ 2 := by ring
  linarith

/-- After scaling row and column `o` away, a matrix with one positive eigenvalue is given by
squared distances of points `b i` and heights. -/
theorem exists_points {P : Matrix n n ℝ} (hP : PosLorentzian P) (o : n) :
    ∃ (m : ℕ) (b : n → EuclideanSpace ℝ (Fin m)), ∀ i j,
      2 * (P i j / (P o i * P o j)) =
        ‖b i - b j‖ ^ 2 + P i i / (P o i) ^ 2 + P j j / (P o j) ^ 2 := by
  obtain ⟨hpos, hH, h1⟩ := hP
  have hsym : ∀ i j, P i j = P j i := fun i j => by simpa using hH.apply j i
  set p : Matrix n n ℝ := fun i j => P i j / (P o i * P o j) with hp
  have hps : ∀ i j, p i j = p j i := fun i j => by simp only [hp, hsym i j, mul_comm (P o i)]
  have hcond : ∀ c : n → ℝ, ∑ i, c i = 0 → ∑ i, ∑ j, c i * p i j * c j ≤ 0 := by
    intro c hc
    set y : n → ℝ := fun i => c i / P o i
    have hx : form P (Pi.single o 1) (Pi.single o 1) = P o o := by simp [form]
    have hxy : form P (Pi.single o 1) y = 0 := by
      simp only [form, single_one_dotProduct, y]
      rw [← hc]
      simp only [mulVec, dotProduct]
      exact sum_congr rfl fun i _ => by have := (hpos o i).ne'; field_simp
    have := form_nonpos hH h1 (hx ▸ hpos o o) hxy
    refine le_of_eq_of_le ?_ this
    simp only [form, mulVec, dotProduct, mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [hp, y]
    have := (hpos o i).ne'; have := (hpos o j).ne'; field_simp
  set G : Matrix n n ℝ := fun i j => p i o + p o j - p o o - p i j with hG
  have hGpsd : G.PosSemidef := by
    refine .of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · ext i j
      change star (G j i) = G i j
      have h1 := hps j o; have h2 := hps o i; have h3 := hps j i
      simp only [star_trivial, hG]; linarith
    · set S := ∑ i, x i with hS
      have hc := hcond (fun i => x i - if i = o then S else 0) (by simp [hS])
      have e : ∑ i, ∑ j, (x i - if i = o then S else 0) * p i j * (x j - if j = o then S else 0)
          = -(star x ⬝ᵥ G *ᵥ x) := by
        have e1 : star x ⬝ᵥ G *ᵥ x = (∑ i, x i * p i o) * S + S * (∑ j, p o j * x j)
            - S * p o o * S - ∑ i, ∑ j, x i * p i j * x j := by
          have a1 : (∑ i, x i * p i o) * S = ∑ i, ∑ j, x i * p i o * x j := sum_mul_sum ..
          have a2 : S * (∑ j, p o j * x j) = ∑ i, ∑ j, x i * (p o j * x j) := sum_mul_sum ..
          have a3 : S * p o o * S = ∑ i, ∑ j, x i * p o o * x j := by
            rw [hS, sum_mul]; exact sum_mul_sum ..
          rw [a1, a2, a3]
          simp only [star_trivial, dotProduct, mulVec, mul_sum, hG, ← sum_sub_distrib,
            ← sum_add_distrib]
          exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
        rw [e1]
        simp only [sub_mul, mul_sub, sum_sub_distrib, ite_mul, mul_ite, zero_mul, mul_zero,
          sum_ite_eq', mem_univ, ite_true, sum_ite_irrel, sum_const_zero, ← sum_mul]
        have : ∑ x_1, S * p o x_1 * x x_1 = S * ∑ j, p o j * x j := by
          rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
        rw [this]; ring
      linarith
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.1 hGpsd
  refine ⟨m, fun i => WithLp.toLp 2 fun k => v k i, fun i j => ?_⟩
  have hGe : ∀ i j, G i j = ∑ k, v k i * v k j := fun i j => by
    rw [hv, Matrix.sum_apply]; simp [vecMulVec_apply]
  have hd : ∀ i, p i i = P i i / P o i ^ 2 := fun i => by simp only [hp, sq]
  have e : ‖WithLp.toLp 2 (fun k => v k i) - WithLp.toLp 2 (fun k => v k j)‖ ^ 2 =
      G i i + G j j - 2 * G i j := by
    rw [EuclideanSpace.real_norm_sq_eq, hGe, hGe, hGe, mul_sum, ← sum_add_distrib,
      ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by simp; ring
  rw [e, ← hd, ← hd]
  change 2 * p i j = _
  have h1 := hps i o; have h2 := hps j o
  simp only [hG]; linarith

end HypermetricLorentzian
