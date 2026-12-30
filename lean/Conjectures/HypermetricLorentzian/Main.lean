import Conjectures.HypermetricLorentzian.Kernel
import Conjectures.HypermetricLorentzian.Space
import Conjectures.HypermetricLorentzian.Weights

/-! Theorem 1, upper bound: the conjecture of Tang and Wang for negative mass at most three. -/

namespace HypermetricLorentzian

open Finset

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The space of the points: Euclidean, with one extra dimension for each finite ideal point. -/
abbrev Sp (m s : ℕ) := EuclideanSpace ℝ (Fin m ⊕ Fin s)

/-- The normal form. The index `o` goes to infinity, the indices `c k` become ideal points. -/
theorem exists_config {P : Matrix n n ℝ} (hP : PosLorentzian P) (o : n) {s : ℕ} (hs : 0 < s)
    (c e : Fin s → n) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E) (_ : Nontrivial E)
      (a b : Fin s → E) (q : Fin s → ℝ), (∀ j, 0 < q j) ∧
      (∀ i k, i ≠ k → 2 * P (c i) (c k) = ‖a i - a k‖ ^ 2 * (P o (c i) * P o (c k))) ∧
      (∀ i j, 2 * P (c i) (e j) = (‖a i - b j‖ ^ 2 + q j) * (P o (c i) * P o (e j))) ∧
      (∀ j l, 2 * P (e j) (e l) = pairing (b j) (b l) (q j) (q l) * (P o (e j) * P o (e l))) ∧
      (∀ j, P (e j) (e j) = q j * (P o (e j)) ^ 2) := by
  obtain ⟨m, b, hb⟩ := exists_points hP o
  have hpos := hP.1
  have key : ∀ i j, 2 * P i j = (‖b i - b j‖ ^ 2 + P i i / P o i ^ 2 + P j j / P o j ^ 2) *
      (P o i * P o j) := fun i j => by
    rw [← hb]; have := (hpos o i).ne'; have := (hpos o j).ne'; field_simp
  set r : Fin s → ℝ := fun i => P (c i) (c i) / P o (c i) ^ 2 with hr
  have hr0 : ∀ i, 0 ≤ r i := fun i => div_nonneg (hpos _ _).le (sq_nonneg _)
  let A : Fin s → Sp m s := fun i =>
    WithLp.toLp 2 (Sum.elim (fun k => b (c i) k) (fun k => if k = i then √(r i) else 0))
  let B : Fin s → Sp m s := fun j => WithLp.toLp 2 (Sum.elim (fun k => b (e j) k) (fun _ => 0))
  have : Nonempty (Fin m ⊕ Fin s) := ⟨Sum.inr ⟨0, hs⟩⟩
  have hsq : ∀ i, √(r i) ^ 2 = r i := fun i => Real.sq_sqrt (hr0 i)
  refine ⟨Sp m s, inferInstance, inferInstance, inferInstance, A, B,
    fun j => P (e j) (e j) / P o (e j) ^ 2, fun j => div_pos (hpos _ _) (pow_pos (hpos _ _) 2),
    fun i k hik => ?_, fun i j => ?_, fun j l => ?_, fun j => ?_⟩
  · rw [key]
    congr 1
    simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, A, PiLp.sub_apply,
      Sum.elim_inl, Sum.elim_inr]
    have : ∑ x, ((if x = i then √(r i) else 0) - if x = k then √(r k) else 0) ^ 2 =
        r i + r k := by
      have : ∀ x, ((if x = i then √(r i) else 0) - if x = k then √(r k) else 0) ^ 2 =
          (if x = i then r i else 0) + if x = k then r k else 0 := fun x => by
        by_cases h1 : x = i
        · subst h1; simp [hik, hsq]
        · by_cases h2 : x = k
          · subst h2; simp [h1, hsq]
          · simp [h1, h2]
      simp [this, sum_add_distrib]
    rw [this]; simp only [hr]; ring
  · rw [key]
    congr 1
    simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, A, B, PiLp.sub_apply,
      Sum.elim_inl, Sum.elim_inr, sub_zero]
    have : ∑ x, (if x = i then √(r i) else 0) ^ 2 = r i := by simp [ite_pow, hsq]
    rw [this]
  · rw [key]
    congr 1
    simp only [pairing, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, B, PiLp.sub_apply,
      Sum.elim_inl, Sum.elim_inr, sub_zero]
    simp
  · have := (hpos o (e j)).ne'; field_simp

/-- The bound for `u_s`, `s = 3`, for a list of indices with possible repetitions. -/
theorem lists_three {P : Matrix n n ℝ} (hP : PosLorentzian P) (c : Fin 4 → n) (e : Fin 3 → n) :
    (P (c 0) (c 1) * P (c 0) (c 2) * P (c 0) (c 3) * P (c 1) (c 2) * P (c 1) (c 3) *
      P (c 2) (c 3)) * (P (e 0) (e 0) * P (e 1) (e 1) * P (e 2) (e 2) * P (e 0) (e 1) *
      P (e 0) (e 2) * P (e 1) (e 2)) < 8 * ∏ i, ∏ j, P (c i) (e j) := by
  obtain ⟨E, _, _, _, a, b, q, hq, h1, h2, h3, h4⟩ :=
    exists_config hP (c 0) (by norm_num) (fun k : Fin 3 => c k.succ) e
  have h := three a b q hq
  have hpos := hP.1
  have hsym : ∀ i j, P i j = P j i := fun i j => by simpa using hP.2.choose.apply j i
  have a1 : 2 * P (c 2) (c 1) = ‖a 1 - a 0‖ ^ 2 *
      (P (c 0) (c 2) * P (c 0) (c 1)) := h1 1 0 (by decide)
  have a2 : 2 * P (c 3) (c 1) = ‖a 2 - a 0‖ ^ 2 *
      (P (c 0) (c 3) * P (c 0) (c 1)) := h1 2 0 (by decide)
  have a3 : 2 * P (c 3) (c 2) = ‖a 2 - a 1‖ ^ 2 *
      (P (c 0) (c 3) * P (c 0) (c 2)) := h1 2 1 (by decide)
  simp only [Fin.prod_univ_three, Fin.prod_univ_four] at h ⊢
  rw [hsym (c 1) (c 2), hsym (c 1) (c 3), hsym (c 2) (c 3)]
  have b1 : ∀ j, 2 * P (c 1) (e j) = (‖a 0 - b j‖ ^ 2 + q j) *
      (P (c 0) (c 1) * P (c 0) (e j)) := fun j => h2 0 j
  have b2 : ∀ j, 2 * P (c 2) (e j) = (‖a 1 - b j‖ ^ 2 + q j) *
      (P (c 0) (c 2) * P (c 0) (e j)) := fun j => h2 1 j
  have b3 : ∀ j, 2 * P (c 3) (e j) = (‖a 2 - b j‖ ^ 2 + q j) *
      (P (c 0) (c 3) * P (c 0) (e j)) := fun j => h2 2 j
  have d1 := hpos (c 0) (c 1)
  have d2 := hpos (c 0) (c 2)
  have d3 := hpos (c 0) (c 3)
  have d4 := hpos (c 0) (e 0)
  have d5 := hpos (c 0) (e 1)
  have d6 := hpos (c 0) (e 2)
  have hD : 0 < (P (c 0) (c 1) * P (c 0) (c 2) * P (c 0) (c 3)) ^ 3 *
      (P (c 0) (e 0) * P (c 0) (e 1) * P (c 0) (e 2)) ^ 4 := by positivity
  have h' := mul_lt_mul_of_pos_right h hD
  refine lt_of_mul_lt_mul_left (a := 64) ?_ (by norm_num)
  calc _ = (P (c 0) (c 1) * P (c 0) (c 2) * P (c 0) (c 3)) * ((2 * P (c 2) (c 1)) *
        (2 * P (c 3) (c 1)) * (2 * P (c 3) (c 2))) * (P (e 0) (e 0) * P (e 1) (e 1) *
        P (e 2) (e 2)) * ((2 * P (e 0) (e 1)) * (2 * P (e 0) (e 2)) * (2 * P (e 1) (e 2))) := by
        ring
    _ = _ := by rw [a1, a2, a3, h3, h3, h3, h4, h4, h4]; ring
    _ < _ := h'
    _ = (P (c 0) (e 0) * P (c 0) (e 1) * P (c 0) (e 2)) *
        ((2 * P (c 1) (e 0)) * (2 * P (c 1) (e 1)) * (2 * P (c 1) (e 2))) *
        ((2 * P (c 2) (e 0)) * (2 * P (c 2) (e 1)) * (2 * P (c 2) (e 2))) *
        ((2 * P (c 3) (e 0)) * (2 * P (c 3) (e 1)) * (2 * P (c 3) (e 2))) := by
        simp only [b1, b2, b3]
        ring
    _ = _ := by ring

theorem lists_two {P : Matrix n n ℝ} (hP : PosLorentzian P) (c : Fin 3 → n) (e : Fin 2 → n) :
    (P (c 0) (c 1) * P (c 0) (c 2) * P (c 1) (c 2)) *
      (P (e 0) (e 0) * P (e 1) (e 1) * P (e 0) (e 1)) ≤ 4 * ∏ i, ∏ j, P (c i) (e j) := by
  obtain ⟨E, _, _, _, a, b, q, hq, h1, h2, h3, h4⟩ :=
    exists_config hP (c 0) (by norm_num) (fun k : Fin 2 => c k.succ) e
  have h := two a b q hq
  have hpos := hP.1
  have hsym : ∀ i j, P i j = P j i := fun i j => by simpa using hP.2.choose.apply j i
  have a1 : 2 * P (c 2) (c 1) = ‖a 1 - a 0‖ ^ 2 *
      (P (c 0) (c 2) * P (c 0) (c 1)) := h1 1 0 (by decide)
  simp only [Fin.prod_univ_two, Fin.prod_univ_three] at h ⊢
  rw [hsym (c 1) (c 2)]
  have b1 : ∀ j, 2 * P (c 1) (e j) = (‖a 0 - b j‖ ^ 2 + q j) *
      (P (c 0) (c 1) * P (c 0) (e j)) := fun j => h2 0 j
  have b2 : ∀ j, 2 * P (c 2) (e j) = (‖a 1 - b j‖ ^ 2 + q j) *
      (P (c 0) (c 2) * P (c 0) (e j)) := fun j => h2 1 j
  have d1 := hpos (c 0) (c 1)
  have d2 := hpos (c 0) (c 2)
  have d4 := hpos (c 0) (e 0)
  have d5 := hpos (c 0) (e 1)
  have hD : 0 < (P (c 0) (c 1) * P (c 0) (c 2)) ^ 2 *
      (P (c 0) (e 0) * P (c 0) (e 1)) ^ 3 := by positivity
  have h' := mul_le_mul_of_nonneg_right h hD.le
  refine le_of_mul_le_mul_left (a := 4) ?_ (by norm_num)
  calc _ = (P (c 0) (c 1) * P (c 0) (c 2)) * (2 * P (c 2) (c 1)) *
        (P (e 0) (e 0) * P (e 1) (e 1)) * (2 * P (e 0) (e 1)) := by ring
    _ = _ := by rw [a1, h3, h4, h4]; ring
    _ ≤ _ := h'
    _ = (P (c 0) (e 0) * P (c 0) (e 1)) * ((2 * P (c 1) (e 0)) * (2 * P (c 1) (e 1))) *
        ((2 * P (c 2) (e 0)) * (2 * P (c 2) (e 1))) := by
        simp only [b1, b2]
        ring
    _ = _ := by ring

theorem lists_one {P : Matrix n n ℝ} (hP : PosLorentzian P) (c : Fin 2 → n) (e : Fin 1 → n) :
    P (c 0) (c 1) * P (e 0) (e 0) ≤ 2 * (P (c 0) (e 0) * P (c 1) (e 0)) := by
  obtain ⟨E, _, _, _, a, b, q, hq, h1, h2, h3, h4⟩ :=
    exists_config hP (c 0) (by norm_num) (fun k : Fin 1 => c k.succ) e
  have b1 : 2 * P (c 1) (e 0) = (‖a 0 - b 0‖ ^ 2 + q 0) * (P (c 0) (c 1) * P (c 0) (e 0)) := h2 0 0
  have d1 := hP.1 (c 0) (c 1)
  have d2 := hP.1 (c 0) (e 0)
  calc _ = q 0 * (P (c 0) (c 1) * P (c 0) (e 0) ^ 2) := by rw [h4]; ring
    _ ≤ (‖a 0 - b 0‖ ^ 2 + q 0) * (P (c 0) (c 1) * P (c 0) (e 0) ^ 2) :=
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ‖a 0 - b 0‖]) (by positivity)
    _ = P (c 0) (e 0) * (2 * P (c 1) (e 0)) := by rw [b1]; ring
    _ = _ := by ring

/-- For lists with three negative indices, the ratio is the quotient bounded in `lists_three`. -/
theorem ratio_three [LinearOrder n] {h : n → ℤ} {c : Fin 4 → n} {e : Fin 3 → n}
    (hce : Lists h c e) {P : Matrix n n ℝ} (hP : PosLorentzian P) :
    ratio h P = (P (c 0) (c 1) * P (c 0) (c 2) * P (c 0) (c 3) * P (c 1) (c 2) * P (c 1) (c 3) *
      P (c 2) (c 3)) * (P (e 0) (e 0) * P (e 1) (e 1) * P (e 2) (e 2) * P (e 0) (e 1) *
      P (e 0) (e 2) * P (e 1) (e 2)) / ∏ i, ∏ j, P (c i) (e j) := by
  obtain ⟨h0, h1⟩ := two_log_ratio hce hP
  replace h1 : 2 * Real.log (ratio h P) =
      ∑ k : Fin 4, ∑ l : Fin 4, Real.log (P (c k) (c l)) +
        ∑ k, ∑ l, Real.log (P (e k) (e l)) - 2 * ∑ k : Fin 4, ∑ l, Real.log (P (c k) (e l)) -
        ∑ k : Fin 4, Real.log (P (c k) (c k)) + ∑ k, Real.log (P (e k) (e k)) := h1
  have hpos := hP.1
  have hsym : ∀ i j, P i j = P j i := fun i j => by simpa using hP.2.choose.apply j i
  have hne : ∀ i j, P i j ≠ 0 := fun i j => (hpos i j).ne'
  have hl : ∀ i j, Real.log (P i j) = Real.log (P j i) := fun i j => by rw [hsym]
  simp only [Fin.prod_univ_three, Fin.prod_univ_four]
  refine Real.log_injOn_pos (Set.mem_Ioi.2 h0) (Set.mem_Ioi.2 ?_) ?_
  · refine div_pos ?_ ?_ <;> repeat' first | exact hpos _ _ | apply mul_pos
  · simp only [Fin.sum_univ_three, Fin.sum_univ_four] at h1
    rw [Real.log_div (by simp [hne]) (by simp [hne])]
    simp only [Real.log_mul, hne, ne_eq, mul_eq_zero, or_self, not_false_eq_true]
    linarith [hl (c 1) (c 0), hl (c 2) (c 0), hl (c 3) (c 0), hl (c 2) (c 1), hl (c 3) (c 1),
      hl (c 3) (c 2), hl (e 1) (e 0), hl (e 2) (e 0), hl (e 2) (e 1)]

theorem ratio_lt_eight [LinearOrder n] {h : n → ℤ} {c : Fin 4 → n} {e : Fin 3 → n}
    (hce : Lists h c e) {P : Matrix n n ℝ} (hP : PosLorentzian P) : ratio h P < 8 := by
  rw [ratio_three hce hP, div_lt_iff₀ (prod_pos fun i _ => prod_pos fun j _ => hP.1 _ _)]
  exact lists_three hP c e

theorem ratio_le_two_pow [LinearOrder n] {h : n → ℤ} {s : ℕ} (hs : s ≤ 3) {c : Fin (s + 1) → n}
    {e : Fin s → n} (hce : Lists h c e) {P : Matrix n n ℝ} (hP : PosLorentzian P) :
    ratio h P ≤ 2 ^ s := by
  have hpos := hP.1
  have hsym : ∀ i j, P i j = P j i := fun i j => by simpa using hP.2.choose.apply j i
  have hne : ∀ i j, P i j ≠ 0 := fun i j => (hpos i j).ne'
  have hl : ∀ i j, Real.log (P i j) = Real.log (P j i) := fun i j => by rw [hsym]
  interval_cases s
  · obtain ⟨h0, h1⟩ := two_log_ratio hce hP
    replace h1 : 2 * Real.log (ratio h P) =
        ∑ k : Fin 1, ∑ l : Fin 1, Real.log (P (c k) (c l)) +
          ∑ k, ∑ l, Real.log (P (e k) (e l)) - 2 * ∑ k : Fin 1, ∑ l, Real.log (P (c k) (e l)) -
          ∑ k : Fin 1, Real.log (P (c k) (c k)) + ∑ k, Real.log (P (e k) (e k)) := h1
    refine (Real.log_le_log_iff h0 (by norm_num)).1 ?_
    simp only [Fin.sum_univ_one, univ_eq_empty, sum_empty] at h1
    rw [pow_zero, Real.log_one]; linarith
  · obtain ⟨h0, h1⟩ := two_log_ratio hce hP
    replace h1 : 2 * Real.log (ratio h P) =
        ∑ k : Fin 2, ∑ l : Fin 2, Real.log (P (c k) (c l)) +
          ∑ k, ∑ l, Real.log (P (e k) (e l)) - 2 * ∑ k : Fin 2, ∑ l, Real.log (P (c k) (e l)) -
          ∑ k : Fin 2, Real.log (P (c k) (c k)) + ∑ k, Real.log (P (e k) (e k)) := h1
    refine (Real.log_le_log_iff h0 (by norm_num)).1 ?_
    have h2 := Real.log_le_log (mul_pos (hpos _ _) (hpos _ _)) (lists_one hP c e)
    simp only [Real.log_mul, hne, ne_eq, mul_eq_zero, or_self, not_false_eq_true,
      OfNat.ofNat_ne_zero] at h2
    simp only [Fin.sum_univ_two, Fin.sum_univ_one] at h1
    rw [pow_one]
    linarith [hl (c 1) (c 0)]
  · obtain ⟨h0, h1⟩ := two_log_ratio hce hP
    replace h1 : 2 * Real.log (ratio h P) =
        ∑ k : Fin 3, ∑ l : Fin 3, Real.log (P (c k) (c l)) +
          ∑ k, ∑ l, Real.log (P (e k) (e l)) - 2 * ∑ k : Fin 3, ∑ l, Real.log (P (c k) (e l)) -
          ∑ k : Fin 3, Real.log (P (c k) (c k)) + ∑ k, Real.log (P (e k) (e k)) := h1
    refine (Real.log_le_log_iff h0 (by norm_num)).1 ?_
    have h2 := Real.log_le_log
      (by repeat' first | exact hpos _ _ | apply mul_pos) (lists_two hP c e)
    simp only [Fin.prod_univ_two, Fin.prod_univ_three] at h2
    simp only [Real.log_mul, hne, ne_eq, mul_eq_zero, or_self, not_false_eq_true,
      OfNat.ofNat_ne_zero] at h2
    simp only [Fin.sum_univ_two, Fin.sum_univ_three] at h1
    norm_num
    linarith [hl (c 1) (c 0), hl (c 2) (c 0), hl (c 2) (c 1), hl (e 1) (e 0)]
  · exact (ratio_lt_eight hce hP).le.trans (by norm_num)

/-- **Conjecture 1.6 of Tang and Wang for negative mass at most three**, in every order. -/
theorem ratio_le_of_negMass_le_three [LinearOrder n] (h : n → ℤ) (h1 : ∑ i, h i = 1)
    (h3 : negMass h ≤ 3) (P : Matrix n n ℝ) (hP : PosLorentzian P) :
    ratio h P ≤ 2 ^ negMass h ∧ ratio h P ≤ (2 : ℝ) ^ degree h := by
  obtain ⟨c, e, hce⟩ := exists_lists h1
  have := ratio_le_two_pow h3 hce hP
  refine ⟨this, this.trans ?_⟩
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_degree h1)

theorem lists_u₃ : Lists u₃ ![0, 1, 2, 3] ![4, 5, 6] := by
  intro f
  simp [u₃, Fin.sum_univ_succ]
  ring

/-- The bound for seven indices is strict. -/
theorem ratio_u₃_lt (P : Matrix (Fin 7) (Fin 7) ℝ) (hP : PosLorentzian P) : ratio u₃ P < 8 :=
  ratio_lt_eight lists_u₃ hP

end HypermetricLorentzian
