import Mathlib

/-!
# The subset-sum formula for the Bezoutian of an elementary symmetric polynomial

For a family `x : ι → R` write `E a x` for the elementary symmetric sum of degree `a`, and
`F a J x` for the same sum restricted to subsets disjoint from `J`. If `x i - y i = d` for
every `i`, then

`E (a+1) x * E a y - E a x * E (a+1) y = d * ∑ J ≠ ∅, F a J x * F a J y / choose (|ι| - a) |J|`.

Every weight is a nonnegative rational number.
-/

open Finset

namespace DerivativeDiscriminants

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]

/-- Elementary symmetric sum of degree `a`. -/
def E (a : ℕ) (x : ι → R) : R := ∑ A ∈ powersetCard a (univ : Finset ι), ∏ i ∈ A, x i

/-- Elementary symmetric sum of degree `a` in the variables outside `J`. -/
def F (a : ℕ) (J : Finset ι) (x : ι → R) : R :=
  ∑ A ∈ powersetCard a (univ : Finset ι) with Disjoint J A, ∏ i ∈ A, x i

lemma sum_choose_div_choose (q N : ℕ) (h : q ≤ N) :
    ∑ j ∈ range (q + 1), (q.choose j : ℚ) / (N.choose j) = (N + 1) / (N + 1 - q) := by
  induction q generalizing N with
  | zero => simp; field_simp
  | succ q ih =>
    obtain ⟨N, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have h' : q ≤ N := by omega
    have hq : (q : ℚ) ≤ N := by exact_mod_cast h'
    have step : ∀ j ∈ range (q + 1), ((q + 1).choose (j + 1) : ℚ) / ((N + 1).choose (j + 1)) =
        ((q + 1 : ℚ) / (N + 1)) * ((q.choose j : ℚ) / (N.choose j)) := by
      intro j hj
      have hj' : j ≤ N := by have := mem_range.1 hj; omega
      have e1 : ((q : ℚ) + 1) * q.choose j = (q + 1).choose (j + 1) * (j + 1) := by
        exact_mod_cast Nat.add_one_mul_choose_eq q j
      have e2 : ((N : ℚ) + 1) * N.choose j = (N + 1).choose (j + 1) * (j + 1) := by
        exact_mod_cast Nat.add_one_mul_choose_eq N j
      have p1 : (N.choose j : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj').ne'
      have p2 : ((N + 1).choose (j + 1) : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (by omega : j + 1 ≤ N + 1)).ne'
      have p3 : (j : ℚ) + 1 ≠ 0 := by positivity
      have p4 : (N : ℚ) + 1 ≠ 0 := by positivity
      rw [div_mul_div_comm, e1, e2, mul_div_mul_right _ _ p3]
    rw [sum_range_succ', sum_congr rfl step, ← mul_sum, ih N h']
    have p5 : (N : ℚ) + 1 - q ≠ 0 := by linarith
    have p4 : (N : ℚ) + 1 ≠ 0 := by positivity
    push_cast
    have p6 : (N : ℚ) + 1 + 1 - (q + 1) ≠ 0 := by intro h; apply p5; linarith
    simp only [Nat.choose_zero_right, Nat.cast_one, div_one]
    field_simp
    ring

omit [Fintype ι] in
/-- The total weight of the nonempty subsets of `U`. -/
lemma sum_weight (U : Finset ι) (N : ℕ) (h : #U ≤ N) :
    ∑ J ∈ U.powerset with J.Nonempty, (1 / (N.choose #J) : ℚ) = #U / (N + 1 - #U) := by
  have h1 := sum_powerset_apply_card (fun j => (1 / (N.choose j) : ℚ)) (x := U)
  have h2 := sum_choose_div_choose #U N h
  have h3 : ∑ J ∈ U.powerset, (1 / (N.choose #J) : ℚ) = (N + 1) / (N + 1 - #U) := by
    rw [h1, ← h2]
    exact sum_congr rfl fun j _ => by rw [nsmul_eq_mul]; ring
  have h4 : ∑ J ∈ U.powerset with ¬ J.Nonempty, (1 / (N.choose #J) : ℚ) = 1 := by
    have : U.powerset.filter (fun J => ¬ J.Nonempty) = {∅} := by
      ext J; simp only [mem_filter, mem_powerset, not_nonempty_iff_eq_empty, mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨by simp [h], h⟩⟩
    rw [this]; simp
  have h5 := sum_filter_add_sum_filter_not U.powerset (fun J => J.Nonempty)
    (fun J => (1 / (N.choose #J) : ℚ))
  have hN : (#U : ℚ) ≤ N := by exact_mod_cast h
  have p : (N : ℚ) + 1 - #U ≠ 0 := by linarith
  rw [h4, h3] at h5
  rw [eq_sub_of_add_eq h5]
  field_simp
  ring

variable [Algebra ℚ R]

/-- Every subset of size `a + 1` arises from its elements outside `B` with total weight one. -/
lemma insert_sum (a : ℕ) (B : Finset ι) (hB : #B = a) (g : Finset ι → R) :
    ∑ A ∈ powersetCard a univ, ∑ i ∈ (A ∪ B)ᶜ,
      algebraMap ℚ R (1 / (#(A \ B) + 1)) * g (insert i A) =
    ∑ A ∈ powersetCard (a + 1) univ, g A := by
  have h : ∀ A ∈ powersetCard (a + 1) (univ : Finset ι),
      g A = ∑ _i ∈ A \ B, algebraMap ℚ R (1 / #(A \ B)) * g A := by
    intro A hA
    have hA' := (mem_powersetCard.1 hA).2
    have : 0 < #(A \ B) := by have := le_card_sdiff B A; omega
    have h0 : (#(A \ B) : ℚ) ≠ 0 := by exact_mod_cast this.ne'
    rw [sum_const, nsmul_eq_mul, ← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul,
      mul_one_div_cancel h0, map_one, one_mul]
  rw [sum_congr rfl h, sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => ⟨insert p.2 p.1, p.2⟩) (fun p _ => ⟨p.1.erase p.2, p.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨A, i⟩ h
    simp only [mem_sigma, mem_powersetCard, subset_univ, true_and, mem_compl, mem_union,
      not_or, mem_sdiff, mem_insert_self] at h ⊢
    exact ⟨by rw [card_insert_of_notMem h.2.1, h.1], h.2.2⟩
  · rintro ⟨A, i⟩ h
    simp only [mem_sigma, mem_powersetCard, subset_univ, true_and, mem_compl, mem_union,
      not_or, mem_sdiff] at h ⊢
    exact ⟨by rw [card_erase_of_mem h.2.1, h.1]; rfl, by simp, h.2.2⟩
  · rintro ⟨A, i⟩ h
    simp only [mem_sigma, mem_compl, mem_union, not_or] at h
    simp [erase_insert h.2.1]
  · rintro ⟨A, i⟩ h
    simp only [mem_sigma, mem_sdiff] at h
    simp [insert_erase h.2.1]
  · rintro ⟨A, i⟩ h
    simp only [mem_sigma, mem_compl, mem_union, not_or] at h
    have : #(insert i A \ B) = #(A \ B) + 1 := by
      rw [insert_sdiff_of_notMem _ h.2.2, card_insert_of_notMem]
      simp [h.2.1]
    simp [this]

/-- The subset-sum formula. -/
theorem bezoutian_identity (a : ℕ) (x y : ι → R) (d : R) (hd : ∀ i, x i - y i = d) :
    E (a + 1) x * E a y - E a x * E (a + 1) y =
      d * ∑ J : Finset ι with J.Nonempty,
        algebraMap ℚ R (1 / ((Fintype.card ι - a).choose #J)) * (F a J x * F a J y) := by
  set P := powersetCard a (univ : Finset ι) with hP
  -- Collect the coefficient of each pair of monomials.
  have coeff : ∀ A ∈ P, ∀ B ∈ P,
      ∑ J : Finset ι with J.Nonempty, (if Disjoint J A ∧ Disjoint J B then
        algebraMap ℚ R (1 / ((Fintype.card ι - a).choose #J)) else 0) =
      algebraMap ℚ R (#(A ∪ B)ᶜ / (#(A \ B) + 1)) := by
    intro A hA B hB
    have hA' := (mem_powersetCard.1 hA).2
    have hB' := (mem_powersetCard.1 hB).2
    have hs : (univ.filter fun J : Finset ι => J.Nonempty).filter
        (fun J => Disjoint J A ∧ Disjoint J B) = (A ∪ B)ᶜ.powerset.filter (·.Nonempty) := by
      ext J
      simp only [mem_filter, mem_univ, true_and, mem_powerset]
      rw [← disjoint_union_right, le_compl_iff_disjoint_right.symm]
      exact and_comm
    have hu : #(A ∪ B)ᶜ + #(A ∪ B) = Fintype.card ι := by rw [add_comm]; exact card_add_card_compl _
    have hv : #(A \ B) + #B = #(A ∪ B) := card_sdiff_add_card A B
    rw [← sum_filter, hs, ← map_sum, sum_weight _ _ (by omega)]
    congr 2
    have : Fintype.card ι - a = #(A ∪ B)ᶜ + #(A \ B) := by omega
    rw [this]; push_cast; ring
  have expand : ∑ J : Finset ι with J.Nonempty,
        algebraMap ℚ R (1 / ((Fintype.card ι - a).choose #J)) * (F a J x * F a J y) =
      ∑ A ∈ P, ∑ B ∈ P, algebraMap ℚ R (#(A ∪ B)ᶜ / (#(A \ B) + 1)) *
        ((∏ i ∈ A, x i) * ∏ i ∈ B, y i) := by
    have : ∀ J : Finset ι,
        algebraMap ℚ R (1 / ((Fintype.card ι - a).choose #J)) * (F a J x * F a J y) =
        ∑ A ∈ P, ∑ B ∈ P, (if Disjoint J A ∧ Disjoint J B then
          algebraMap ℚ R (1 / ((Fintype.card ι - a).choose #J)) else 0) *
          ((∏ i ∈ A, x i) * ∏ i ∈ B, y i) := by
      intro J
      rw [F, F, sum_filter, sum_filter, sum_mul_sum, mul_sum]
      refine sum_congr rfl fun A _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun B _ => ?_
      by_cases h1 : Disjoint J A <;> by_cases h2 : Disjoint J B <;> simp [h1, h2]
    rw [sum_congr rfl fun J _ => this J, sum_comm]
    refine sum_congr rfl fun A hA => ?_
    rw [sum_comm]
    refine sum_congr rfl fun B hB => ?_
    rw [← sum_mul, coeff A hA B hB]
  -- Distribute `d` over the indices outside `A ∪ B`.
  have split : ∀ A ∈ P, ∀ B ∈ P, d * (algebraMap ℚ R (#(A ∪ B)ᶜ / (#(A \ B) + 1)) *
        ((∏ i ∈ A, x i) * ∏ i ∈ B, y i)) =
      (∑ i ∈ (A ∪ B)ᶜ, algebraMap ℚ R (1 / (#(A \ B) + 1)) * ∏ j ∈ insert i A, x j) *
        (∏ i ∈ B, y i) -
      (∑ i ∈ (B ∪ A)ᶜ, algebraMap ℚ R (1 / (#(B \ A) + 1)) * ∏ j ∈ insert i B, y j) *
        (∏ i ∈ A, x i) := by
    intro A hA B hB
    have hc : #(B \ A) = #(A \ B) := by
      have hA' := (mem_powersetCard.1 hA).2
      have hB' := (mem_powersetCard.1 hB).2
      have h1 := card_sdiff_add_card A B
      have h2 := card_sdiff_add_card B A
      rw [union_comm] at h2; omega
    rw [hc, union_comm B A, sum_mul, sum_mul, ← sum_sub_distrib]
    have : ∀ i ∈ (A ∪ B)ᶜ,
        algebraMap ℚ R (1 / (#(A \ B) + 1)) * (∏ j ∈ insert i A, x j) * (∏ i ∈ B, y i) -
        algebraMap ℚ R (1 / (#(A \ B) + 1)) * (∏ j ∈ insert i B, y j) * (∏ i ∈ A, x i) =
        algebraMap ℚ R (1 / (#(A \ B) + 1)) * (d * ((∏ i ∈ A, x i) * ∏ i ∈ B, y i)) := by
      intro i hi
      simp only [mem_compl, mem_union, not_or] at hi
      rw [prod_insert hi.1, prod_insert hi.2, ← hd i]; ring
    have hw : algebraMap ℚ R (#(A ∪ B)ᶜ / (#(A \ B) + 1)) =
        algebraMap ℚ R (#(A ∪ B)ᶜ) * algebraMap ℚ R (1 / (#(A \ B) + 1)) := by
      rw [← map_mul, mul_one_div]
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul, ← map_natCast (algebraMap ℚ R), hw]
    ring
  rw [expand, mul_sum]
  simp_rw [mul_sum]
  rw [sum_congr rfl fun A hA => sum_congr rfl fun B hB => split A hA B hB]
  simp_rw [sum_sub_distrib]
  congr 1
  · rw [sum_comm, E, E, mul_sum]
    refine sum_congr rfl fun B hB => ?_
    rw [← sum_mul, insert_sum a B (mem_powersetCard.1 hB).2 fun A => ∏ j ∈ A, x j]
  · rw [E, E, sum_mul]
    refine sum_congr rfl fun A hA => ?_
    rw [← sum_mul, insert_sum a A (mem_powersetCard.1 hA).2 fun B => ∏ j ∈ B, y j, mul_comm]

end DerivativeDiscriminants
