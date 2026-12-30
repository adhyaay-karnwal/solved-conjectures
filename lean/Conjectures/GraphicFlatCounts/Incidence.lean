import Mathlib

/-! Lemma 2: a set of points of the affine plane over `ZMod p` meets many lines. -/

namespace GraphicFlatCounts

open Finset

/-- Expansion of a relation with degree `p` and codegree at most one. -/
theorem expansion {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (R : X → Y → Prop) [∀ x y, Decidable (R x y)] (p : ℕ)
    (hdeg : ∀ x, #{y | R x y} = p)
    (hco : ∀ x x', x ≠ x' → #{y | R x y ∧ R x' y} ≤ 1) (T : Finset X) :
    #T * p ^ 2 ≤ #{y | ∃ x ∈ T, R x y} * (#T + p) := by
  classical
  set N : Finset Y := {y | ∃ x ∈ T, R x y} with hN
  let d : Y → ℕ := fun y => #{x ∈ T | R x y}
  have hd : ∀ y, d y = ∑ x ∈ T, if R x y then 1 else 0 := fun y =>
    Finset.card_filter _ _
  have h1 : ∑ y ∈ N, d y = #T * p := by
    have : ∑ y ∈ N, d y = ∑ y, d y := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro y _ hy
      simp only [d, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx hR
      exact hy (by simp [hN]; exact ⟨x, hx, hR⟩)
    rw [this]
    simp_rw [hd]
    rw [Finset.sum_comm]
    simp_rw [← Finset.card_filter, hdeg]
    simp
  have h2 : ∑ y ∈ N, d y ^ 2 ≤ #T * (#T + p) := by
    calc ∑ y ∈ N, d y ^ 2 ≤ ∑ y, d y ^ 2 :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = ∑ x ∈ T, ∑ x' ∈ T, #{y | R x y ∧ R x' y} := by
          simp_rw [hd, sq, Finset.sum_mul_sum, Finset.card_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y _ => ?_
          by_cases h : R x y <;> by_cases h' : R x' y <;> simp [h, h']
      _ ≤ ∑ x ∈ T, ∑ x' ∈ T, (1 + if x = x' then p else 0) := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun x' _ => ?_
          by_cases h : x = x'
          · subst h; simp [hdeg]
          · simpa [h] using hco x x' h
      _ = #T * (#T + p) := by
          simp [Finset.sum_add_distrib, mul_add]
  have h3 : (∑ y ∈ N, d y) ^ 2 ≤ #N * ∑ y ∈ N, d y ^ 2 := sq_sum_le_card_mul_sum_sq
  rw [h1] at h3
  rcases Nat.eq_zero_or_pos (#T) with h0 | h0
  · simp [h0]
  · have h4 : #T * (#T * p ^ 2) ≤ #T * (#N * (#T + p)) := by
      calc #T * (#T * p ^ 2) = (#T * p) ^ 2 := by ring
        _ ≤ #N * ∑ y ∈ N, d y ^ 2 := h3
        _ ≤ #N * (#T * (#T + p)) := Nat.mul_le_mul_left _ h2
        _ = #T * (#N * (#T + p)) := by ring
    exact Nat.le_of_mul_le_mul_left h4 h0

variable (p : ℕ) [Fact p.Prime]

/-- The point `x = (u, v)` lies on the line `y = (a, b)` with equation `v = a u + b`. -/
def Inc (x y : ZMod p × ZMod p) : Prop := x.2 = y.1 * x.1 + y.2

instance : ∀ x y, Decidable (Inc p x y) := fun x y => by unfold Inc; infer_instance

theorem inc_deg (x : ZMod p × ZMod p) : #{y | Inc p x y} = p := by
  have : ({y | Inc p x y} : Finset (ZMod p × ZMod p)) =
      Finset.univ.image (fun a : ZMod p => (a, x.2 - a * x.1)) := by
    ext ⟨a, b⟩
    rw [Finset.mem_filter_univ]
    simp only [Inc, mem_univ, true_and, mem_image, Prod.mk.injEq, exists_eq_left]
    constructor <;> intro h
    · rw [h]; ring
    · rw [← h]; ring
  rw [this, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]
  simp [ZMod.card]

theorem inc_deg' (y : ZMod p × ZMod p) : #{x | Inc p x y} = p := by
  have : ({x | Inc p x y} : Finset (ZMod p × ZMod p)) =
      Finset.univ.image (fun u : ZMod p => (u, y.1 * u + y.2)) := by
    ext ⟨u, v⟩
    rw [Finset.mem_filter_univ]
    simp only [Inc, mem_univ, true_and, mem_image, Prod.mk.injEq, exists_eq_left]
    exact eq_comm
  rw [this, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]
  simp [ZMod.card]

theorem inc_unique {x x' y y' : ZMod p × ZMod p} (h1 : Inc p x y) (h2 : Inc p x y')
    (h3 : Inc p x' y) (h4 : Inc p x' y') : x = x' ∨ y = y' := by
  obtain ⟨u, v⟩ := x
  obtain ⟨u', v'⟩ := x'
  obtain ⟨a, b⟩ := y
  obtain ⟨a', b'⟩ := y'
  simp only [Inc] at *
  have h : (a - a') * (u - u') = 0 := by linear_combination -h1 + h2 + h3 - h4
  rcases mul_eq_zero.1 h with h | h
  · right
    have ha : a = a' := sub_eq_zero.1 h
    subst ha
    simp only [Prod.mk.injEq, true_and]
    linear_combination -h1 + h2
  · left
    have hu : u = u' := sub_eq_zero.1 h
    subst hu
    simp only [Prod.mk.injEq, true_and]
    rw [h1, h3]

theorem inc_codeg (x x' : ZMod p × ZMod p) (h : x ≠ x') :
    #{y | Inc p x y ∧ Inc p x' y} ≤ 1 := by
  refine Finset.card_le_one.2 fun y hy y' hy' => ?_
  simp only [mem_filter, mem_univ, true_and] at hy hy'
  exact (inc_unique p hy.1 hy'.1 hy.2 hy'.2).resolve_left h

theorem inc_codeg' (y y' : ZMod p × ZMod p) (h : y ≠ y') :
    #{x | Inc p x y ∧ Inc p x y'} ≤ 1 := by
  refine Finset.card_le_one.2 fun x hx x' hx' => ?_
  simp only [mem_filter, mem_univ, true_and] at hx hx'
  exact (inc_unique p hx.1 hx.2 hx'.1 hx'.2).resolve_right h

/-- The incidence relation, read in either direction. -/
def Inc' (b : Bool) (x y : ZMod p × ZMod p) : Prop := if b then Inc p x y else Inc p y x

instance : ∀ b x y, Decidable (Inc' p b x y) := fun b x y => by unfold Inc'; infer_instance

theorem inc_expansion (b : Bool) (T : Finset (ZMod p × ZMod p)) :
    #T * p ^ 2 ≤ #{y | ∃ x ∈ T, Inc' p b x y} * (#T + p) := by
  cases b
  · exact expansion (fun x y => Inc p y x) p (inc_deg' p) (inc_codeg' p) T
  · exact expansion (fun x y => Inc p x y) p (inc_deg p) (inc_codeg p) T

end GraphicFlatCounts
