import Conjectures.HypermetricLorentzian.Defs

/-! Integer weights as signed lists of indices, and the ratio as a quotient of products. -/

namespace HypermetricLorentzian

open Finset

variable {n : Type*} [Fintype n] [DecidableEq n] {s : ℕ}

/-- `h` counts the indices in the list `c` minus those in the list `e`. -/
def Lists (h : n → ℤ) {s : ℕ} (c : Fin (s + 1) → n) (e : Fin s → n) : Prop :=
  ∀ f : n → ℝ, ∑ k, f (c k) - ∑ k, f (e k) = ∑ i, (h i : ℝ) * f i

omit [DecidableEq n] in
theorem exists_list (m : n → ℕ) {k : ℕ} (hk : ∑ i, m i = k) :
    ∃ c : Fin k → n, ∀ f : n → ℝ, ∑ l, f (c l) = ∑ i, (m i : ℝ) * f i := by
  have hc : Fintype.card (Σ i, Fin (m i)) = k := by simp [hk]
  let g := Fintype.equivFinOfCardEq hc
  refine ⟨fun l => (g.symm l).1, fun f => ?_⟩
  rw [g.symm.sum_comp fun x : Σ i, Fin (m i) => f x.1, Fintype.sum_sigma]
  simp

omit [DecidableEq n] in
theorem exists_lists {h : n → ℤ} (h1 : ∑ i, h i = 1) :
    ∃ (c : Fin (negMass h + 1) → n) (e : Fin (negMass h) → n), Lists h c e := by
  have hsum : ∑ i, (h i).toNat = negMass h + 1 := by
    have : ∑ i, (((h i).toNat : ℤ) - ((-h i).toNat : ℤ)) = 1 := by
      rw [← h1]; exact sum_congr rfl fun i _ => Int.toNat_sub_toNat_neg (h i)
    rw [sum_sub_distrib] at this
    zify [negMass]; linarith
  obtain ⟨c, hc⟩ := exists_list _ hsum
  obtain ⟨e, he⟩ := exists_list (fun i => (-h i).toNat) (k := negMass h) rfl
  refine ⟨c, e, fun f => ?_⟩
  rw [hc, he, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sub_mul]
  congr 1
  exact_mod_cast Int.toNat_sub_toNat_neg (h i)

omit [DecidableEq n] in
theorem le_degree {h : n → ℤ} (h1 : ∑ i, h i = 1) : (negMass h : ℝ) ≤ degree h := by
  have : (2 * negMass h + 1 : ℤ) ≤ ∑ i, h i ^ 2 := by
    calc (2 * negMass h + 1 : ℤ) = ∑ i, (2 * ((-h i).toNat : ℤ) + h i) := by
          rw [sum_add_distrib, h1, ← mul_sum]; simp [negMass]
      _ ≤ _ := sum_le_sum fun i _ => by
          rcases le_total 0 (h i) with h0 | h0
          · rw [Int.toNat_of_nonpos (by linarith)]
            rcases h0.eq_or_lt with h2 | h2
            · simp [← h2]
            · push_cast; nlinarith
          · rw [Int.toNat_of_nonneg (by linarith)]
            rcases h0.eq_or_lt with h2 | h2
            · simp [h2]
            · nlinarith
  have h2 : (2 * negMass h + 1 : ℝ) ≤ ∑ i, (h i : ℝ) ^ 2 := by exact_mod_cast this
  unfold degree; push_cast; linarith

omit [DecidableEq n] in
theorem sum_symm [LinearOrder n] (f : n → n → ℝ) (hf : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j, f i j = ∑ i, f i i + 2 * ∑ i, ∑ j with i < j, f i j := by
  have h1 : ∀ i, ∑ j, f i j = f i i + ∑ j with i < j, f i j + ∑ j with j < i, f i j := by
    intro i
    rw [← sum_filter_add_sum_filter_not univ (fun j => i < j),
      ← sum_filter_add_sum_filter_not ({j | ¬ i < j} : Finset n) (fun j => j < i)]
    have e1 : ({j | ¬ i < j} : Finset n).filter (fun j => j < i) = ({j | j < i} : Finset n) := by
      ext j; simp; exact fun h => h.le
    have e2 : ({j | ¬ i < j} : Finset n).filter (fun j => ¬ j < i) = {i} := by
      ext j; simp; constructor
      · rintro ⟨a, b⟩; exact le_antisymm a b
      · rintro rfl; simp
    rw [e1, e2, sum_singleton]; ring
  have h2 : ∑ i, ∑ j with j < i, f i j = ∑ i, ∑ j with i < j, f i j := by
    simp only [sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hf]
  simp only [h1, sum_add_distrib, h2]; ring

/-- Twice the logarithm of the ratio, for a weight given by lists. -/
theorem two_log_ratio [LinearOrder n] {h : n → ℤ} {c : Fin (s + 1) → n} {e : Fin s → n}
    (hce : Lists h c e) {P : Matrix n n ℝ} (hP : PosLorentzian P) :
    0 < ratio h P ∧ 2 * Real.log (ratio h P) =
      ∑ k, ∑ l, Real.log (P (c k) (c l)) + ∑ k, ∑ l, Real.log (P (e k) (e l))
        - 2 * ∑ k, ∑ l, Real.log (P (c k) (e l))
        - ∑ k, Real.log (P (c k) (c k)) + ∑ k, Real.log (P (e k) (e k)) := by
  obtain ⟨hpos, hH, -⟩ := hP
  have hsym : ∀ i j, P i j = P j i := fun i j => by simpa using hH.apply j i
  set L : n → n → ℝ := fun i j => Real.log (P i j) with hL
  have hLs : ∀ i j, L i j = L j i := fun i j => by simp only [hL, hsym i j]
  have p1 : ∀ i, 0 < P i i ^ (h i * (h i - 1) / 2) := fun i => zpow_pos (hpos i i) _
  have p2 : ∀ i j, 0 < P i j ^ (h i * h j) := fun i j => zpow_pos (hpos i j) _
  have q1 : 0 < ∏ i, P i i ^ (h i * (h i - 1) / 2) := prod_pos fun i _ => p1 i
  have q2 : 0 < ∏ i, ∏ j with i < j, P i j ^ (h i * h j) :=
    prod_pos fun i _ => prod_pos fun j _ => p2 i j
  refine ⟨mul_pos q1 q2, ?_⟩
  have e0 : 2 * Real.log (ratio h P) =
      ∑ i, ∑ j, (h i : ℝ) * h j * L i j - ∑ i, (h i : ℝ) * L i i := by
    unfold ratio
    rw [Real.log_mul q1.ne' q2.ne', Real.log_prod fun i _ => (p1 i).ne',
      Real.log_prod fun i _ => (prod_pos fun j _ => p2 i j).ne',
      sum_symm (fun i j => (h i : ℝ) * h j * L i j) fun i j => by rw [hLs i j]; ring,
      mul_add, mul_sum, add_sub_right_comm, ← sum_sub_distrib]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      rw [Real.log_zpow]
      have : (2 : ℤ) * (h i * (h i - 1) / 2) = h i * (h i - 1) :=
        Int.mul_ediv_cancel' (Int.even_mul_pred_self (h i)).two_dvd
      have : (2 : ℝ) * ((h i * (h i - 1) / 2 : ℤ) : ℝ) = h i * (h i - 1) := by exact_mod_cast this
      rw [← mul_assoc, this]; ring
    · congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [Real.log_prod fun j _ => (p2 i j).ne']
      exact sum_congr rfl fun j _ => by rw [Real.log_zpow]; push_cast; rfl
  have e1 : ∑ i, ∑ j, (h i : ℝ) * h j * L i j =
      ∑ i, (h i : ℝ) * (∑ k, L i (c k) - ∑ k, L i (e k)) := by
    refine sum_congr rfl fun i _ => ?_
    rw [hce fun j => L i j, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have e2 : ∑ k, ∑ l, L (e k) (c l) = ∑ k, ∑ l, L (c k) (e l) := by
    rw [sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => hLs _ _
  rw [e0, e1, ← hce, ← hce fun i => L i i]
  simp only [sum_sub_distrib, e2]
  ring

end HypermetricLorentzian
