import Mathlib

/-! Definitions, following Tang and Wang, arXiv:2612.38194. -/

namespace HypermetricLorentzian

open Finset

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Symmetric matrices with positive entries and at most one positive eigenvalue. -/
def PosLorentzian (P : Matrix n n ℝ) : Prop :=
  (∀ i j, 0 < P i j) ∧ ∃ hP : P.IsHermitian, #{i | 0 < hP.eigenvalues i} ≤ 1

/-- The ratio `∏ i, p i i ^ (h i (h i - 1) / 2) * ∏ i < j, p i j ^ (h i h j)`. -/
noncomputable def ratio [LinearOrder n] (h : n → ℤ) (P : Matrix n n ℝ) : ℝ :=
  (∏ i, P i i ^ (h i * (h i - 1) / 2)) * ∏ i, ∏ j with i < j, P i j ^ (h i * h j)

/-- The degree `d(h) = (∑ h i ^ 2 - 1) / 2`, as a real number. -/
noncomputable def degree (h : n → ℤ) : ℝ := ((∑ i, h i ^ 2 - 1 : ℤ) : ℝ) / 2

/-- The negative mass: the sum of `|h i|` over the negative `h i`. -/
def negMass (h : n → ℤ) : ℕ := ∑ i, (-h i).toNat

/-- The unit weights `(1, 1, 1, 1, -1, -1, -1)`. -/
def u₃ : Fin 7 → ℤ := ![1, 1, 1, 1, -1, -1, -1]

end HypermetricLorentzian
