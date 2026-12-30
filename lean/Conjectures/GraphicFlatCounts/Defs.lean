import Mathlib

/-! Flat counts of graphs, through partitions of the vertex set into connected blocks. -/

namespace GraphicFlatCounts

variable {V : Type*}

/-- Every block of the partition `r` is connected in `G`: related vertices are joined by a walk of
`G` that stays inside the block. -/
def IsConnPart (G : SimpleGraph V) (r : Setoid V) : Prop :=
  ∀ u v, r u v → Relation.ReflTransGen (fun x y => G.Adj x y ∧ r x y) u v

/-- The number of partitions of the vertex set of `G` into `|V| - k` connected blocks. This is the
number of rank-`k` flats of the cycle matroid of `G`. -/
noncomputable def flatCount (G : SimpleGraph V) (k : ℕ) : ℕ :=
  Nat.card {r : Setoid V // IsConnPart G r ∧ Nat.card (Quotient r) + k = Nat.card V}

/-- `w` has at least `m` peaks `k 0 < k 1 < ⋯`, separated by strictly lower values at `l i`. -/
def HasPeaks (w : ℕ → ℕ) (m : ℕ) : Prop :=
  ∃ k l : ℕ → ℕ, ∀ i, i + 1 < m →
    k i < l i ∧ l i < k (i + 1) ∧ w (l i) < w (k i) ∧ w (l i) < w (k (i + 1))

/-- A sequence that increases up to some index and decreases afterwards. -/
def Unimodal (w : ℕ → ℕ) : Prop :=
  ∃ c, (∀ i j, i ≤ j → j ≤ c → w i ≤ w j) ∧ ∀ i j, c ≤ i → i ≤ j → w j ≤ w i

theorem HasPeaks.not_unimodal {w : ℕ → ℕ} (h : HasPeaks w 2) : ¬ Unimodal w := by
  rintro ⟨c, h1, h2⟩
  obtain ⟨k, l, hkl⟩ := h
  obtain ⟨a, b, d, e⟩ := hkl 0 (by norm_num)
  rcases le_total (l 0) c with hc | hc
  · exact absurd (h1 _ _ a.le hc) (not_le.2 d)
  · exact absurd (h2 _ _ hc b.le) (not_le.2 e)

end GraphicFlatCounts
