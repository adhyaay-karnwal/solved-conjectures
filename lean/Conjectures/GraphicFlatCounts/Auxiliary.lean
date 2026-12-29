import Conjectures.GraphicFlatCounts.Count
import Conjectures.GraphicFlatCounts.Transfer

/-! The auxiliary graph `F(m, p)`: `m` sides, `p ^ 2` sites on every side, and `m` components at
every site. A component is a star `K_{1,3}` or a matching `2K_2`. -/

namespace GraphicFlatCounts

open Finset

/-- Edges on four vertices: a star for `true`, a perfect matching (one edge repeated) for `false`. -/
def locEdge : Bool → Fin 3 → Fin 4 × Fin 4
  | true, e => (0, e.succ)
  | false, e => if e = 0 then (0, 1) else (2, 3)

/-- The nine independent sets of the star and of the matching. -/
def dec : Bool → Fin 9 → Finset (Fin 4)
  | true => ![∅, {0}, {1}, {2}, {3}, {1, 2}, {1, 3}, {2, 3}, {1, 2, 3}]
  | false => ![∅, {0}, {1}, {2}, {3}, {0, 2}, {0, 3}, {1, 2}, {1, 3}]

theorem locEdge_ne : ∀ b e, (locEdge b e).1 ≠ (locEdge b e).2 := by decide

theorem dec_empty : ∀ b k, dec b k = ∅ ↔ k = 0 := by decide

theorem dec_injective : ∀ b k k', dec b k = dec b k' → k = k' := by decide

theorem dec_spec : ∀ (b : Bool) (T : Finset (Fin 4)),
    (∀ e, ¬ ((locEdge b e).1 ∈ T ∧ (locEdge b e).2 ∈ T)) ↔ ∃ k, dec b k = T := by decide

theorem dec_card_le : ∀ b k, #(dec b k) ≤ 3 := by decide

theorem dec_sum : ∀ b, ∑ k, #(dec b k) = if b then 13 else 12 := by decide

variable (m p : ℕ) [Fact p.Prime]

abbrev AV := Fin m × Site p × Fin m × Fin 4

abbrev AE := (Fin m × Site p × Fin m × Fin 3) ⊕
  ({q : Fin m × Fin m // q.1 < q.2} × (ZMod p × ZMod p × ZMod p) × (Fin m × Fin 4) × (Fin m × Fin 4))

/-- The kind of the component `j` on side `i`. -/
def kind {m : ℕ} (i j : Fin m) : Bool := decide (j ≤ i)

def endA : AE m p → AV m p
  | Sum.inl (i, x, j, e) => (i, x, j, (locEdge (kind i j) e).1)
  | Sum.inr (q, (u, a, b), (j, c), _) => (q.1.1, (u, a * u + b), j, c)

def endB : AE m p → AV m p
  | Sum.inl (i, x, j, e) => (i, x, j, (locEdge (kind i j) e).2)
  | Sum.inr (q, (_, a, b), _, (j, c)) => (q.1.2, (a, b), j, c)

theorem endA_ne_endB : ∀ e, endA m p e ≠ endB m p e := by
  rintro (⟨i, x, j, e⟩ | ⟨⟨q, hq⟩, ⟨u, a, b⟩, ⟨j, c⟩, ⟨j', c'⟩⟩) h
  · exact locEdge_ne _ _ (by simpa [endA, endB] using h)
  · exact hq.ne (congrArg Prod.fst h)

theorem card_AV : Fintype.card (AV m p) = 4 * m ^ 2 * p ^ 2 := by
  simp [AV, Site, ZMod.card]; ring

theorem card_AE_le (hm : 0 < m) : Fintype.card (AE m p) ≤ 19 * m ^ 4 * p ^ 3 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have h1 : Fintype.card {q : Fin m × Fin m // q.1 < q.2} ≤ m ^ 2 := by
    refine (Fintype.card_subtype_le _).trans ?_
    simp [sq]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card]
  calc _ ≤ m * (p * p * (m * 3)) + m ^ 2 * (p * (p * p) * (m * 4 * (m * 4))) := by gcongr
    _ = 3 * m ^ 2 * p ^ 2 * 1 * 1 + 16 * m ^ 4 * p ^ 3 := by ring
    _ ≤ 3 * m ^ 2 * p ^ 2 * m ^ 2 * p + 16 * m ^ 4 * p ^ 3 := by
        gcongr
        · exact Nat.pow_pos hm
        · exact hp
    _ = _ := by ring

section count

variable {m p}

/-- The part of a vertex set in one component. -/
def slice (S : Finset (AV m p)) (i : Fin m) (x : Site p) (j : Fin m) : Finset (Fin 4) :=
  univ.filter fun c => (i, x, j, c) ∈ S

theorem slice_spec {S : Finset (AV m p)} (hS : Indep (endA m p) (endB m p) S) (i : Fin m)
    (x : Site p) (j : Fin m) : ∃ k, dec (kind i j) k = slice S i x j := by
  rw [← dec_spec]
  rintro e ⟨h1, h2⟩
  exact hS (Sum.inl (i, x, j, e)) ⟨(Finset.mem_filter.1 h1).2, (Finset.mem_filter.1 h2).2⟩

open Classical in
noncomputable def cfg (S : Finset (AV m p)) (i : Fin m) (x : Site p) (j : Fin m) : Fin 9 :=
  if h : ∃ k, dec (kind i j) k = slice S i x j then h.choose else 0

theorem dec_cfg {S : Finset (AV m p)} (hS : Indep (endA m p) (endB m p) S) (i : Fin m)
    (x : Site p) (j : Fin m) : dec (kind i j) (cfg S i x j) = slice S i x j := by
  have h := slice_spec hS i x j
  unfold cfg
  rw [dite_eq_left h]
  exact h.choose_spec

theorem exists_of_cfg_ne {S : Finset (AV m p)} (hS : Indep (endA m p) (endB m p) S) {i : Fin m}
    {x : Site p} (h : cfg S i x ≠ 0) : ∃ j c, (i, x, j, c) ∈ S := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  have h1 : slice S i x j ≠ ∅ := by
    rw [← dec_cfg hS]
    exact fun h2 => hj ((dec_empty _ _).1 h2)
  obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.2 h1
  exact ⟨j, c, (Finset.mem_filter.1 hc).2⟩

open Classical in
theorem card_indep_le :
    #(univ.filter fun S : Finset (AV m p) => Indep (endA m p) (endB m p) S) ≤
      #(univ.filter fun g : Fin m → Site p → (Fin m → Fin 9) => Compat g) := by
  refine Finset.card_le_card_of_injOn cfg ?_ ?_
  · intro S hS
    have hS' := (Finset.mem_filter.1 hS).2
    refine Finset.mem_filter.2 ⟨mem_univ _, ?_⟩
    intro i i' hii x y hxy
    by_contra hcon
    push Not at hcon
    obtain ⟨j, c, h1⟩ := exists_of_cfg_ne hS' hcon.1
    obtain ⟨j', c', h2⟩ := exists_of_cfg_ne hS' hcon.2
    refine hS' (Sum.inr (⟨(i, i'), hii⟩, (x.1, y.1, y.2), (j, c), (j', c'))) ⟨?_, ?_⟩
    · have : (x.1, y.1 * x.1 + y.2) = x := Prod.ext rfl (Eq.symm hxy)
      simp only [endA, this]; exact h1
    · exact h2
  · intro S hS S' hS' h
    have h1 := (Finset.mem_filter.1 hS).2
    have h2 := (Finset.mem_filter.1 hS').2
    ext ⟨i, x, j, c⟩
    have h3 : slice S i x j = slice S' i x j := by
      rw [← dec_cfg h1, ← dec_cfg h2, h]
    have h4 := congrArg (fun T => c ∈ T) h3
    simpa [slice] using h4

/-- An independent set in side `i`, given by the states of its components. -/
def phaseSet (i : Fin m) (h : Site p × Fin m → Fin 9) : Finset (AV m p) :=
  univ.filter fun v => v.1 = i ∧ v.2.2.2 ∈ dec (kind i v.2.2.1) (h (v.2.1, v.2.2.1))

theorem phaseSet_indep (i : Fin m) (h : Site p × Fin m → Fin 9) :
    Indep (endA m p) (endB m p) (phaseSet i h) := by
  rintro (⟨i', x, j, e⟩ | ⟨⟨q, hq⟩, ⟨u, a, b⟩, ⟨j, c⟩, ⟨j', c'⟩⟩) ⟨h1, h2⟩
  · obtain ⟨h3, h4⟩ := (Finset.mem_filter.1 h1).2
    have h5 := (Finset.mem_filter.1 h2).2.2
    simp only [endA, endB] at h3 h4 h5
    subst h3
    exact (dec_spec _ _).2 ⟨_, rfl⟩ e ⟨h4, h5⟩
  · have h3 := (Finset.mem_filter.1 h1).2.1
    have h4 := (Finset.mem_filter.1 h2).2.1
    exact hq.ne (h3.trans h4.symm)

theorem phaseSet_injective (i : Fin m) :
    Function.Injective (phaseSet (p := p) i) := by
  intro h h' heq
  funext ⟨x, j⟩
  refine dec_injective (kind i j) _ _ ?_
  ext c
  have := congrArg (fun S : Finset (AV m p) => (i, x, j, c) ∈ S) heq
  simpa [phaseSet] using this

theorem phaseSet_card (i : Fin m) (h : Site p × Fin m → Fin 9) :
    #(phaseSet i h) = ∑ q, #(dec (kind i q.2) (h q)) := by
  have : phaseSet i h = univ.biUnion fun q : Site p × Fin m =>
      (dec (kind i q.2) (h q)).image fun c => (i, q.1, q.2, c) := by
    ext ⟨i', x, j, c⟩
    simp only [phaseSet, Finset.mem_filter_univ, Finset.mem_biUnion, Finset.mem_image,
      Prod.mk.injEq, Finset.mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨rfl, h2⟩; exact ⟨x.1, x.2, j, c, h2, rfl, rfl, rfl, rfl⟩
    · rintro ⟨x1, x2, j', c', h2, rfl, rfl, rfl, rfl⟩; exact ⟨rfl, h2⟩
  rw [this, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun q _ => Finset.card_image_of_injective _ fun c c' h => ?_
    simpa using h
  · rintro ⟨x, j⟩ _ ⟨x', j'⟩ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨c', _, h⟩ := Finset.mem_image.1 hv'
    simp only [Prod.mk.injEq] at h
    exact hne (Prod.ext h.2.1.symm h.2.2.1.symm)

end count

end GraphicFlatCounts
