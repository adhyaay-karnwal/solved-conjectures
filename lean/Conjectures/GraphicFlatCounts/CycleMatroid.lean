import Conjectures.GraphicFlatCounts.Defs

/-! The cycle matroid of a finite graph. Its flats of rank `k` correspond to the partitions of the
vertex set into `|V| - k` connected blocks. -/

namespace GraphicFlatCounts

open SimpleGraph

/-- The number of flats of rank `k` of a matroid. -/
noncomputable def whitney {α : Type*} (M : Matroid α) (k : ℕ) : ℕ :=
  Nat.card {F : Set α // M.IsFlat F ∧ M.eRk F = k}

variable {V : Type*}

section components

variable {H : SimpleGraph V}

theorem reachable_sup_edge {u v x y : V} (h : (H ⊔ edge u v).Reachable x y) :
    H.Reachable x y ∨ (H.Reachable x u ∧ H.Reachable v y) ∨
      (H.Reachable x v ∧ H.Reachable u y) := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact Or.inl (Reachable.refl _)
  | cons hadj _ ih =>
    rw [sup_adj, edge_adj] at hadj
    rcases hadj with h1 | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
    · rcases ih with h | ⟨h, h'⟩ | ⟨h, h'⟩
      · exact Or.inl (h1.reachable.trans h)
      · exact Or.inr (Or.inl ⟨h1.reachable.trans h, h'⟩)
      · exact Or.inr (Or.inr ⟨h1.reachable.trans h, h'⟩)
    · rcases ih with h | ⟨_, h⟩ | ⟨_, h⟩
      · exact Or.inr (Or.inl ⟨Reachable.refl _, h⟩)
      · exact Or.inr (Or.inl ⟨Reachable.refl _, h⟩)
      · exact Or.inl h
    · rcases ih with h | ⟨_, h⟩ | ⟨_, h⟩
      · exact Or.inr (Or.inr ⟨Reachable.refl _, h⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨Reachable.refl _, h⟩)

/-- Joining two components by an edge lowers the number of components by one. -/
theorem card_comp_sup_edge [Finite V] {u v : V} (h : ¬ H.Reachable u v) :
    Nat.card (H ⊔ edge u v).ConnectedComponent + 1 = Nat.card H.ConnectedComponent := by
  classical
  have hne : u ≠ v := fun e => h (e ▸ Reachable.refl _)
  have huv : (H ⊔ edge u v).Reachable u v :=
    Adj.reachable (by rw [sup_adj, edge_adj]; exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩)
  let φ : {c : H.ConnectedComponent // c ≠ H.connectedComponentMk v} →
      (H ⊔ edge u v).ConnectedComponent := fun c => c.1.map (Hom.ofLE le_sup_left)
  have hφ : Function.Bijective φ := by
    constructor
    · rintro ⟨c, hc⟩ ⟨d, hd⟩ hcd
      induction c using ConnectedComponent.ind with | _ x
      induction d using ConnectedComponent.ind with | _ y
      have h1 : (H ⊔ edge u v).Reachable x y := ConnectedComponent.exact hcd
      refine Subtype.ext (ConnectedComponent.sound ?_)
      rcases reachable_sup_edge h1 with h2 | ⟨_, h2⟩ | ⟨h2, _⟩
      · exact h2
      · exact absurd (ConnectedComponent.sound h2.symm) hd
      · exact absurd (ConnectedComponent.sound h2) hc
    · intro c
      induction c using ConnectedComponent.ind with | _ x
      by_cases hx : H.Reachable x v
      · exact ⟨⟨H.connectedComponentMk u, fun e => h (ConnectedComponent.exact e)⟩,
          ConnectedComponent.sound (huv.trans (hx.symm.mono le_sup_left))⟩
      · exact ⟨⟨H.connectedComponentMk x, fun e => hx (ConnectedComponent.exact e)⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective φ hφ), ← Finite.card_option]
  exact Nat.card_congr (Equiv.optionSubtypeNe _)

theorem fromEdgeSet_insert_mk (I : Set (Sym2 V)) (u v : V) :
    fromEdgeSet (insert s(u, v) I) = fromEdgeSet I ⊔ edge u v := by
  rw [Set.insert_eq, fromEdgeSet_union, sup_comm]; rfl

/-- If the ends of every edge in `F` are joined in `H`, then so are the ends of every path. -/
theorem reachable_of_edges {F : Set (Sym2 V)} (h : ∀ x y, s(x, y) ∈ F → H.Reachable x y)
    {u v : V} (huv : (fromEdgeSet F).Reachable u v) : H.Reachable u v := by
  obtain ⟨w⟩ := huv
  induction w with
  | nil => exact Reachable.refl _
  | cons hadj _ ih => exact (h _ _ ((fromEdgeSet_adj _).1 hadj).1).trans ih

end components

section matroid

/-- The edge sets of forests in `G`. -/
def IsForest (G : SimpleGraph V) (I : Set (Sym2 V)) : Prop :=
  I ⊆ G.edgeSet ∧ (fromEdgeSet I).IsAcyclic

variable {G : SimpleGraph V} {I F : Set (Sym2 V)}

theorem IsForest.insert_iff (hI : IsForest G I) {u v : V} (huv : G.Adj u v) (h : s(u, v) ∉ I) :
    IsForest G (insert s(u, v) I) ↔ ¬ (fromEdgeSet I).Reachable u v := by
  unfold IsForest
  rw [fromEdgeSet_insert_mk, isAcyclic_sup_fromEdgeSet_iff, Set.insert_subset_iff]
  have h1 : ¬ (fromEdgeSet I).Adj u v := fun h2 => h ((fromEdgeSet_adj _).1 h2).1
  have h2 := huv.ne
  have h3 : s(u, v) ∈ G.edgeSet := huv
  have h4 := hI.1
  have h5 := hI.2
  tauto

/-- A forest with `c` components has `|V| - c` edges. -/
theorem IsForest.card [Finite V] (hI : IsForest G I) :
    I.ncard + Nat.card (fromEdgeSet I).ConnectedComponent = Nat.card V := by
  have hfin : I.Finite := Set.toFinite I
  induction I, hfin using Set.Finite.induction_on with
  | empty =>
    rw [Set.ncard_empty, zero_add, fromEdgeSet_empty]
    refine (Nat.card_congr (Equiv.ofBijective (⊥ : SimpleGraph V).connectedComponentMk ⟨?_, ?_⟩)).symm
    · intro x y h; exact reachable_bot.1 (ConnectedComponent.exact h)
    · intro c; induction c using ConnectedComponent.ind with | _ x => exact ⟨x, rfl⟩
  | @insert e I he hfin ih =>
    induction e using Sym2.ind with | _ u v
    have hI' : IsForest G I := ⟨(Set.subset_insert _ _).trans hI.1,
      hI.2.anti (fromEdgeSet_mono (Set.subset_insert _ _))⟩
    have huv : G.Adj u v := hI.1 (Set.mem_insert _ _)
    have h1 := (hI'.insert_iff huv he).1 hI
    have h2 := card_comp_sup_edge h1
    have h3 := ih hI'
    rw [Set.ncard_insert_of_notMem he hfin, fromEdgeSet_insert_mk]
    omega

theorem card_comp_le [Finite V] {H H' : SimpleGraph V}
    (h : ∀ x y, H.Reachable x y → H'.Reachable x y) :
    Nat.card H'.ConnectedComponent ≤ Nat.card H.ConnectedComponent := by
  refine Nat.card_le_card_of_surjective
    (ConnectedComponent.lift H'.connectedComponentMk fun x y p _ =>
      ConnectedComponent.sound (h x y ⟨p⟩)) ?_
  intro c
  induction c using ConnectedComponent.ind with | _ x
  exact ⟨H.connectedComponentMk x, rfl⟩

/-- The cycle matroid of a finite graph: the ground set is the set of edges, and a set of edges is
independent if it contains no cycle. -/
noncomputable def cycleMatroid [Finite V] (G : SimpleGraph V) : Matroid (Sym2 V) :=
  (IndepMatroid.ofFinite (E := G.edgeSet) (Set.toFinite _) (IsForest G)
    ⟨Set.empty_subset _, by rw [fromEdgeSet_empty]; exact isAcyclic_bot⟩
    (fun _ _ hJ hIJ => ⟨hIJ.trans hJ.1, hJ.2.anti (fromEdgeSet_mono hIJ)⟩)
    (by
      intro I J hI hJ hlt
      by_contra hcon
      push Not at hcon
      have h1 : ∀ x y, s(x, y) ∈ J → (fromEdgeSet I).Reachable x y := by
        intro x y hxy
        by_cases hm : s(x, y) ∈ I
        · exact Adj.reachable ((fromEdgeSet_adj _).2 ⟨hm, (show G.Adj x y from hJ.1 hxy).ne⟩)
        · by_contra h2
          exact hcon _ hxy hm ((hI.insert_iff (hJ.1 hxy) hm).2 h2)
      have h2 := card_comp_le fun x y => reachable_of_edges (H := fromEdgeSet I) h1 (u := x) (v := y)
      have h3 := hI.card
      have h4 := hJ.card
      omega)
    (fun _ hI => hI.1)).matroid

variable [Finite V]

theorem cycleMatroid_indep : (cycleMatroid G).Indep I ↔ IsForest G I := Iff.rfl

theorem cycleMatroid_ground : (cycleMatroid G).E = G.edgeSet := rfl

/-- The components of an edge set are the components of any of its bases. -/
theorem basis_reachable (h : (cycleMatroid G).IsBasis I F) (u v : V) :
    (fromEdgeSet I).Reachable u v ↔ (fromEdgeSet F).Reachable u v := by
  refine ⟨Reachable.mono (fromEdgeSet_mono h.subset), reachable_of_edges fun x y hxy => ?_⟩
  have hG : G.Adj x y := h.subset_ground hxy
  by_cases hm : s(x, y) ∈ I
  · exact Adj.reachable ((fromEdgeSet_adj _).2 ⟨hm, hG.ne⟩)
  · by_contra h2
    exact hm (h.mem_of_insert_indep hxy ((IsForest.insert_iff h.indep hG hm).2 h2))

theorem mem_closure_iff (hF : F ⊆ G.edgeSet) {u v : V} (huv : G.Adj u v) :
    s(u, v) ∈ (cycleMatroid G).closure F ↔ (fromEdgeSet F).Reachable u v := by
  obtain ⟨I, hI⟩ := (cycleMatroid G).exists_isBasis F hF
  rw [← hI.closure_eq_closure, ← basis_reachable hI, hI.indep.mem_closure_iff']
  by_cases hm : s(u, v) ∈ I
  · exact iff_of_true ⟨huv, fun _ => hm⟩ (Adj.reachable ((fromEdgeSet_adj _).2 ⟨hm, huv.ne⟩))
  · rw [cycleMatroid_indep, IsForest.insert_iff hI.indep huv hm]
    have h3 : s(u, v) ∈ (cycleMatroid G).E := huv
    tauto

/-- The rank of an edge set is `|V|` minus the number of its components. -/
theorem eRk_eq_iff (hF : F ⊆ G.edgeSet) (k : ℕ) :
    (cycleMatroid G).eRk F = k ↔
      Nat.card (fromEdgeSet F).ConnectedComponent + k = Nat.card V := by
  obtain ⟨I, hI⟩ := (cycleMatroid G).exists_isBasis F hF
  have h1 : Nat.card (fromEdgeSet F).ConnectedComponent =
      Nat.card (fromEdgeSet I).ConnectedComponent :=
    le_antisymm (card_comp_le fun x y => (basis_reachable hI x y).1)
      (card_comp_le fun x y => (basis_reachable hI x y).2)
  have h2 := IsForest.card hI.indep
  rw [← hI.encard_eq_eRk, ← (Set.toFinite I).cast_ncard_eq, Nat.cast_inj]
  omega

/-- The edges of `G` inside the blocks of a partition. -/
def edgesIn (G : SimpleGraph V) (r : Setoid V) : Set (Sym2 V) :=
  {e | ∃ x y, e = s(x, y) ∧ G.Adj x y ∧ r x y}

omit [Finite V] in
theorem mem_edgesIn {r : Setoid V} {x y : V} : s(x, y) ∈ edgesIn G r ↔ G.Adj x y ∧ r x y := by
  constructor
  · rintro ⟨x', y', h, h1, h2⟩
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h1, h2⟩
    · exact ⟨h1.symm, r.symm h2⟩
  · exact fun h => ⟨x, y, rfl, h.1, h.2⟩

omit [Finite V] in
theorem edgesIn_subset (r : Setoid V) : edgesIn G r ⊆ G.edgeSet := by
  rintro _ ⟨x, y, rfl, h, _⟩; exact h

omit [Finite V] in
theorem edgesIn_reachable {r : Setoid V} (hr : IsConnPart G r) (u v : V) :
    (fromEdgeSet (edgesIn G r)).Reachable u v ↔ r u v := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact r.refl _
    | cons h _ ih => exact r.trans (mem_edgesIn.1 ((fromEdgeSet_adj _).1 h).1).2 ih
  · intro h
    induction hr u v h with
    | refl => exact Reachable.refl _
    | tail _ h1 ih =>
      have h2 : (fromEdgeSet (edgesIn G r)).Adj _ _ :=
        (fromEdgeSet_adj _).2 ⟨mem_edgesIn.2 h1, h1.1.ne⟩
      exact (ih (r.trans h (r.symm h1.2))).trans h2.reachable

/-- Flats of the cycle matroid of rank `k` are the partitions into `|V| - k` connected blocks. -/
theorem whitney_cycleMatroid (G : SimpleGraph V) (k : ℕ) :
    whitney (cycleMatroid G) k = flatCount G k := by
  refine Nat.card_congr
    { toFun := fun F => ⟨(fromEdgeSet F.1).reachableSetoid, ?_, ?_⟩
      invFun := fun r => ⟨edgesIn G r.1, ?_, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro u v h
    obtain ⟨w⟩ : (fromEdgeSet F.1).Reachable u v := h
    induction w with
    | nil => exact Relation.ReflTransGen.refl
    | cons h1 _ ih =>
      exact Relation.ReflTransGen.head
        ⟨F.2.1.subset_ground ((fromEdgeSet_adj _).1 h1).1, h1.reachable⟩ ih
  · exact (eRk_eq_iff F.2.1.subset_ground k).1 F.2.2
  · rw [Matroid.isFlat_iff_closure_eq]
    refine Set.Subset.antisymm ?_
      ((cycleMatroid G).subset_closure _ (edgesIn_subset r.1))
    intro e he
    have h1 : e ∈ G.edgeSet := (cycleMatroid G).closure_subset_ground _ he
    induction e using Sym2.ind with | _ x y
    exact mem_edgesIn.2 ⟨h1, (edgesIn_reachable r.2.1 x y).1
      ((mem_closure_iff (edgesIn_subset r.1) h1).1 he)⟩
  · refine (eRk_eq_iff (edgesIn_subset r.1) k).2 ?_
    have h1 : (fromEdgeSet (edgesIn G r.1)).reachableSetoid = r.1 :=
      Setoid.ext (edgesIn_reachable r.2.1)
    have h2 : Nat.card (Quotient (fromEdgeSet (edgesIn G r.1)).reachableSetoid) + k = Nat.card V := by
      rw [h1]; exact r.2.2
    exact h2
  · rintro ⟨F, hF, hk⟩
    refine Subtype.ext (Set.ext fun e => ?_)
    induction e using Sym2.ind with | _ x y
    change s(x, y) ∈ edgesIn G (fromEdgeSet F).reachableSetoid ↔ s(x, y) ∈ F
    rw [mem_edgesIn]
    constructor
    · rintro ⟨h1, h2⟩
      rw [← hF.closure]
      exact (mem_closure_iff hF.subset_ground h1).2 h2
    · intro h
      have h1 : G.Adj x y := hF.subset_ground h
      exact ⟨h1, Adj.reachable ((fromEdgeSet_adj _).2 ⟨h, h1.ne⟩)⟩
  · rintro ⟨r, hr, hk⟩
    exact Subtype.ext (Setoid.ext (edgesIn_reachable hr))

end matroid

end GraphicFlatCounts
