import Conjectures.GraphicFlatCounts.Defs

/-! Lemma 1: from independent sets to partitions into connected blocks.

The auxiliary graph has vertex type `α` and edges indexed by `ι`, with ends `a i ≠ b i`. The gadget
graph has an apex, the elements of `α`, and `s` further vertices for every edge. -/

namespace GraphicFlatCounts

open Finset

variable {α ι : Type*}

instance finite_setoid {V : Type*} [Finite V] : Finite (Setoid V) :=
  Finite.of_injective (fun r : Setoid V => (fun x y => r x y : V → V → Prop)) fun _ _ h =>
    Setoid.ext fun x y => iff_of_eq (congrFun (congrFun h x) y)

/-- Vertices of the gadget graph: `inl none` is the apex. -/
abbrev Vert (α ι : Type*) (s : ℕ) := Option α ⊕ (ι × Fin s)

abbrev apex {α ι : Type*} {s : ℕ} : Vert α ι s := Sum.inl none
abbrev base {α ι : Type*} {s : ℕ} (v : α) : Vert α ι s := Sum.inl (some v)
abbrev mid {α ι : Type*} {s : ℕ} (c : ι × Fin s) : Vert α ι s := Sum.inr c

/-- The apex is joined to `α`, and the `s` vertices of the edge `i` to its two ends. -/
inductive GAdj (a b : ι → α) (s : ℕ) : Vert α ι s → Vert α ι s → Prop
  | av (v : α) : GAdj a b s apex (base v)
  | va (v : α) : GAdj a b s (base v) apex
  | ac (c : ι × Fin s) : GAdj a b s (base (a c.1)) (mid c)
  | ca (c : ι × Fin s) : GAdj a b s (mid c) (base (a c.1))
  | bc (c : ι × Fin s) : GAdj a b s (base (b c.1)) (mid c)
  | cb (c : ι × Fin s) : GAdj a b s (mid c) (base (b c.1))

/-- The gadget graph `G(F, s)`. -/
def gadget (a b : ι → α) (s : ℕ) : SimpleGraph (Vert α ι s) where
  Adj := GAdj a b s
  symm := ⟨fun x y h => by cases h <;> constructor⟩
  loopless := ⟨fun x h => by cases h⟩

/-- The gadget graph is bipartite. -/
theorem gadget_colorable (a b : ι → α) (s : ℕ) : (gadget a b s).Colorable 2 := by
  refine ⟨SimpleGraph.Coloring.mk
    (fun x => match x with | Sum.inl none => 0 | Sum.inl (some _) => 1 | Sum.inr _ => 0) ?_⟩
  intro x y h
  cases h <;> simp

/-- `I` is independent: it does not contain both ends of an edge. -/
def Indep (a b : ι → α) (I : Finset α) : Prop := ∀ i, ¬ (a i ∈ I ∧ b i ∈ I)

section lower

variable [DecidableEq α] (a b : ι → α) {s : ℕ} (I : Finset α) (χ : ι × Fin s → Fin 3)

/-- The representative of the block of a vertex. -/
def baseRep (v : α) : Vert α ι s := if v ∈ I then apex else base v

def rep : Vert α ι s → Vert α ι s
  | Sum.inl none => apex
  | Sum.inl (some v) => baseRep I v
  | Sum.inr c => if χ c = 0 then mid c else if χ c = 1 then baseRep I (a c.1) else baseRep I (b c.1)

def partOf : Setoid (Vert α ι s) := Setoid.ker (rep a b I χ)

theorem rep_baseRep (v : α) : rep a b I χ (baseRep I v) = baseRep I v := by
  unfold baseRep; split_ifs with h
  · rfl
  · simp [rep, baseRep, h]

theorem rep_rep (x : Vert α ι s) : rep a b I χ (rep a b I χ x) = rep a b I χ x := by
  rcases x with (_ | v) | c
  · rfl
  · exact rep_baseRep a b I χ v
  · by_cases h0 : χ c = 0
    · simp [rep, h0]
    · by_cases h1 : χ c = 1
      · simp only [rep, h1]; exact rep_baseRep a b I χ _
      · simp only [rep, h0, h1, ite_false]; exact rep_baseRep a b I χ _

theorem partOf_conn : IsConnPart (gadget a b s) (partOf a b I χ) := by
  set r := partOf a b I χ with hr
  have rdef : ∀ x y, r x y ↔ rep a b I χ x = rep a b I χ y := fun x y => Iff.rfl
  let S := fun x y => (gadget a b s).Adj x y ∧ r x y
  have hsymm : ∀ x y, S x y → S y x := fun x y h => ⟨h.1.symm, r.symm h.2⟩
  have hb : ∀ v, Relation.ReflTransGen S (base v) (baseRep I v) := by
    intro v
    unfold baseRep; split_ifs with h
    · refine Relation.ReflTransGen.single ⟨GAdj.va v, ?_⟩
      rw [rdef]; simp [rep, baseRep, h]
    · exact Relation.ReflTransGen.refl
  have h1 : ∀ x, Relation.ReflTransGen S x (rep a b I χ x) := by
    rintro ((_ | v) | c)
    · exact Relation.ReflTransGen.refl
    · exact hb v
    · by_cases h0 : χ c = 0
      · simp only [rep, h0, ite_true]; exact Relation.ReflTransGen.refl
      · by_cases h1 : χ c = 1
        · have : rep a b I χ (mid c) = baseRep I (a c.1) := by simp [rep, h1]
          change Relation.ReflTransGen S (mid c) (rep a b I χ (mid c))
          rw [this]
          exact Relation.ReflTransGen.head ⟨GAdj.ca c, (rdef _ _).2 this⟩ (hb _)
        · have : rep a b I χ (mid c) = baseRep I (b c.1) := by simp [rep, h0, h1]
          change Relation.ReflTransGen S (mid c) (rep a b I χ (mid c))
          rw [this]
          exact Relation.ReflTransGen.head ⟨GAdj.cb c, (rdef _ _).2 this⟩ (hb _)
  intro x y hxy
  have h2 : Relation.ReflTransGen S (rep a b I χ y) y := by
    have := h1 y
    exact Relation.ReflTransGen.mono (fun _ _ h => hsymm _ _ h) _ _
      (Relation.reflTransGen_swap.2 this)
  rw [rdef] at hxy
  exact (h1 x).trans (hxy ▸ h2)

variable [Fintype α] [Fintype ι] [DecidableEq ι]

theorem partOf_card :
    Nat.card (Quotient (partOf a b I χ)) + (#I + #{c | χ c ≠ 0}) = Nat.card (Vert α ι s) := by
  classical
  have h1 : Nat.card (Quotient (partOf a b I χ)) = #{x | rep a b I χ x = x} := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr ((Setoid.quotientKerEquivRange _).trans (Equiv.subtypeEquivRight ?_))
    intro x
    constructor
    · rintro ⟨y, rfl⟩; exact rep_rep a b I χ y
    · intro h; exact ⟨x, h⟩
  rw [h1, Nat.card_eq_fintype_card, ← Finset.card_univ,
    ← Finset.card_filter_add_card_filter_not (s := (univ : Finset (Vert α ι s)))
      (fun x => rep a b I χ x = x)]
  congr 1
  have h2 : ({x | ¬ rep a b I χ x = x} : Finset (Vert α ι s)) =
      (I.map (Function.Embedding.some.trans Function.Embedding.inl)).disjUnion
      (({c | χ c ≠ 0} : Finset (ι × Fin s)).map Function.Embedding.inr)
      (by rw [Finset.disjoint_left]; simp) := by
    ext x
    rw [Finset.mem_filter_univ, Finset.mem_disjUnion, Finset.mem_map, Finset.mem_map]
    rcases x with (_ | v) | c
    · simp [rep]
    · by_cases h : v ∈ I <;> simp [rep, baseRep, h]
    · by_cases h0 : χ c = 0
      · simp [rep, h0]
      · by_cases h1 : χ c = 1
        · by_cases h : a c.1 ∈ I <;> simp [rep, baseRep, h1, h]
        · by_cases h : b c.1 ∈ I <;> simp [rep, baseRep, h0, h1, h]
  rw [h2, Finset.card_disjUnion, Finset.card_map, Finset.card_map]

omit [Fintype α] [Fintype ι] [DecidableEq ι] in
theorem partOf_inj (hab : ∀ i, a i ≠ b i) {I' : Finset α} {χ' : ι × Fin s → Fin 3}
    (hI : Indep a b I) (hI' : Indep a b I')
    (h : partOf a b I χ = partOf a b I' χ') : I = I' ∧ χ = χ' := by
  have hr : ∀ x y, rep a b I χ x = rep a b I χ y ↔ rep a b I' χ' x = rep a b I' χ' y := by
    intro x y
    have := congrArg (fun r : Setoid (Vert α ι s) => r x y) h
    exact iff_of_eq this
  have hII : I = I' := by
    ext v
    have := hr apex (base v)
    by_cases h1 : v ∈ I <;> by_cases h2 : v ∈ I' <;> simp [rep, baseRep, h1, h2] at this ⊢
  subst hII
  refine ⟨rfl, funext fun c => ?_⟩
  have hne : (baseRep I (a c.1) : Vert α ι s) ≠ baseRep I (b c.1) := by
    have := hI c.1
    unfold baseRep
    by_cases h1 : a c.1 ∈ I <;> by_cases h2 : b c.1 ∈ I <;> simp_all
  have hma : ∀ v, (mid c : Vert α ι s) ≠ baseRep I v := by
    intro v; unfold baseRep; split_ifs <;> simp
  have ea := hr (mid c) (base (a c.1))
  have eb := hr (mid c) (base (b c.1))
  have key : ∀ ψ : ι × Fin s → Fin 3,
      (rep a b I ψ (mid c) = rep a b I ψ (base (a c.1)) ↔ ψ c = 1) ∧
      (rep a b I ψ (mid c) = rep a b I ψ (base (b c.1)) ↔ ψ c = 2) := by
    intro ψ
    have : ψ c = 0 ∨ ψ c = 1 ∨ ψ c = 2 := by
      generalize ψ c = z; fin_cases z <;> simp
    rcases this with h | h | h
    · simp [rep, h, hma]
    · simp [rep, h, hne]
    · simp [rep, h, hne.symm]
  rw [(key χ).1, (key χ').1] at ea
  rw [(key χ).2, (key χ').2] at eb
  generalize χ c = z at *
  generalize χ' c = z' at *
  fin_cases z <;> fin_cases z' <;> simp_all

/-- Lemma 1(a). -/
theorem flatCount_ge (hab : ∀ i, a i ≠ b i) (k : ℕ)
    (P : Finset (Finset α × (ι × Fin s → Fin 3)))
    (hP : ∀ q ∈ P, Indep a b q.1 ∧ #q.1 + #{c | q.2 c ≠ 0} = k) :
    #P ≤ flatCount (gadget a b s) k := by
  classical
  unfold flatCount
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_le_card_of_injective
    (fun q : P => ⟨partOf a b q.1.1 q.1.2, partOf_conn a b _ _, ?_⟩) ?_
  · rw [← (hP q.1 q.2).2]
    convert partOf_card a b q.1.1 q.1.2
  · intro q q' h
    have h' := partOf_inj a b _ _ hab (hP q.1 q.2).1 (hP q'.1 q'.2).1 (Subtype.mk.inj h)
    exact Subtype.ext (Prod.ext h'.1 h'.2)

end lower

section upper

variable [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] (a b : ι → α) {s : ℕ}

open Classical in
/-- The data that determine a partition into connected blocks. -/
noncomputable def dataOf (r : Setoid (Vert α ι s)) :
    (Finset α × Finset ι) × (ι × Fin s → Fin 3) :=
  ((univ.filter fun v => r apex (base v),
    univ.filter fun i => r (base (a i)) (base (b i)) ∧
      ¬ (r apex (base (a i)) ∧ r apex (base (b i)))),
    fun c => if r (mid c) (base (a c.1)) then 1 else if r (mid c) (base (b c.1)) then 2 else 0)

omit [DecidableEq α] [DecidableEq ι] in
theorem dataOf_le {r r' : Setoid (Vert α ι s)} (hr : IsConnPart (gadget a b s) r)
    (h : dataOf a b r = dataOf a b r') {x y : Vert α ι s} (hxy : r x y) : r' x y := by
  have h1 : ∀ v, r apex (base v) ↔ r' apex (base v) := fun v => by
    have := congrArg (fun d => v ∈ d.1.1) h
    simpa [dataOf] using this
  have h2 : ∀ i, r (base (a i)) (base (b i)) → r' (base (a i)) (base (b i)) := fun i hi => by
    by_cases hA : r apex (base (a i)) ∧ r apex (base (b i))
    · exact r'.trans (r'.symm ((h1 _).1 hA.1)) ((h1 _).1 hA.2)
    · have := congrArg (fun d => i ∈ d.1.2) h
      simp only [dataOf, Finset.mem_filter_univ, eq_iff_iff] at this
      exact (this.1 ⟨hi, hA⟩).1
  have h3 : ∀ c, r (mid c) (base (a c.1)) → r' (mid c) (base (a c.1)) := fun c hc => by
    have := congrFun (congrArg Prod.snd h) c
    simp only [dataOf, hc, ite_true] at this
    by_contra hn
    by_cases hm : r' (mid c) (base (b c.1)) <;> simp [hn, hm] at this
  have h4 : ∀ c, r (mid c) (base (b c.1)) → r' (mid c) (base (b c.1)) := fun c hc => by
    by_cases hA : r (mid c) (base (a c.1))
    · exact r'.trans (h3 c hA) (h2 _ (r.trans (r.symm hA) hc))
    · have := congrFun (congrArg Prod.snd h) c
      simp only [dataOf, hc, hA, ite_true, ite_false] at this
      by_contra hn
      by_cases hm : r' (mid c) (base (a c.1)) <;> simp [hn, hm] at this
  have step : ∀ x y, (gadget a b s).Adj x y ∧ r x y → r' x y := by
    rintro x y ⟨hadj, hr⟩
    cases hadj with
    | av v => exact (h1 v).1 hr
    | va v => exact r'.symm ((h1 v).1 (r.symm hr))
    | ac c => exact r'.symm (h3 c (r.symm hr))
    | ca c => exact h3 c hr
    | bc c => exact r'.symm (h4 c (r.symm hr))
    | cb c => exact h4 c hr
  have := hr x y hxy
  induction this with
  | refl => exact r'.refl _
  | tail _ hst ih => exact r'.trans (ih (r.trans hxy (r.symm hst.2))) (step _ _ hst)

/-- The edges with both ends in `S`. -/
def inner (S : Finset α) : Finset ι := {i | a i ∈ S ∧ b i ∈ S}

/-- Functions that avoid the value `2` on the copies of the edges in `K`. -/
def avoiding (s : ℕ) (K : Finset ι) : Finset (ι × Fin s → Fin 3) :=
  Fintype.piFinset fun c => if c.1 ∈ K then {0, 1} else univ

omit [Fintype α] [DecidableEq α] in
theorem card_avoiding (K : Finset ι) :
    (#(avoiding s K) : ℝ) = 3 ^ (s * Fintype.card ι) * ((2 / 3 : ℝ) ^ s) ^ #K := by
  unfold avoiding
  rw [Fintype.card_piFinset, Fintype.prod_prod_type]
  have h1 : ∀ i : ι, ∏ _l : Fin s, #(if i ∈ K then ({0, 1} : Finset (Fin 3)) else univ) =
      if i ∈ K then 2 ^ s else 3 ^ s := by
    intro i
    by_cases h : i ∈ K <;> simp [h]
  simp only [h1]
  push_cast
  have h2 : ∀ i : ι, (if i ∈ K then (2 : ℝ) ^ s else 3 ^ s) =
      3 ^ s * (if i ∈ K then (2 / 3 : ℝ) ^ s else 1) := by
    intro i
    by_cases h : i ∈ K
    · simp only [h, ite_true]; rw [← mul_pow]; norm_num
    · simp [h]
  rw [Finset.prod_congr rfl fun i _ => h2 i, Finset.prod_mul_distrib, Finset.prod_ite_mem]
  simp [pow_mul]

omit [DecidableEq ι] in
open Classical in
/-- The sum over all vertex sets, weighted by the number of inner edges. -/
theorem sum_weight_le {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    ∑ S : Finset α, δ ^ #(inner a b S) ≤
      #{I : Finset α | Indep a b I} * (1 + δ) ^ Fintype.card α := by
  let f : Finset α → Finset α × Finset α := fun S =>
    (S \ (inner a b S).image a, (inner a b S).image a)
  have hsub : ∀ S, (inner a b S).image a ⊆ S := fun S v hv => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
    exact (Finset.mem_filter.1 hi).2.1
  have hf : Function.Injective f := fun S S' h => by
    rw [← Finset.sdiff_union_of_subset (hsub S), ← Finset.sdiff_union_of_subset (hsub S')]
    exact congrArg (fun q : Finset α × Finset α => q.1 ∪ q.2) h
  calc ∑ S : Finset α, δ ^ #(inner a b S)
      ≤ ∑ S : Finset α, δ ^ #(f S).2 :=
        Finset.sum_le_sum fun S _ => pow_le_pow_of_le_one h0 h1 Finset.card_image_le
    _ = ∑ q ∈ univ.image f, δ ^ #q.2 := 
        (Finset.sum_image (f := fun q : Finset α × Finset α => δ ^ #q.2) fun _ _ _ _ h => hf h).symm
    _ ≤ ∑ q ∈ ({I : Finset α | Indep a b I} : Finset (Finset α)) ×ˢ univ, δ ^ #q.2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
        intro q hq
        obtain ⟨S, -, rfl⟩ := Finset.mem_image.1 hq
        simp only [Finset.mem_product, Finset.mem_filter_univ, Finset.mem_univ, and_true]
        rintro i ⟨h2, h3⟩
        simp only [f, Finset.mem_sdiff] at h2 h3
        exact h2.2 (Finset.mem_image_of_mem a (Finset.mem_filter.2 ⟨mem_univ _, h2.1, h3.1⟩))
    _ = _ := by
        rw [Finset.sum_product]
        simp only [Finset.sum_const, nsmul_eq_mul]
        congr 1
        rw [add_comm, ← Finset.card_univ, ← Finset.powerset_univ,
          ← Finset.sum_pow_mul_eq_add_pow]
        simp

open Classical in
/-- Lemma 1(b). -/
theorem card_conn_le :
    (Nat.card {r : Setoid (Vert α ι s) // IsConnPart (gadget a b s) r} : ℝ) ≤
      3 ^ (s * Fintype.card ι) * #{I : Finset α | Indep a b I} *
        (1 + (2 / 3 : ℝ) ^ s) ^ (Fintype.card α + Fintype.card ι) := by
  set δ : ℝ := (2 / 3 : ℝ) ^ s with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  let D : Finset ((Finset α × Finset ι) × (ι × Fin s → Fin 3)) :=
    univ.filter fun q => Disjoint (inner a b q.1.1) q.1.2 ∧
      q.2 ∈ avoiding s (inner a b q.1.1 ∪ q.1.2)
  have hmem : ∀ r : Setoid (Vert α ι s), dataOf a b r ∈ D := by
    intro r
    simp only [D, Finset.mem_filter_univ]
    constructor
    · rw [Finset.disjoint_left]
      intro i hi hi'
      simp only [inner, dataOf, Finset.mem_filter_univ] at hi hi'
      exact hi'.2 hi
    · unfold avoiding
      rw [Fintype.mem_piFinset]
      intro c
      split_ifs with hc
      · have hab' : r (base (a c.1)) (base (b c.1)) := by
          rcases Finset.mem_union.1 hc with hc | hc
          · simp only [inner, dataOf, Finset.mem_filter_univ] at hc
            exact r.trans (r.symm hc.1) hc.2
          · simp only [dataOf, Finset.mem_filter_univ] at hc
            exact hc.1
        by_cases h1 : r (mid c) (base (a c.1))
        · simp [dataOf, h1]
        · have h2 : ¬ r (mid c) (base (b c.1)) := fun h => h1 (r.trans h (r.symm hab'))
          simp [dataOf, h1, h2]
      · exact mem_univ _
  have hcard : Nat.card {r : Setoid (Vert α ι s) // IsConnPart (gadget a b s) r} ≤ #D := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_le_card_of_injective (fun r => ⟨dataOf a b r.1, hmem r.1⟩) ?_
    intro r r' h
    have h' := Subtype.mk.inj h
    refine Subtype.ext (Setoid.ext fun x y => ⟨fun hxy => ?_, fun hxy => ?_⟩)
    · exact dataOf_le a b r.2 h' hxy
    · exact dataOf_le a b r'.2 h'.symm hxy
  have hD : (#D : ℝ) ≤ ∑ S : Finset α, ∑ J : Finset ι,
      3 ^ (s * Fintype.card ι) * (δ ^ #(inner a b S) * δ ^ #J) := by
    have h1 : (#D : ℝ) = ∑ S : Finset α, ∑ J : Finset ι,
        (#{χ | Disjoint (inner a b S) J ∧ χ ∈ avoiding s (inner a b S ∪ J)} : ℝ) := by
      rw [← Fintype.sum_prod_type' (f := fun S J =>
        (#{χ | Disjoint (inner a b S) J ∧ χ ∈ avoiding s (inner a b S ∪ J)} : ℝ))]
      simp only [D, Finset.card_filter]
      push_cast
      rw [Fintype.sum_prod_type]
    rw [h1]
    refine Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun J _ => ?_
    by_cases h : Disjoint (inner a b S) J
    · simp only [h, true_and]
      rw [Finset.filter_univ_mem, card_avoiding, Finset.card_union_of_disjoint h, pow_add]
    · simp only [h, false_and, Finset.filter_false, Finset.card_empty]
      push_cast; positivity
  have hJ : ∑ J : Finset ι, δ ^ #J = (1 + δ) ^ Fintype.card ι := by
    rw [add_comm, ← Finset.card_univ, ← Finset.powerset_univ, ← Finset.sum_pow_mul_eq_add_pow]
    simp
  calc (Nat.card {r : Setoid (Vert α ι s) // IsConnPart (gadget a b s) r} : ℝ)
      ≤ #D := by exact_mod_cast hcard
    _ ≤ _ := hD
    _ = 3 ^ (s * Fintype.card ι) * (∑ S : Finset α, δ ^ #(inner a b S)) *
        (1 + δ) ^ Fintype.card ι := by
        rw [← hJ]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        ring
    _ ≤ 3 ^ (s * Fintype.card ι) * (#{I : Finset α | Indep a b I} * (1 + δ) ^ Fintype.card α) *
        (1 + δ) ^ Fintype.card ι := by
        gcongr
        exact sum_weight_le a b hδ0 hδ1
    _ = _ := by rw [pow_add]; ring

/-- The total number of flats, summed over a range of ranks. -/
theorem sum_flatCount_le {V : Type*} [Fintype V] (G : SimpleGraph V) (M : ℕ) :
    ∑ k ∈ range M, flatCount G k ≤ Nat.card {r : Setoid V // IsConnPart G r} := by
  classical
  unfold flatCount
  rw [← Finset.sum_coe_sort (range M) fun k => Nat.card {r : Setoid V // IsConnPart G r ∧
      Nat.card (Quotient r) + k = Nat.card V}, ← Nat.card_sigma]
  refine Nat.card_le_card_of_injective
    (fun q : (Σ k : range M, {r : Setoid V // IsConnPart G r ∧
      Nat.card (Quotient r) + k.1 = Nat.card V}) => (⟨q.2.1, q.2.2.1⟩ : {r // IsConnPart G r})) ?_
  rintro ⟨⟨k, hk⟩, r, hr, h⟩ ⟨⟨k', hk'⟩, r', hr', h'⟩ heq
  obtain rfl : r = r' := by simpa using heq
  obtain rfl : k = k' := by simp only at h h'; omega
  rfl

end upper

end GraphicFlatCounts
