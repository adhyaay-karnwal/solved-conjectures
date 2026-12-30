import Conjectures.GraphicFlatCounts.CycleMatroid
import Conjectures.GraphicFlatCounts.Transfer

/-! Representable matroids, and the matroid `M(F, A)` whose flats copy the independent sets of a
graph `F` (Lemma 4). -/

namespace GraphicFlatCounts

open Finset Submodule

section vector

variable {K W ι : Type*} [Field K] [AddCommGroup W] [Module K W] [Finite ι]

theorem finrank_span_of_indep {v : ι → W} {I : Set ι} (hI : LinearIndepOn K v I) :
    Module.finrank K (span K (v '' I)) = I.ncard := by
  rw [finrank_span_set_eq_ncard hI.id_image, hI.injOn.ncard_image]

/-- The matroid of a finite family of vectors. -/
noncomputable def vectorMatroid (K : Type*) {W ι : Type*} [Field K] [AddCommGroup W] [Module K W]
    [Finite ι] (v : ι → W) : Matroid ι :=
  (IndepMatroid.ofFinite (E := Set.univ) (Set.toFinite _) (LinearIndepOn K v)
    (linearIndepOn_empty K v)
    (fun _ _ hJ hIJ => hJ.mono hIJ)
    (by
      intro I J hI hJ hlt
      by_contra hcon
      push Not at hcon
      have h1 : span K (v '' J) ≤ span K (v '' I) := by
        rw [span_le]
        rintro _ ⟨e, he, rfl⟩
        by_cases hm : e ∈ I
        · exact subset_span ⟨e, hm, rfl⟩
        · by_contra h2
          exact hcon e he hm ((linearIndepOn_insert hm).2 ⟨hI, h2⟩)
      have : FiniteDimensional K (span K (v '' I)) :=
        FiniteDimensional.span_of_finite K (Set.toFinite _)
      have h2 := Submodule.finrank_mono h1
      rw [finrank_span_of_indep hI, finrank_span_of_indep hJ] at h2
      omega)
    (fun _ _ => Set.subset_univ _)).matroid

variable {v : ι → W}

theorem vectorMatroid_indep {I : Set ι} : (vectorMatroid K v).Indep I ↔ LinearIndepOn K v I :=
  Iff.rfl

theorem vectorMatroid_mem_closure {F : Set ι} {e : ι} :
    e ∈ (vectorMatroid K v).closure F ↔ v e ∈ span K (v '' F) := by
  obtain ⟨I, hI⟩ := (vectorMatroid K v).exists_isBasis F (Set.subset_univ _)
  have hli : LinearIndepOn K v I := hI.indep
  have hspan : span K (v '' I) = span K (v '' F) := by
    refine le_antisymm (span_mono (Set.image_mono hI.subset)) ?_
    rw [span_le]
    rintro _ ⟨e, he, rfl⟩
    by_cases hm : e ∈ I
    · exact subset_span ⟨e, hm, rfl⟩
    · by_contra h2
      exact hm (hI.mem_of_insert_indep he ((linearIndepOn_insert hm).2 ⟨hli, h2⟩))
  rw [← hI.closure_eq_closure, ← hspan, hI.indep.mem_closure_iff']
  by_cases hm : e ∈ I
  · exact iff_of_true ⟨Set.mem_univ _, fun _ => hm⟩ (subset_span ⟨e, hm, rfl⟩)
  · rw [vectorMatroid_indep, linearIndepOn_insert hm]
    have h3 : e ∈ (vectorMatroid K v).E := Set.mem_univ _
    tauto

end vector

section config

variable {K α ι : Type*} [Field K] [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
  (a b : ι → α) {s : ℕ} (A : Fin s → K)

/-- The multiplicity of `w` as an end of the edge `c`. -/
def ends (c : ι) (w : α) : K := (if a c = w then 1 else 0) + if b c = w then 1 else 0

/-- The vectors `e_v` and `g_c + A l • (e_{a c} + e_{b c})`. -/
def vec : α ⊕ ι × Fin s → (α ⊕ ι → K)
  | Sum.inl v => Pi.single (Sum.inl v) 1
  | Sum.inr (c, l) => fun x => match x with
    | Sum.inl w => A l * ends a b c w
    | Sum.inr c' => if c = c' then 1 else 0

/-- A linear form that vanishes on the vectors `g_c + A (f c) • (e_{a c} + e_{b c})` and on every
`e_v` with `v ≠ w`. -/
def form (f : ι → Fin s) (w : α) : (α ⊕ ι → K) →ₗ[K] K :=
  LinearMap.proj (Sum.inl w) - ∑ c, (A (f c) * ends a b c w) • LinearMap.proj (Sum.inr c)

theorem form_apply (f : ι → Fin s) (w : α) (x : α ⊕ ι → K) :
    form a b A f w x = x (Sum.inl w) - ∑ c, A (f c) * ends a b c w * x (Sum.inr c) := by
  simp [form, LinearMap.sum_apply]

theorem form_inl (f : ι → Fin s) (w v : α) :
    form a b A f w (vec a b A (Sum.inl v)) = if v = w then 1 else 0 := by
  rw [form_apply]
  simp [vec, Pi.single_apply, eq_comm]

theorem form_inr (f : ι → Fin s) (w : α) (c : ι) (l : Fin s) :
    form a b A f w (vec a b A (Sum.inr (c, l))) = (A l - A (f c)) * ends a b c w := by
  rw [form_apply]
  simp only [vec, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- The set of elements that belongs to a vertex set `I` and a choice `f`. -/
def flatF (I : Finset α) (f : ι → Fin s) : Finset (α ⊕ ι × Fin s) :=
  I.disjSum (univ.image fun c => (c, f c))

omit [Fintype α] [DecidableEq α] in
theorem inl_mem_flatF {I : Finset α} {f : ι → Fin s} {v : α} :
    Sum.inl v ∈ flatF I f ↔ v ∈ I := Finset.inl_mem_disjSum

omit [Fintype α] [DecidableEq α] in
theorem inr_mem_flatF {I : Finset α} {f : ι → Fin s} {c : ι} {l : Fin s} :
    Sum.inr (c, l) ∈ flatF I f ↔ l = f c := by
  simp [flatF, eq_comm]

omit [Fintype α] [DecidableEq α] in
theorem card_flatF (I : Finset α) (f : ι → Fin s) : #(flatF I f) = #I + Fintype.card ι := by
  rw [flatF, Finset.card_disjSum, Finset.card_image_of_injective _ fun c c' h => (Prod.mk.inj h).1,
    Finset.card_univ]

theorem flatF_indep (I : Finset α) (f : ι → Fin s) :
    LinearIndepOn K (vec a b A) (flatF I f : Set (α ⊕ ι × Fin s)) := by
  let j : α ⊕ ι → α ⊕ ι × Fin s := Sum.map id fun c => (c, f c)
  have hj : Function.Injective j :=
    Function.injective_id.sumMap fun c c' h => (Prod.mk.inj h).1
  have h1 : LinearIndependent K (vec a b A ∘ j) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_sum_type] at hg
    rintro (w | c)
    · have h2 := congrArg (form a b A f w) hg
      simp only [map_add, map_sum, map_smul, Function.comp, j, Sum.map_inl, Sum.map_inr, id,
        form_inl, form_inr, sub_self, zero_mul, smul_eq_mul, mul_zero, mul_ite, mul_one,
        Finset.sum_const_zero, add_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        map_zero] at h2
      exact h2
    · have h2 := congrFun hg (Sum.inr c)
      simpa [j, vec, Finset.sum_apply, Pi.single_apply] using h2
  refine ((linearIndepOn_range_iff hj _).2 h1).mono ?_
  rintro (v | ⟨c, l⟩) hx
  · exact ⟨Sum.inl v, rfl⟩
  · have := inr_mem_flatF.1 (Finset.mem_coe.1 hx)
    exact ⟨Sum.inr c, by rw [this]; rfl⟩

variable {a b A}

theorem flatF_isFlat (hab : ∀ c, a c ≠ b c) (hA : Function.Injective A) {I : Finset α}
    (hI : Indep a b I) (f : ι → Fin s) :
    (vectorMatroid K (vec a b A)).IsFlat (flatF I f : Set (α ⊕ ι × Fin s)) := by
  rw [Matroid.isFlat_iff_closure_eq]
  refine Set.Subset.antisymm ?_ ((vectorMatroid K _).subset_closure _ (Set.subset_univ _))
  have key : ∀ w ∉ I, ∀ x ∈ (vectorMatroid K (vec a b A)).closure (flatF I f),
      form a b A f w (vec a b A x) = 0 := by
    intro w hw x hx
    rw [vectorMatroid_mem_closure] at hx
    refine (span_le (p := LinearMap.ker (form a b A f w))).2 ?_ hx
    rintro _ ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    rcases y with v | ⟨c, l⟩
    · have hv : v ∈ I := inl_mem_flatF.1 (Finset.mem_coe.1 hy)
      rw [form_inl, ite_eq_right]
      rintro rfl; exact hw hv
    · rw [form_inr, inr_mem_flatF.1 (Finset.mem_coe.1 hy), sub_self, zero_mul]
  rintro (v | ⟨c, l⟩) hx
  · refine Finset.mem_coe.2 (inl_mem_flatF.2 ?_)
    by_contra hv
    have := key v hv _ hx
    rw [form_inl, ite_eq_left rfl] at this
    exact one_ne_zero this
  · refine Finset.mem_coe.2 (inr_mem_flatF.2 ?_)
    by_contra hl
    have h0 : A l - A (f c) ≠ 0 := sub_ne_zero.2 fun h => hl (hA h)
    rcases not_and_or.1 (hI c) with hw | hw
    · have := key _ hw _ hx
      rw [form_inr, ends, ite_eq_left rfl, ite_eq_right (hab c).symm, add_zero, mul_one] at this
      exact h0 this
    · have := key _ hw _ hx
      rw [form_inr, ends, ite_eq_right (hab c), ite_eq_left rfl, zero_add, mul_one] at this
      exact h0 this

theorem flatF_eRk (I : Finset α) (f : ι → Fin s) :
    (vectorMatroid K (vec a b A)).eRk (flatF I f : Set (α ⊕ ι × Fin s)) =
      ((Fintype.card ι + #I : ℕ) : ℕ∞) := by
  rw [Matroid.Indep.eRk_eq_encard (vectorMatroid_indep.2 (flatF_indep a b A I f)),
    Set.encard_coe_eq_coe_finsetCard, card_flatF, add_comm]

/-- The matroid is simple: any two elements are independent. -/
theorem vec_simple (hab : ∀ c, a c ≠ b c) (hA : Function.Injective A) (hs : 2 ≤ s)
    (x y : α ⊕ ι × Fin s) : (vectorMatroid K (vec a b A)).Indep {x, y} := by
  have hother : ∀ l : Fin s, ∃ l', l' ≠ l := fun l =>
    haveI : Nontrivial (Fin s) := Fin.nontrivial_iff_two_le.2 hs
    exists_ne l
  have hsing : ∀ v : α, Indep a b {v} := by
    intro v c h
    exact hab c ((Finset.mem_singleton.1 h.1).trans (Finset.mem_singleton.1 h.2).symm)
  have hemp : Indep a b (∅ : Finset α) := fun c h => absurd h.1 (Finset.notMem_empty _)
  have l0 : Fin s := ⟨0, by omega⟩
  have key : ∀ (I : Finset α) (f : ι → Fin s), Indep a b I → x ∈ flatF I f →
      (y ∈ flatF I f → x = y) → (vectorMatroid K (vec a b A)).Indep {x, y} := by
    intro I f hI hx hy
    have h1 : LinearIndepOn K (vec a b A) {x} :=
      (flatF_indep a b A I f).mono (Set.singleton_subset_iff.2 (Finset.mem_coe.2 hx))
    by_cases hxy : x = y
    · subst hxy; rw [Set.pair_eq_singleton]; exact h1
    · rw [Set.pair_comm]
      refine (linearIndepOn_insert (by simpa using Ne.symm hxy)).2 ⟨h1, fun h2 => hxy (hy ?_)⟩
      have h3 : y ∈ (vectorMatroid K (vec a b A)).closure (flatF I f) := by
        rw [vectorMatroid_mem_closure]
        exact span_mono (Set.image_mono (Set.singleton_subset_iff.2 (Finset.mem_coe.2 hx))) h2
      rw [(flatF_isFlat hab hA hI f).closure] at h3
      exact Finset.mem_coe.1 h3
  rcases x with v | ⟨c, l⟩
  · rcases y with w | ⟨c', l'⟩
    · refine key {v} (fun _ => l0) (hsing v) (inl_mem_flatF.2 (Finset.mem_singleton_self _)) ?_
      intro h
      rw [Finset.mem_singleton.1 (inl_mem_flatF.1 h)]
    · obtain ⟨l1, hl1⟩ := hother l'
      refine key {v} (fun _ => l1) (hsing v) (inl_mem_flatF.2 (Finset.mem_singleton_self _)) ?_
      intro h
      exact absurd (inr_mem_flatF.1 h).symm hl1
  · rcases y with w | ⟨c', l'⟩
    · refine key ∅ (fun _ => l) hemp (inr_mem_flatF.2 rfl) ?_
      intro h
      exact absurd (inl_mem_flatF.1 h) (Finset.notMem_empty _)
    · obtain ⟨l1, hl1⟩ := hother l'
      refine key ∅ (Function.update (fun _ => l1) c l) hemp
        (inr_mem_flatF.2 (by rw [Function.update_self])) ?_
      intro h
      have h2 := inr_mem_flatF.1 h
      by_cases hc : c' = c
      · subst hc; rw [Function.update_self] at h2; rw [h2]
      · rw [Function.update_of_ne hc] at h2; exact absurd h2.symm hl1

open Classical in
/-- The number of independent `k`-sets of the graph with edges `a c - b c`. -/
noncomputable def indepCount (a b : ι → α) (k : ℕ) : ℕ :=
  #(univ.filter fun I : Finset α => Indep a b I ∧ #I = k)

theorem whitney_lower (hab : ∀ c, a c ≠ b c) (hA : Function.Injective A) (k : ℕ) :
    indepCount a b k * s ^ Fintype.card ι ≤
      whitney (vectorMatroid K (vec a b A)) (Fintype.card ι + k) := by
  classical
  have h1 : indepCount a b k * s ^ Fintype.card ι =
      Nat.card ({I : Finset α // Indep a b I ∧ #I = k} × (ι → Fin s)) := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Fintype.card_fun, Fintype.card_fin, indepCount]
  rw [h1]
  refine Nat.card_le_card_of_injective
    (fun q => ⟨(flatF q.1.1 q.2 : Set (α ⊕ ι × Fin s)), flatF_isFlat hab hA q.1.2.1 q.2, by
      rw [flatF_eRk, q.1.2.2]⟩) ?_
  rintro ⟨⟨I, hI⟩, f⟩ ⟨⟨I', hI'⟩, f'⟩ h
  have h2 : flatF I f = flatF I' f' := Finset.coe_injective (congrArg Subtype.val h)
  have h3 : I = I' := by
    ext v; rw [← inl_mem_flatF (f := f), h2, inl_mem_flatF]
  have h4 : f = f' := by
    funext c
    have : Sum.inr (c, f c) ∈ flatF I' f' := h2 ▸ inr_mem_flatF.2 rfl
    exact inr_mem_flatF.1 this
  subst h3; subst h4; rfl

/-- If two elements of the line of `c` lie in a flat, then the whole line and `e_{a c} + e_{b c}`
do. -/
theorem line_subset (hA : Function.Injective A) {F : Set (α ⊕ ι × Fin s)}
    (hF : (vectorMatroid K (vec a b A)).IsFlat F) {c : ι} {l : Fin s} (hl : Sum.inr (c, l) ∈ F)
    (ht : (∃ l', l' ≠ l ∧ Sum.inr (c, l') ∈ F) ∨ (Sum.inl (a c) ∈ F ∧ Sum.inl (b c) ∈ F))
    (l₁ : Fin s) : Sum.inr (c, l₁) ∈ F := by
  have hsub : ∀ x ∈ F, vec a b A x ∈ span K (vec a b A '' F) := fun x hx => subset_span ⟨x, hx, rfl⟩
  set t : α ⊕ ι → K := vec a b A (Sum.inl (a c)) + vec a b A (Sum.inl (b c)) with ht'
  have hdiff : ∀ l₁ l₂ : Fin s,
      vec a b A (Sum.inr (c, l₁)) = vec a b A (Sum.inr (c, l₂)) + (A l₁ - A l₂) • t := by
    intro l₁ l₂
    funext x
    rcases x with w | c'
    · simp only [ht', vec, ends, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
        Sum.inl.injEq, eq_comm (a := w)]
      ring
    · simp [ht', vec]
  have ht1 : t ∈ span K (vec a b A '' F) := by
    rcases ht with ⟨l', hne, hl'⟩ | ⟨h1, h2⟩
    · have h0 : A l' - A l ≠ 0 := sub_ne_zero.2 fun h => hne (hA h)
      have h3 : (A l' - A l) • t ∈ span K (vec a b A '' F) := by
        have := sub_mem (hsub _ hl') (hsub _ hl)
        rwa [hdiff l' l, add_sub_cancel_left] at this
      exact (smul_mem_iff _ h0).1 h3
    · exact add_mem (hsub _ h1) (hsub _ h2)
  rw [← hF.closure, vectorMatroid_mem_closure, hdiff l₁ l]
  exact add_mem (hsub _ hl) (smul_mem _ _ ht1)

open Classical in
/-- The code of a flat: its vertex set, and for every line the element in it, or whether the line
is contained in the flat. -/
noncomputable def code (F : Set (α ⊕ ι × Fin s)) : Finset α × (ι → Fin s ⊕ Prop) :=
  (univ.filter fun v => Sum.inl v ∈ F, fun c =>
    if h : ∃ l, ∀ l', Sum.inr (c, l') ∈ F ↔ l' = l then Sum.inl h.choose
    else Sum.inr (∃ l, Sum.inr (c, l) ∈ F))

theorem code_inl {F : Set (α ⊕ ι × Fin s)} {c : ι} {l : Fin s} (h : (code F).2 c = Sum.inl l)
    (l' : Fin s) : Sum.inr (c, l') ∈ F ↔ l' = l := by
  unfold code at h
  dsimp only at h
  split_ifs at h with h1
  rw [← Sum.inl.inj h]
  exact h1.choose_spec l'

theorem code_inr (hA : Function.Injective A) {F : Set (α ⊕ ι × Fin s)}
    (hF : (vectorMatroid K (vec a b A)).IsFlat F) {c : ι} {P : Prop}
    (h : (code F).2 c = Sum.inr P) (l' : Fin s) : Sum.inr (c, l') ∈ F ↔ P := by
  unfold code at h
  dsimp only at h
  split_ifs at h with h1
  rw [← Sum.inr.inj h]
  refine ⟨fun h2 => ⟨l', h2⟩, ?_⟩
  rintro ⟨l, hl⟩
  refine line_subset hA hF hl (Or.inl ?_) l'
  by_contra h3
  push Not at h3
  exact h1 ⟨l, fun l₁ => ⟨fun h4 => by_contra fun h5 => h3 l₁ h5 h4, fun h4 => h4 ▸ hl⟩⟩

theorem code_injective (hA : Function.Injective A) {F F' : Set (α ⊕ ι × Fin s)}
    (hF : (vectorMatroid K (vec a b A)).IsFlat F) (hF' : (vectorMatroid K (vec a b A)).IsFlat F')
    (h : code F = code F') : F = F' := by
  ext x
  rcases x with v | ⟨c, l⟩
  · have := congrArg (fun q => v ∈ q.1) h
    simpa [code] using this
  · rcases hc : (code F).2 c with l' | P
    · rw [code_inl hc, code_inl (h ▸ hc)]
    · rw [code_inr hA hF hc, code_inr hA hF' (h ▸ hc)]

theorem whitney_upper (hs : 2 ≤ s) (hA : Function.Injective A) (k : ℕ) :
    whitney (vectorMatroid K (vec a b A)) (Fintype.card ι + k) + 2 ^ Fintype.card α * s ^ Fintype.card ι ≤
      indepCount a b k * s ^ Fintype.card ι + 2 ^ Fintype.card α * (s + 2) ^ Fintype.card ι := by
  classical
  let good : Finset (Finset α × (ι → Fin s ⊕ Prop)) :=
    ((univ.filter fun I : Finset α => Indep a b I ∧ #I = k) ×ˢ (univ : Finset (ι → Fin s))).image
      fun q => (q.1, fun c => Sum.inl (q.2 c))
  let all : Finset (ι → Fin s ⊕ Prop) := univ.image fun (f : ι → Fin s) c => Sum.inl (f c)
  have hall : #all = s ^ Fintype.card ι := by
    rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    intro f f' h
    funext c
    exact Sum.inl.inj (congrFun h c)
  have hgood : #good ≤ indepCount a b k * s ^ Fintype.card ι := by
    refine Finset.card_image_le.trans (le_of_eq ?_)
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; rfl
  have hbad : #((univ : Finset (Finset α)) ×ˢ allᶜ) + 2 ^ Fintype.card α * s ^ Fintype.card ι =
      2 ^ Fintype.card α * (s + 2) ^ Fintype.card ι := by
    have h1 := Finset.card_add_card_compl all
    have h2 : Fintype.card (ι → Fin s ⊕ Prop) = (s + 2) ^ Fintype.card ι := by
      rw [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_prop]
    rw [Finset.card_product, Finset.card_univ, Fintype.card_finset, ← mul_add, ← h2, ← h1, hall,
      add_comm]
  have hmain : whitney (vectorMatroid K (vec a b A)) (Fintype.card ι + k) ≤
      #(good ∪ (univ : Finset (Finset α)) ×ˢ allᶜ) := by
    have e : ∀ T : Finset (Finset α × (ι → Fin s ⊕ Prop)), Nat.card {x // x ∈ T} = #T :=
      fun T => by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    rw [← e]
    refine Nat.card_le_card_of_injective (fun F => ⟨code F.1, ?_⟩) ?_
    · by_cases hF : (code F.1).2 ∈ all
      · obtain ⟨f, -, hf⟩ := Finset.mem_image.1 hF
        have h1 : ∀ c l, Sum.inr (c, l) ∈ F.1 ↔ l = f c := fun c =>
          code_inl (congrFun hf c).symm
        have h2 : F.1 = flatF (code F.1).1 f := by
          ext x
          rcases x with v | ⟨c, l⟩
          · rw [Finset.mem_coe, inl_mem_flatF]; simp [code]
          · rw [Finset.mem_coe, inr_mem_flatF, h1]
        have h3 : Indep a b (code F.1).1 := by
          intro c hc
          have h4 : ∀ v, v ∈ (code F.1).1 → Sum.inl v ∈ F.1 := by
            intro v hv; simpa [code] using hv
          have : Nontrivial (Fin s) := Fin.nontrivial_iff_two_le.2 hs
          obtain ⟨l, hl⟩ := exists_ne (f c)
          exact hl ((h1 c l).1 (line_subset hA F.2.1 ((h1 c (f c)).2 rfl)
            (Or.inr ⟨h4 _ hc.1, h4 _ hc.2⟩) l))
        have h5 : #(code F.1).1 = k := by
          have h6 := F.2.2
          rw [h2, flatF_eRk] at h6
          have h7 := Nat.cast_injective (R := ℕ∞) h6
          omega
        refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨((code F.1).1, f), ?_, ?_⟩)
        · exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨mem_univ _, h3, h5⟩, mem_univ _⟩
        · exact Prod.ext rfl hf
      · exact Finset.mem_union_right _
          (Finset.mem_product.2 ⟨mem_univ _, Finset.mem_compl.2 hF⟩)
    · intro F F' h
      exact Subtype.ext (code_injective hA F.2.1 F'.2.1 (congrArg Subtype.val h))
  have := Finset.card_union_le good ((univ : Finset (Finset α)) ×ˢ allᶜ)
  omega

end config

end GraphicFlatCounts
