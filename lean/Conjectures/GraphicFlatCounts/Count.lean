import Conjectures.GraphicFlatCounts.Incidence

/-! Lemma 3: almost all independent sets of the auxiliary graph lie in one side.

A configuration assigns to each side `i` and site `x` a local state in `Loc`, with `0` for the empty
state. -/

namespace GraphicFlatCounts

open Finset

variable {m p : ℕ} [Fact p.Prime] {Loc : Type*} [Fintype Loc] [DecidableEq Loc] [Zero Loc]

/-- Sites of one side. -/
abbrev Site (p : ℕ) := ZMod p × ZMod p

theorem card_site : Fintype.card (Site p) = p ^ 2 := by
  simp [Site, ZMod.card, sq]

/-- Incident sites of different sides are not both occupied. -/
def Compat (g : Fin m → Site p → Loc) : Prop :=
  ∀ i i', i < i' → ∀ x y, Inc p x y → g i x = 0 ∨ g i' y = 0

/-- The occupied sites. -/
def supp (h : Site p → Loc) : Finset (Site p) := univ.filter fun x => h x ≠ 0

/-- The sites of side `i'` that see an occupied site in `T`. -/
def nbr (b : Bool) (T : Finset (Site p)) : Finset (Site p) :=
  univ.filter fun y => ∃ x ∈ T, Inc' p b x y

theorem Compat.vanish {g : Fin m → Site p → Loc} (hg : Compat g) {i i' : Fin m} (h : i ≠ i') :
    ∀ y ∈ nbr (decide (i < i')) (supp (g i)), g i' y = 0 := by
  intro y hy
  obtain ⟨x, hx, hxy⟩ := (Finset.mem_filter.1 hy).2
  have hx' := (Finset.mem_filter.1 hx).2
  rcases lt_or_gt_of_ne h with h1 | h1
  · simp only [h1, decide_true, Inc', ite_true] at hxy
    exact (hg i i' h1 x y hxy).resolve_left hx'
  · have h2 : ¬ i < i' := not_lt.2 h1.le
    simp only [h2, decide_false, Inc'] at hxy
    exact (hg i' i h1 y x (by simpa using hxy)).resolve_right hx'

theorem Compat.card_supp_mul_le {g : Fin m → Site p → Loc} (hg : Compat g) {i i' : Fin m}
    (h : i ≠ i') : #(supp (g i')) * (#(supp (g i)) + p) ≤ p ^ 2 * p := by
  have h1 := inc_expansion p (decide (i < i')) (supp (g i))
  have h2 : #(supp (g i')) + #(nbr (decide (i < i')) (supp (g i))) ≤ p ^ 2 := by
    rw [← card_site (p := p), ← Finset.card_union_of_disjoint]
    · exact Finset.card_le_univ _
    · rw [Finset.disjoint_left]
      intro y hy hy'
      exact (Finset.mem_filter.1 hy).2 (hg.vanish h y hy')
  change _ ≤ #(nbr (decide (i < i')) (supp (g i))) * _ at h1
  nlinarith [Nat.mul_le_mul_right (#(supp (g i)) + p) h2]

theorem card_vanish (N : Finset (Site p)) :
    #(univ.filter fun h : Site p → Loc => ∀ y ∈ N, h y = 0) =
      Fintype.card Loc ^ (p ^ 2 - #N) := by
  have : (univ.filter fun h : Site p → Loc => ∀ y ∈ N, h y = 0) =
      Fintype.piFinset fun y => if y ∈ N then {0} else univ := by
    ext h
    rw [Finset.mem_filter_univ, Fintype.mem_piFinset]
    refine forall_congr' fun y => ?_
    by_cases hy : y ∈ N <;> simp [hy]
  rw [this, Fintype.card_piFinset]
  have h2 : ∀ y : Site p, #(if y ∈ N then ({0} : Finset Loc) else univ) =
      if y ∈ N then 1 else Fintype.card Loc := by
    intro y; by_cases hy : y ∈ N <;> simp [hy]
  simp only [h2]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  rw [Finset.filter_not, Finset.filter_univ_mem, Finset.card_sdiff_of_subset (subset_univ _),
    Finset.card_univ, card_site]

theorem card_small (t : ℕ) :
    #(univ.filter fun h : Site p → Loc => #(supp h) ≤ t) ≤ (p ^ 2 * Fintype.card Loc) ^ t := by
  classical
  let F : (Fin t → Site p × Loc) → (Site p → Loc) := fun l x =>
    if hx : ∃ k, (l k).1 = x then (l hx.choose).2 else 0
  have h1 : (univ.filter fun h : Site p → Loc => #(supp h) ≤ t) ⊆ univ.image F := by
    intro h hh
    rw [Finset.mem_filter_univ] at hh
    rw [Finset.mem_image]
    have hx0 : Nonempty (Site p) := inferInstance
    obtain ⟨e, he⟩ : ∃ e : Fin t → Site p, ∀ x ∈ supp h, ∃ k, e k = x := by
      let eq := (supp h).equivFin
      refine ⟨fun k => if hk : k.1 < #(supp h) then (eq.symm ⟨k.1, hk⟩).1 else hx0.some, ?_⟩
      intro x hx
      refine ⟨⟨(eq ⟨x, hx⟩).1, (eq ⟨x, hx⟩).2.trans_le hh⟩, ?_⟩
      simp
    refine ⟨fun k => (e k, h (e k)), mem_univ _, ?_⟩
    funext x
    by_cases hx : ∃ k, e k = x
    · have : F (fun k => (e k, h (e k))) x = h (e hx.choose) := by
        simp only [F]; rw [dif_pos hx]
      rw [this, hx.choose_spec]
    · have : F (fun k => (e k, h (e k))) x = 0 := by
        simp only [F]; rw [dif_neg hx]
      rw [this]
      by_contra h0
      exact hx (he x (Finset.mem_filter.2 ⟨mem_univ _, fun h => h0 h.symm⟩))
  refine (Finset.card_le_card h1).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_univ]
  simp [ZMod.card, sq]

theorem card_small' (L : ℕ) (hQ : 0 < Fintype.card Loc) :
    #(univ.filter fun h : Site p → Loc => #(supp h) ≤ L) ≤
      2 ^ (p ^ 2) * Fintype.card Loc ^ L := by
  classical
  have h1 : (univ.filter fun h : Site p → Loc => #(supp h) ≤ L) ⊆
      (univ.filter fun T : Finset (Site p) => #T ≤ L).biUnion fun T =>
        univ.filter fun h : Site p → Loc => ∀ y ∈ Tᶜ, h y = 0 := by
    intro h hh
    rw [Finset.mem_filter_univ] at hh
    rw [Finset.mem_biUnion]
    refine ⟨supp h, (Finset.mem_filter_univ _).2 hh, (Finset.mem_filter_univ _).2 fun y hy => ?_⟩
    by_contra h0
    exact (Finset.mem_compl.1 hy) (Finset.mem_filter.2 ⟨mem_univ _, h0⟩)
  refine (Finset.card_le_card h1).trans ((Finset.card_biUnion_le_card_mul _ _
    (Fintype.card Loc ^ L) ?_).trans ?_)
  · intro T hT
    rw [Finset.mem_filter_univ] at hT
    rw [card_vanish]
    refine Nat.pow_le_pow_right hQ ?_
    rw [Finset.card_compl, card_site]
    have : #T ≤ p ^ 2 := by rw [← card_site (p := p)]; exact Finset.card_le_univ _
    omega
  · refine Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans ?_)
    rw [Finset.card_univ, Fintype.card_finset, card_site]

open Classical in
/-- Configurations in which all sides except `i` have at most `t` occupied sites. -/
noncomputable def caseB (i : Fin m) (t : ℕ) : Finset (Fin m → Site p → Loc) :=
  univ.filter fun g => Compat g ∧ (∀ l, l ≠ i → #(supp (g l)) ≤ t) ∧
    (t = 0 ∨ ∃ j, j ≠ i ∧ #(supp (g j)) = t) ∧ t + p ≤ 4 * m * p

theorem card_caseB_le (i : Fin m) (t G : ℕ) (hG : 4 * m * G ≤ p) (hQ : 0 < Fintype.card Loc) :
    #(caseB (p := p) (Loc := Loc) i t) ≤
      Fintype.card Loc ^ (p ^ 2 - t * G) * ((p ^ 2 * Fintype.card Loc) ^ m) ^ t := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hm : 0 < m := i.pos
  let f : (Fin m → Site p → Loc) → (Fin m → Site p → Loc) := fun g => Function.update g i 0
  have hfib : ∀ g' ∈ (caseB (p := p) (Loc := Loc) i t).image f,
      #{g ∈ caseB (p := p) (Loc := Loc) i t | f g = g'} ≤
        Fintype.card Loc ^ (p ^ 2 - t * G) := by
    intro g' hg'
    obtain ⟨g0, hg0, rfl⟩ := Finset.mem_image.1 hg'
    have hsame : ∀ g, f g = f g0 → ∀ l, l ≠ i → g l = g0 l := by
      intro g hg l hl
      have := congrFun hg l
      simpa [f, Function.update_of_ne hl] using this
    obtain ⟨-, hg0c, hg0s, hg0t, htp⟩ := Finset.mem_filter.1 hg0
    obtain ⟨N, hN, hN'⟩ : ∃ N : Finset (Site p), t * G ≤ #N ∧
        ∀ g ∈ caseB (p := p) (Loc := Loc) i t, f g = f g0 → ∀ y ∈ N, g i y = 0 := by
      rcases hg0t with h0 | ⟨j, hj, hjt⟩
      · exact ⟨∅, by simp [h0], by simp⟩
      · refine ⟨nbr (decide (j < i)) (supp (g0 j)), ?_, ?_⟩
        · have h1 := inc_expansion p (decide (j < i)) (supp (g0 j))
          change _ ≤ #(nbr (decide (j < i)) (supp (g0 j))) * _ at h1
          rw [hjt] at h1
          set N := #(nbr (decide (j < i)) (supp (g0 j)))
          have h2 : (t * p) * p ≤ (4 * m * N) * p := by
            calc (t * p) * p = t * p ^ 2 := by ring
              _ ≤ N * (t + p) := h1
              _ ≤ N * (4 * m * p) := Nat.mul_le_mul_left _ htp
              _ = (4 * m * N) * p := by ring
          have h3 := Nat.le_of_mul_le_mul_right h2 hp
          have h4 : (4 * m) * (t * G) ≤ (4 * m) * N := by
            calc (4 * m) * (t * G) = t * (4 * m * G) := by ring
              _ ≤ t * p := Nat.mul_le_mul_left _ hG
              _ ≤ _ := h3
          exact Nat.le_of_mul_le_mul_left h4 (by positivity)
        · intro g hg hfg
          rw [← hsame g hfg j hj]
          exact (Finset.mem_filter.1 hg).2.1.vanish hj
    calc #{g ∈ caseB (p := p) (Loc := Loc) i t | f g = f g0}
        ≤ #(univ.filter fun h : Site p → Loc => ∀ y ∈ N, h y = 0) := by
          refine Finset.card_le_card_of_injOn (fun g => g i) ?_ ?_
          · intro g hg
            obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hg
            exact Finset.mem_filter.2 ⟨mem_univ _, hN' g h1 h2⟩
          · intro g hg g1 hg1 h
            have e1 := hsame g (Finset.mem_filter.1 hg).2
            have e2 := hsame g1 (Finset.mem_filter.1 hg1).2
            funext l
            by_cases hl : l = i
            · subst hl; exact h
            · rw [e1 l hl, e2 l hl]
      _ = Fintype.card Loc ^ (p ^ 2 - #N) := card_vanish N
      _ ≤ _ := Nat.pow_le_pow_right hQ (by omega)
  refine (Finset.card_le_mul_card_image _ _ hfib).trans (Nat.mul_le_mul_left _ ?_)
  have hsub : (caseB (p := p) (Loc := Loc) i t).image f ⊆
      Fintype.piFinset fun _ : Fin m => univ.filter fun h : Site p → Loc =>
        #(supp h) ≤ t := by
    intro g' hg'
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hg'
    rw [Fintype.mem_piFinset]
    intro l
    rw [Finset.mem_filter_univ]
    by_cases hl : l = i
    · subst hl; simp [f, supp]
    · simpa [f, Function.update_of_ne hl] using (Finset.mem_filter.1 hg).2.2.1 l hl
  refine (Finset.card_le_card hsub).trans ?_
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
    mul_comm m t, pow_mul]
  exact Nat.pow_le_pow_left (card_small t) m

open Classical in
theorem compat_cover (hm : 0 < m) (g : Fin m → Site p → Loc) (hg : Compat g) :
    (∀ i, #(supp (g i)) ≤ p ^ 2 / (4 * m)) ∨
      ∃ i, ∃ t ∈ range (4 * m * p), g ∈ caseB (p := p) (Loc := Loc) i t := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => #(supp (g i))
  set t := (univ.erase i).sup fun l => #(supp (g l)) with ht
  have h1 : ∀ l, l ≠ i → #(supp (g l)) ≤ t := fun l hl =>
    Finset.le_sup (f := fun l => #(supp (g l))) (Finset.mem_erase.2 ⟨hl, mem_univ l⟩)
  have h2 : t = 0 ∨ ∃ j, j ≠ i ∧ #(supp (g j)) = t := by
    rcases (univ.erase i).eq_empty_or_nonempty with h | h
    · left; rw [ht, h]; rfl
    · right
      obtain ⟨j, hj, hjt⟩ := Finset.exists_mem_eq_sup _ h fun l => #(supp (g l))
      exact ⟨j, (Finset.mem_erase.1 hj).1, hjt.symm⟩
  by_cases h3 : t + p ≤ 4 * m * p
  · right
    exact ⟨i, t, Finset.mem_range.2 (by omega), Finset.mem_filter.2 ⟨mem_univ _, hg, h1, h2, h3⟩⟩
  · left
    push Not at h3
    have h4 : 4 * m * p ≥ p := Nat.le_mul_of_pos_left _ (by omega)
    obtain ⟨j, hj, hjt⟩ := h2.resolve_left (by omega)
    intro l
    obtain ⟨k, hk, hkt⟩ : ∃ k, k ≠ l ∧ t ≤ #(supp (g k)) := by
      by_cases hl : l = i
      · exact ⟨j, hl ▸ hj, hjt.ge⟩
      · exact ⟨i, Ne.symm hl, hjt ▸ hi j⟩
    have h5 := hg.card_supp_mul_le hk
    rw [Nat.le_div_iff_mul_le (by omega)]
    refine le_of_mul_le_mul_right (a := p) ?_ hp
    calc #(supp (g l)) * (4 * m) * p = #(supp (g l)) * (4 * m * p) := by ring
      _ ≤ #(supp (g l)) * (#(supp (g k)) + p) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := h5

open Classical in
/-- Lemma 3. -/
theorem card_compat_le (hm : 0 < m) (G : ℕ) (hG : 4 * m * G ≤ p) (hQ : 0 < Fintype.card Loc)
    (h1 : 2 * (p ^ 2 * Fintype.card Loc) ^ m ≤ Fintype.card Loc ^ G)
    (h2 : (2 ^ (p ^ 2) * Fintype.card Loc ^ (p ^ 2 / (4 * m))) ^ m ≤ Fintype.card Loc ^ (p ^ 2)) :
    (#(univ.filter fun g : Fin m → Site p → Loc => Compat g) : ℝ) ≤
      3 * m * (Fintype.card Loc : ℝ) ^ (p ^ 2) := by
  set Q := Fintype.card Loc with hQdef
  set A : Finset (Fin m → Site p → Loc) :=
    univ.filter fun g => ∀ i, #(supp (g i)) ≤ p ^ 2 / (4 * m) with hA
  have hAcard : #A ≤ Q ^ (p ^ 2) := by
    have : A = Fintype.piFinset fun _ : Fin m => univ.filter fun h : Site p → Loc =>
        #(supp h) ≤ p ^ 2 / (4 * m) := by
      ext g; rw [Fintype.mem_piFinset, hA, Finset.mem_filter_univ]
      refine forall_congr' fun i => ?_
      rw [Finset.mem_filter_univ]
    rw [this, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (Nat.pow_le_pow_left (card_small' _ hQ) m).trans h2
  have hB : ∀ i t, (#(caseB (m := m) (p := p) (Loc := Loc) i t) : ℝ) ≤
      (Q : ℝ) ^ (p ^ 2) * (1 / 2) ^ t := by
    intro i t
    by_cases ht : t + p ≤ 4 * m * p
    · have h3 : t * G ≤ p ^ 2 := by
        refine le_of_mul_le_mul_left (a := 4 * m) ?_ (by omega)
        calc 4 * m * (t * G) = t * (4 * m * G) := by ring
          _ ≤ (4 * m * p) * p := Nat.mul_le_mul (by omega) hG
          _ = 4 * m * p ^ 2 := by ring
      have h4 : #(caseB (m := m) (p := p) (Loc := Loc) i t) * 2 ^ t ≤ Q ^ (p ^ 2) := by
        calc #(caseB (m := m) (p := p) (Loc := Loc) i t) * 2 ^ t
            ≤ (Q ^ (p ^ 2 - t * G) * ((p ^ 2 * Q) ^ m) ^ t) * 2 ^ t :=
              Nat.mul_le_mul_right _ (card_caseB_le i t G hG hQ)
          _ = Q ^ (p ^ 2 - t * G) * (2 * (p ^ 2 * Q) ^ m) ^ t := by rw [mul_pow 2]; ring
          _ ≤ Q ^ (p ^ 2 - t * G) * (Q ^ G) ^ t :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 t)
          _ = Q ^ (p ^ 2) := by
              rw [← pow_mul, ← pow_add]; congr 1
              rw [mul_comm G t]; omega
      have h5 : (#(caseB (m := m) (p := p) (Loc := Loc) i t) : ℝ) * 2 ^ t ≤ (Q : ℝ) ^ (p ^ 2) := by
        exact_mod_cast h4
      rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact h5
    · have : caseB (m := m) (p := p) (Loc := Loc) i t = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun g _ h => ht h.2.2.2
      rw [this]; simp only [Finset.card_empty, Nat.cast_zero]; positivity
  have hcov : (univ.filter fun g : Fin m → Site p → Loc => Compat g) ⊆
      A ∪ univ.biUnion fun i => (range (4 * m * p)).biUnion fun t =>
        caseB (m := m) (p := p) (Loc := Loc) i t := by
    intro g hg
    rw [Finset.mem_filter_univ] at hg
    rcases compat_cover hm g hg with h | ⟨i, t, ht, h⟩
    · exact Finset.mem_union_left _ ((Finset.mem_filter_univ _).2 h)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, mem_univ _,
        Finset.mem_biUnion.2 ⟨t, ht, h⟩⟩)
  have hsum : (#(univ.filter fun g : Fin m → Site p → Loc => Compat g) : ℝ) ≤
      #A + ∑ i : Fin m, ∑ t ∈ range (4 * m * p),
        (#(caseB (m := m) (p := p) (Loc := Loc) i t) : ℝ) := by
    have := (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun i _ => Finset.card_biUnion_le)) _))
    exact_mod_cast this
  have hQ0 : (0 : ℝ) ≤ (Q : ℝ) ^ (p ^ 2) := by positivity
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  calc _ ≤ _ := hsum
    _ ≤ (Q : ℝ) ^ (p ^ 2) + ∑ i : Fin m, (Q : ℝ) ^ (p ^ 2) * 2 := by
        refine add_le_add (by exact_mod_cast hAcard) (Finset.sum_le_sum fun i _ => ?_)
        refine (Finset.sum_le_sum fun t _ => hB i t).trans ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_geometric_two_le _) hQ0
    _ = (1 + 2 * m) * (Q : ℝ) ^ (p ^ 2) := by simp; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hQ0
        linarith

end GraphicFlatCounts
