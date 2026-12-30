import Conjectures.GraphicFlatCounts.VectorMatroid

/-! Theorem 2: consecutive Whitney numbers of simple representable matroids can have any prescribed
ratios, up to a given error. -/

namespace GraphicFlatCounts

open Finset Filter Topology

section joins

variable (m : ℕ) (n : ℕ → ℕ)

/-- The vertices `(a, j, x)` of the join of the graphs `F_1, …, F_m`: here `F_a` is the disjoint
union of `a` cliques with `n a` vertices, `j` is the clique and `x` the vertex in it. -/
def joinVerts : Finset (ℕ × ℕ × ℕ) :=
  (range (m + 1)).biUnion fun a => ({a} : Finset ℕ) ×ˢ (range a ×ˢ range (n a))

theorem mem_joinVerts {x : ℕ × ℕ × ℕ} :
    x ∈ joinVerts m n ↔ x.1 ≤ m ∧ x.2.1 < x.1 ∧ x.2.2 < n x.1 := by
  obtain ⟨a, j, y⟩ := x
  simp only [joinVerts, Finset.mem_biUnion, Finset.mem_range, Finset.mem_product,
    Finset.mem_singleton]
  constructor
  · rintro ⟨a', h, rfl, h1, h2⟩; exact ⟨by omega, h1, h2⟩
  · rintro ⟨h, h1, h2⟩; exact ⟨a, by omega, rfl, h1, h2⟩

abbrev JV := {x : ℕ × ℕ × ℕ // x ∈ joinVerts m n}

/-- Two vertices are adjacent if they lie in different parts or in the same clique. -/
def JAdj (x y : JV m n) : Prop := x ≠ y ∧ (x.1.1 = y.1.1 → x.1.2.1 = y.1.2.1)

instance : DecidablePred fun q : JV m n × JV m n => JAdj m n q.1 q.2 := fun _ => by
  unfold JAdj; infer_instance

abbrev JE := {q : JV m n × JV m n // JAdj m n q.1 q.2}

/-- The number of independent `k`-sets of the join. -/
noncomputable def joinCount (k : ℕ) : ℕ :=
  indepCount (fun e : JE m n => e.1.1) (fun e : JE m n => e.1.2) k

variable {m n}

theorem join_indep_iff {I : Finset (JV m n)} :
    Indep (fun e : JE m n => e.1.1) (fun e : JE m n => e.1.2) I ↔
      ∀ x ∈ I, ∀ y ∈ I, x ≠ y → x.1.1 = y.1.1 ∧ x.1.2.1 ≠ y.1.2.1 := by
  constructor
  · intro h x hx y hy hxy
    by_contra hcon
    refine h ⟨(x, y), hxy, fun h1 => ?_⟩ ⟨hx, hy⟩
    by_contra h2
    exact hcon ⟨h1, h2⟩
  · rintro h ⟨⟨x, y⟩, hxy, h1⟩ ⟨hx, hy⟩
    have h2 := h x hx y hy hxy
    exact h2.2 (h1 h2.1)

/-- The vertex of the `j`-th clique of the part `k` chosen by `g`. -/
def elem {k : ℕ} (hk : k ≤ m) (g : Fin k → Fin (n k)) (j : Fin k) : JV m n :=
  ⟨(k, j, g j), (mem_joinVerts m n).2 ⟨hk, j.2, (g j).2⟩⟩

theorem elem_injective {k : ℕ} (hk : k ≤ m) (g : Fin k → Fin (n k)) :
    Function.Injective (elem hk g) := by
  intro j j' h
  have h1 : (j : ℕ) = j' := congrArg (fun x : JV m n => x.1.2.1) h
  exact Fin.ext h1

/-- The transversal chosen by `g`. -/
def trans {k : ℕ} (hk : k ≤ m) (g : Fin k → Fin (n k)) : Finset (JV m n) := univ.image (elem hk g)

theorem trans_card {k : ℕ} (hk : k ≤ m) (g : Fin k → Fin (n k)) : #(trans hk g) = k := by
  rw [trans, Finset.card_image_of_injective _ (elem_injective hk g), Finset.card_univ,
    Fintype.card_fin]

theorem trans_injective {k : ℕ} (hk : k ≤ m) :
    Function.Injective (trans (n := n) hk) := by
  intro g g' h
  funext j
  have h1 : elem hk g j ∈ trans hk g' := h ▸ Finset.mem_image_of_mem _ (mem_univ j)
  obtain ⟨j', -, h2⟩ := Finset.mem_image.1 h1
  have h3 : (j' : ℕ) = j := congrArg (fun x : JV m n => x.1.2.1) h2
  have h4 : (g' j' : ℕ) = g j := congrArg (fun x : JV m n => x.1.2.2) h2
  have h5 : j' = j := Fin.ext h3
  subst h5
  exact Fin.ext h4.symm

theorem joinCount_lower {k : ℕ} (hk : k ≤ m) : n k ^ k ≤ joinCount m n k := by
  classical
  have h1 : #(univ.image (trans (n := n) hk)) = n k ^ k := by
    rw [Finset.card_image_of_injective _ (trans_injective hk), Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  rw [← h1]
  refine Finset.card_le_card fun I hI => ?_
  obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hI
  refine Finset.mem_filter.2 ⟨mem_univ _, join_indep_iff.2 ?_, trans_card hk g⟩
  intro x hx y hy hxy
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 hy
  exact ⟨rfl, fun h => hxy (by rw [show j = j' from Fin.ext h])⟩

/-- The vertices of one part. -/
def part (m : ℕ) (n : ℕ → ℕ) (a : ℕ) : Finset (JV m n) := univ.filter fun x => x.1.1 = a

theorem part_card_le (a : ℕ) : #(part m n a) ≤ a * n a := by
  have : #(range a ×ˢ range (n a)) = a * n a := by simp
  rw [← this]
  refine Finset.card_le_card_of_injOn (fun x => x.1.2) ?_ ?_
  · intro x hx
    have h1 : x.1.1 = a := (Finset.mem_filter.1 hx).2
    have h2 := (mem_joinVerts m n).1 x.2
    rw [h1] at h2
    exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_range.2 h2.2.1, Finset.mem_range.2 h2.2.2⟩)
  · intro x hx y hy h
    have h1 : x.1.1 = a := (Finset.mem_filter.1 hx).2
    have h2 : y.1.1 = a := (Finset.mem_filter.1 hy).2
    exact Subtype.ext (Prod.ext (h1.trans h2.symm) h)

theorem joinCount_upper {k : ℕ} (hk0 : 1 ≤ k) (hk : k ≤ m) :
    joinCount m n k ≤ n k ^ k + ∑ a ∈ Ioc k m, (a * n a) ^ k := by
  classical
  have hcov : (univ.filter fun I : Finset (JV m n) =>
      Indep (fun e : JE m n => e.1.1) (fun e : JE m n => e.1.2) I ∧ #I = k) ⊆
      univ.image (trans (n := n) hk) ∪ (Ioc k m).biUnion fun a => powersetCard k (part m n a) := by
    intro I hI
    obtain ⟨hI1, hI2⟩ := (Finset.mem_filter.1 hI).2
    rw [join_indep_iff] at hI1
    obtain ⟨x0, hx0⟩ : I.Nonempty := Finset.card_pos.1 (by omega)
    have ha : ∀ x ∈ I, x.1.1 = x0.1.1 := by
      intro x hx
      by_cases h : x = x0
      · rw [h]
      · exact (hI1 x hx x0 hx0 h).1
    have hinj : Set.InjOn (fun x : JV m n => x.1.2.1) I := by
      intro x hx y hy h
      by_contra hne
      exact (hI1 x hx y hy hne).2 h
    have hsub : I.image (fun x : JV m n => x.1.2.1) ⊆ range x0.1.1 := by
      intro j hj
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hj
      have h1 := (mem_joinVerts m n).1 x.2
      rw [Finset.mem_range, ← ha x hx]; exact h1.2.1
    have hle : k ≤ x0.1.1 := by
      have := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injOn hinj, hI2, Finset.card_range] at this
    have hm := ((mem_joinVerts m n).1 x0.2).1
    rcases hle.eq_or_lt with heq | hlt
    · refine Finset.mem_union_left _ ?_
      have himg : I.image (fun x : JV m n => x.1.2.1) = range k := by
        refine Finset.eq_of_subset_of_card_le (heq ▸ hsub) ?_
        rw [Finset.card_image_of_injOn hinj, hI2, Finset.card_range]
      have hex : ∀ j : Fin k, ∃ x ∈ I, x.1.2.1 = j := by
        intro j
        have : (j : ℕ) ∈ I.image (fun x : JV m n => x.1.2.1) := by
          rw [himg]; exact Finset.mem_range.2 j.2
        exact Finset.mem_image.1 this
      choose f hf hfj using hex
      have hlt : ∀ j, (f j).1.2.2 < n k := by
        intro j
        have h1 := (mem_joinVerts m n).1 (f j).2
        rw [ha _ (hf j), ← heq] at h1
        exact h1.2.2
      refine Finset.mem_image.2 ⟨fun j => ⟨(f j).1.2.2, hlt j⟩, mem_univ _, ?_⟩
      refine Finset.eq_of_subset_of_card_le ?_ (by rw [trans_card, hI2])
      intro x hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
      have : elem hk (fun j => ⟨(f j).1.2.2, hlt j⟩) j = f j :=
        Subtype.ext (Prod.ext (heq.trans (ha _ (hf j)).symm) (Prod.ext (hfj j).symm rfl))
      rw [this]; exact hf j
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨x0.1.1, Finset.mem_Ioc.2 ⟨hlt, hm⟩, ?_⟩)
      exact Finset.mem_powersetCard.2
        ⟨fun x hx => Finset.mem_filter.2 ⟨mem_univ _, ha x hx⟩, hI2⟩
  refine (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans ?_)
  refine Nat.add_le_add ?_ (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun a _ => ?_))
  · refine Finset.card_image_le.trans (le_of_eq ?_)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  · rw [Finset.card_powersetCard]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (part_card_le a) k)

/-- The first `m` independence numbers of the joins can be made proportional to `c 1, …, c m`. -/
theorem exists_join (m : ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ → ℕ, ∃ L : ℝ, 0 < L ∧
      ∀ k, 1 ≤ k → k ≤ m → |(joinCount m n k : ℝ) / L - c k| < ε := by
  set M := m.factorial with hM
  let r : ℕ → ℝ := fun a => c a ^ (1 / (a : ℝ))
  let n : ℕ → ℕ → ℕ := fun t a => ⌈r a * (t : ℝ) ^ (M / a)⌉₊
  have hr : ∀ a, 0 ≤ r a := fun a => (Real.rpow_pos_of_pos (hc a) _).le
  have hrk : ∀ k, 1 ≤ k → r k ^ k = c k := by
    intro k hk
    have : (k : ℝ) ≠ 0 := by positivity
    simp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hc k).le, one_div, inv_mul_cancel₀ this, Real.rpow_one]
  have hdvd : ∀ a, 1 ≤ a → a ≤ m → a * (M / a) = M := fun a h1 h2 =>
    Nat.mul_div_cancel' (Nat.dvd_factorial h1 h2)
  have hM0 : 0 < M := Nat.factorial_pos m
  have hquot : ∀ a, 1 ≤ a → a ≤ m → M / a ≠ 0 := by
    intro a h1 h2 h3
    have := hdvd a h1 h2
    rw [h3, mul_zero] at this
    omega
  have hn : ∀ a, 1 ≤ a → a ≤ m →
      Tendsto (fun t : ℕ => (n t a : ℝ) / (t : ℝ) ^ (M / a)) atTop (𝓝 (r a)) := by
    intro a h1 h2
    exact (tendsto_nat_ceil_mul_div_atTop (hr a)).comp
      ((tendsto_pow_atTop (hquot a h1 h2)).comp tendsto_natCast_atTop_atTop)
  have hmain : ∀ k, 1 ≤ k → k ≤ m →
      Tendsto (fun t : ℕ => (n t k : ℝ) ^ k / (t : ℝ) ^ M) atTop (𝓝 (c k)) := by
    intro k h1 h2
    have := (hn k h1 h2).pow k
    rw [hrk k h1] at this
    refine this.congr fun t => ?_
    rw [div_pow, ← pow_mul, mul_comm (M / k), hdvd k h1 h2]
  have hsmall : ∀ k a, 1 ≤ k → k < a → a ≤ m →
      Tendsto (fun t : ℕ => ((a : ℝ) * n t a) ^ k / (t : ℝ) ^ M) atTop (𝓝 0) := by
    intro k a h1 h2 h3
    have hlt : M / a * k < M := by
      have h4 := hdvd a (by omega) h3
      have h5 := Nat.pos_of_ne_zero (hquot a (by omega) h3)
      calc M / a * k < M / a * a := Nat.mul_lt_mul_of_pos_left h2 h5
        _ = M := by rw [mul_comm, h4]
    have h6 : Tendsto (fun t : ℕ => (t : ℝ) ^ (M / a * k) / (t : ℝ) ^ M) atTop (𝓝 0) :=
      (tendsto_pow_div_pow_atTop_zero hlt).comp tendsto_natCast_atTop_atTop
    have h7 := (((hn a (by omega) h3).pow k).const_mul ((a : ℝ) ^ k)).mul h6
    rw [mul_zero] at h7
    refine h7.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have : (t : ℝ) ≠ 0 := by positivity
    rw [div_pow, ← pow_mul, mul_pow]
    field_simp
  have hev : ∀ k ∈ Icc 1 m, ∀ᶠ t : ℕ in atTop,
      |(joinCount m (n t) k : ℝ) / (t : ℝ) ^ M - c k| < ε := by
    intro k hk
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hk
    have hup : Tendsto (fun t : ℕ => (n t k : ℝ) ^ k / (t : ℝ) ^ M +
        ∑ a ∈ Ioc k m, ((a : ℝ) * n t a) ^ k / (t : ℝ) ^ M) atTop (𝓝 (c k)) := by
      have h3 : Tendsto (fun t : ℕ => ∑ a ∈ Ioc k m, ((a : ℝ) * n t a) ^ k / (t : ℝ) ^ M) atTop
          (𝓝 (∑ _a ∈ Ioc k m, (0 : ℝ))) :=
        tendsto_finsetSum _ fun a ha =>
          hsmall k a h1 (Finset.mem_Ioc.1 ha).1 (Finset.mem_Ioc.1 ha).2
      have h4 := (hmain k h1 h2).add h3
      rwa [Finset.sum_const_zero, add_zero] at h4
    have hlim : Tendsto (fun t : ℕ => (joinCount m (n t) k : ℝ) / (t : ℝ) ^ M) atTop (𝓝 (c k)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le (hmain k h1 h2) hup ?_ ?_
      · intro t
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact_mod_cast joinCount_lower (n := n t) h2
      · intro t
        dsimp only
        rw [← Finset.sum_div, ← add_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact_mod_cast joinCount_upper (n := n t) h1 h2
    have := (Metric.tendsto_nhds.1 hlim) ε hε
    simpa [Real.dist_eq] using this
  obtain ⟨t, ht, ht0⟩ :=
    (((Finset.eventually_all _).2 hev).and (eventually_gt_atTop 0)).exists
  exact ⟨n t, (t : ℝ) ^ M, by positivity, fun k h1 h2 => ht k (Finset.mem_Icc.2 ⟨h1, h2⟩)⟩

end joins

/-- **Theorem 2.** Given positive reals `c 1, …, c m` and `ε > 0`, there are `q₀`, `N` and `lam > 0`
such that over every field with at least `q₀` elements some simple representable matroid has
`|lam * W_{N+k} - c k| < ε` for `k = 1, …, m`. -/
theorem exists_vectorMatroid_ratios (m : ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k) (ε : ℝ) (hε : 0 < ε) :
    ∃ (q₀ N : ℕ) (lam : ℝ), 0 < lam ∧
      ∀ (K : Type*) [Field K], (q₀ : Cardinal) ≤ Cardinal.mk K →
        ∃ (ι κ : Type) (_ : Finite ι) (_ : Finite κ) (v : ι → κ → K),
          (∀ x y, (vectorMatroid K v).Indep {x, y}) ∧
          ∀ k, 1 ≤ k → k ≤ m → |lam * whitney (vectorMatroid K v) (N + k) - c k| < ε := by
  obtain ⟨n, L, hL, hn⟩ := exists_join m c hc (half_pos hε)
  set N := Fintype.card (JE m n) with hN
  set C : ℝ := 2 ^ Fintype.card (JV m n) with hC
  have hlim : Tendsto (fun s : ℕ => C * ((1 + (2 : ℝ) / s) ^ N - 1) / L) atTop (𝓝 0) := by
    have h1 := (((tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).const_add 1).pow N).sub_const 1
    have h2 := (h1.const_mul C).div_const L
    simpa using h2
  obtain ⟨s, hs, hs2⟩ := ((hlim.eventually (gt_mem_nhds (half_pos hε))).and
    (eventually_ge_atTop 2)).exists
  have hs0 : (0 : ℝ) < s := by positivity
  refine ⟨s, N, 1 / ((s : ℝ) ^ N * L), by positivity, fun K _ hK => ?_⟩
  obtain ⟨A⟩ : Nonempty (Fin s ↪ K) := by
    rw [← Cardinal.lift_mk_le']
    simpa using hK
  let a : JE m n → JV m n := fun e => e.1.1
  let b : JE m n → JV m n := fun e => e.1.2
  have hab : ∀ e, a e ≠ b e := fun e => e.2.1
  refine ⟨JV m n ⊕ JE m n × Fin s, JV m n ⊕ JE m n, inferInstance, inferInstance, vec a b A,
    vec_simple hab A.injective hs2, fun k h1 h2 => ?_⟩
  have lo := whitney_lower (K := K) (A := A) hab A.injective k
  have up := whitney_upper (K := K) (a := a) (b := b) (A := A) hs2 A.injective k
  have hk := hn k h1 h2
  change |((indepCount a b k : ℕ) : ℝ) / L - c k| < ε / 2 at hk
  rw [← hN] at lo up
  set W := whitney (vectorMatroid K (vec a b A)) (N + k)
  set i := indepCount a b k
  have lo' : (i : ℝ) * (s : ℝ) ^ N ≤ W := by exact_mod_cast lo
  have up' : (W : ℝ) + C * (s : ℝ) ^ N ≤ i * (s : ℝ) ^ N + C * ((s : ℝ) + 2) ^ N := by
    rw [hC]; exact_mod_cast up
  have hP : (0 : ℝ) < (s : ℝ) ^ N := by positivity
  have hexp : ((s : ℝ) + 2) ^ N = (s : ℝ) ^ N * (1 + 2 / s) ^ N := by
    rw [← mul_pow]; congr 1; field_simp
  rw [hexp] at up'
  have e1 : 1 / ((s : ℝ) ^ N * L) * W - (i : ℝ) / L = (W - i * (s : ℝ) ^ N) / ((s : ℝ) ^ N * L) := by
    field_simp
  have h3 : 0 ≤ 1 / ((s : ℝ) ^ N * L) * W - (i : ℝ) / L := by
    rw [e1]; exact div_nonneg (by linarith) (by positivity)
  have h4 : 1 / ((s : ℝ) ^ N * L) * W - (i : ℝ) / L < ε / 2 := by
    refine lt_of_le_of_lt ?_ hs
    rw [e1, div_le_div_iff₀ (by positivity) hL]
    have h5 : (W : ℝ) - i * (s : ℝ) ^ N ≤ C * ((1 + (2 : ℝ) / s) ^ N - 1) * (s : ℝ) ^ N := by
      linarith
    calc ((W : ℝ) - i * (s : ℝ) ^ N) * L ≤ C * ((1 + (2 : ℝ) / s) ^ N - 1) * (s : ℝ) ^ N * L :=
          mul_le_mul_of_nonneg_right h5 hL.le
      _ = _ := by ring
  rw [abs_lt] at hk ⊢
  constructor <;> linarith [hk.1, hk.2]

end GraphicFlatCounts
