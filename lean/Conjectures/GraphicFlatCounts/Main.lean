import Conjectures.GraphicFlatCounts.Auxiliary
import Conjectures.GraphicFlatCounts.Concentration
import Conjectures.GraphicFlatCounts.CycleMatroid

/-! Theorem 1: flat counts of bipartite graphs can have arbitrarily many peaks. -/

namespace GraphicFlatCounts

open Finset

variable {m p : ℕ} [Fact p.Prime] {s : ℕ}

/-- The graph of the theorem. -/
abbrev gr (m p s : ℕ) [Fact p.Prime] : SimpleGraph (Vert (AV m p) (AE m p) s) :=
  gadget (endA m p) (endB m p) s

/-- The rank that belongs to a pair of states. -/
def rk (i : Fin m) (q : (Site p × Fin m → Fin 9) × (AE m p × Fin s → Fin 3)) : ℕ :=
  ∑ y, #(dec (kind i y.2) (q.1 y)) + #(univ.filter fun c => q.2 c ≠ 0)

open Classical in
theorem card_rk_le (i : Fin m) (k : ℕ) :
    #(univ.filter fun q => rk (p := p) (s := s) i q = k) ≤ flatCount (gr m p s) k := by
  have h1 : #(univ.filter fun q => rk (p := p) (s := s) i q = k) =
      #((univ.filter fun q => rk (p := p) (s := s) i q = k).image
        fun q => (phaseSet i q.1, q.2)) := by
    refine (Finset.card_image_of_injective _ ?_).symm
    intro q q' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext (phaseSet_injective i h1) h2
  rw [h1]
  refine flatCount_ge (endA m p) (endB m p) (endA_ne_endB m p) k _ fun q hq => ?_
  obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hq
  refine ⟨phaseSet_indep i q'.1, ?_⟩
  rw [phaseSet_card]
  exact (Finset.mem_filter.1 hq').2

/-- The mean of the size at one component. -/
noncomputable def avg (b : Bool) : ℝ := if b then 13 / 9 else 12 / 9

/-- The mean rank of the phase `i`. -/
noncomputable def mean (m p s : ℕ) [Fact p.Prime] (i : ℕ) : ℝ :=
  (p : ℝ) ^ 2 * (12 * m + i + 1) / 9 + 2 / 3 * (Fintype.card (AE m p) * s)

theorem sum_avg (i : Fin m) :
    ∑ y : Site p × Fin m, avg (kind i y.2) = (p : ℝ) ^ 2 * (12 * m + i + 1) / 9 := by
  rw [Fintype.sum_prod_type]
  have h1 : ∑ j : Fin m, avg (kind i j) = (12 * m + i + 1) / 9 := by
    have h2 : ∀ j : Fin m, avg (kind i j) = 12 / 9 + if j ≤ i then (1 / 9 : ℝ) else 0 := by
      intro j; by_cases h : j ≤ i <;> simp [avg, kind, h]; norm_num
    simp_rw [h2]
    rw [Finset.sum_add_distrib, ← Finset.sum_filter]
    have h3 : (univ.filter fun j : Fin m => j ≤ i) = Finset.Iic i := by ext; simp
    rw [h3]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fin.card_Iic, nsmul_eq_mul]
    push_cast; ring
  simp only [h1, Finset.sum_const, Finset.card_univ, card_site, nsmul_eq_mul]
  push_cast; ring

open Classical in
/-- Half of all pairs have a rank near the mean. -/
theorem card_good (i : Fin m) (R : ℝ) (hR : 0 < R)
    (h1 : (p : ℝ) ^ 2 * m * 9 ≤ 1 / 4 * (R / 2) ^ 2)
    (h2 : (Fintype.card (AE m p) * s : ℝ) ≤ 1 / 4 * (R / 2) ^ 2) :
    (9 : ℝ) ^ (p ^ 2 * m) * 3 ^ (Fintype.card (AE m p) * s) / 2 ≤
      #(univ.filter fun q => |(rk (p := p) (s := s) i q : ℝ) - mean m p s i| ≤ R) := by
  let g1 : Site p × Fin m → Fin 9 → ℝ := fun y k => (#(dec (kind i y.2) k) : ℝ) - avg (kind i y.2)
  let g2 : AE m p × Fin s → Fin 3 → ℝ := fun _ k => (if k ≠ 0 then 1 else 0) - 2 / 3
  have z1 : ∀ y, ∑ k, g1 y k = 0 := by
    intro y
    have := dec_sum (kind i y.2)
    simp only [g1, Finset.sum_sub_distrib]
    rw [← Nat.cast_sum, this]
    cases kind i y.2 <;> simp [avg] <;> norm_num
  have z2 : ∀ y, ∑ k, g2 y k = 0 := by
    intro y; simp [g2, Fin.sum_univ_three]; norm_num
  have b1 : ∀ y k, g1 y k ^ 2 ≤ 9 := by
    intro y k
    have h3 : (#(dec (kind i y.2) k) : ℝ) ≤ 3 := by exact_mod_cast dec_card_le _ _
    have h4 : (0 : ℝ) ≤ #(dec (kind i y.2) k) := Nat.cast_nonneg _
    have h5 : avg (kind i y.2) ≤ 3 ∧ 0 ≤ avg (kind i y.2) := by
      cases kind i y.2 <;> simp [avg] <;> norm_num
    simp only [g1]
    nlinarith [h5.1, h5.2]
  have b2 : ∀ y k, g2 y k ^ 2 ≤ 1 := by
    intro y k; simp only [g2]; split_ifs <;> norm_num
  have c1 := chebyshev g1 z1 9 b1 (R / 2) (1 / 4) (by linarith) (by
    simp only [Fintype.card_prod, Fintype.card_fin] at h1 ⊢
    push_cast at h1 ⊢; simpa [ZMod.card, sq] using h1)
  have c2 := chebyshev g2 z2 1 b2 (R / 2) (1 / 4) (by linarith) (by
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast; rw [mul_one]; exact h2)
  have k1 : Fintype.card (Site p × Fin m) = p ^ 2 * m := by
    rw [Fintype.card_prod, card_site, Fintype.card_fin]
  have k2 : Fintype.card (AE m p × Fin s) = Fintype.card (AE m p) * s := by
    rw [Fintype.card_prod, Fintype.card_fin]
  rw [k1, Fintype.card_fin] at c1
  rw [k2, Fintype.card_fin] at c2
  set A := univ.filter fun f : Site p × Fin m → Fin 9 => R / 2 < |∑ k, g1 k (f k)| with hA
  set B := univ.filter fun f : AE m p × Fin s → Fin 3 => R / 2 < |∑ k, g2 k (f k)| with hB
  set Gd := univ.filter fun q => |(rk (p := p) (s := s) i q : ℝ) - mean m p s i| ≤ R with hGd
  have hcov : (univ : Finset ((Site p × Fin m → Fin 9) × (AE m p × Fin s → Fin 3))) ⊆
      Gd ∪ (A ×ˢ univ ∪ univ ×ˢ B) := by
    rintro ⟨f, χ⟩ -
    by_cases hf : f ∈ A
    · simp [hf]
    by_cases hχ : χ ∈ B
    · simp [hχ]
    refine Finset.mem_union_left _ ?_
    rw [hA, Finset.mem_filter_univ, not_lt] at hf
    rw [hB, Finset.mem_filter_univ, not_lt] at hχ
    rw [hGd, Finset.mem_filter_univ]
    have e1 : ∑ k, g1 k (f k) =
        (∑ y, #(dec (kind i y.2) (f y)) : ℕ) - (p : ℝ) ^ 2 * (12 * m + i + 1) / 9 := by
      simp only [g1, Finset.sum_sub_distrib]
      rw [sum_avg]; push_cast; rfl
    have e2 : ∑ k, g2 k (χ k) =
        (#(univ.filter fun c => χ c ≠ 0) : ℝ) - 2 / 3 * (Fintype.card (AE m p) * s) := by
      simp only [g2, Finset.sum_sub_distrib]
      rw [Finset.sum_boole, Finset.sum_const, Finset.card_univ, k2, nsmul_eq_mul]
      push_cast; ring
    have e3 : (rk (p := p) (s := s) i (f, χ) : ℝ) - mean m p s i =
        ∑ k, g1 k (f k) + ∑ k, g2 k (χ k) := by
      rw [e1, e2]; unfold rk mean; push_cast; ring
    rw [e3]
    linarith [abs_add_le (∑ k, g1 k (f k)) (∑ k, g2 k (χ k))]
  have hcard := (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_prod,
    Finset.card_univ, Finset.card_univ, Fintype.card_fun, Fintype.card_fun, k1, k2,
    Fintype.card_fin, Fintype.card_fin] at hcard
  have hcard' : (9 : ℝ) ^ (p ^ 2 * m) * 3 ^ (Fintype.card (AE m p) * s) ≤
      #Gd + (#A * 3 ^ (Fintype.card (AE m p) * s) + 9 ^ (p ^ 2 * m) * #B) := by
    exact_mod_cast hcard
  have t1 : (#A : ℝ) * 3 ^ (Fintype.card (AE m p) * s) ≤
      1 / 4 * 9 ^ (p ^ 2 * m) * 3 ^ (Fintype.card (AE m p) * s) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast c1
  have t2 : (9 : ℝ) ^ (p ^ 2 * m) * #B ≤
      9 ^ (p ^ 2 * m) * (1 / 4 * 3 ^ (Fintype.card (AE m p) * s)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact_mod_cast c2
  linarith

theorem mass (i : Fin m) (R : ℝ) (hR : 0 < R)
    (h1 : (p : ℝ) ^ 2 * m * 9 ≤ 1 / 4 * (R / 2) ^ 2)
    (h2 : (Fintype.card (AE m p) * s : ℝ) ≤ 1 / 4 * (R / 2) ^ 2) :
    ∃ M0, ∀ M ≥ M0, (9 : ℝ) ^ (p ^ 2 * m) * 3 ^ (Fintype.card (AE m p) * s) / 2 ≤
      ∑ k ∈ (range M).filter (fun k : ℕ => |(k : ℝ) - mean m p s i| ≤ R),
        (flatCount (gr m p s) k : ℝ) := by
  classical
  refine ⟨(univ.sup fun q => rk (p := p) (s := s) i q) + 1, fun M hM => ?_⟩
  refine (card_good i R hR h1 h2).trans ?_
  have h3 : #(univ.filter fun q => |(rk (p := p) (s := s) i q : ℝ) - mean m p s i| ≤ R) =
      ∑ k ∈ (range M).filter (fun k : ℕ => |(k : ℝ) - mean m p s i| ≤ R),
        #((univ.filter fun q => |(rk (p := p) (s := s) i q : ℝ) - mean m p s i| ≤ R).filter
          fun q => rk (p := p) (s := s) i q = k) := by
    refine Finset.card_eq_sum_card_fiberwise fun q hq => ?_
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, (Finset.mem_filter.1 hq).2⟩
    have := Finset.le_sup (f := fun q => rk (p := p) (s := s) i q) (Finset.mem_univ q)
    exact lt_of_lt_of_le (Nat.lt_succ_of_le this) hM
  rw [h3]; push_cast
  refine Finset.sum_le_sum fun k _ => ?_
  have h4 := card_rk_le (p := p) (s := s) i k
  have h5 : #((univ.filter fun q => |(rk (p := p) (s := s) i q : ℝ) - mean m p s i| ≤ R).filter
      fun q => rk (p := p) (s := s) i q = k) ≤ #(univ.filter fun q => rk (p := p) (s := s) i q = k) :=
    Finset.card_le_card fun q hq => Finset.mem_filter.2 ⟨mem_univ _, (Finset.mem_filter.1 hq).2⟩
  exact_mod_cast h5.trans h4

theorem side_condition (n : ℕ) :
    (2 ^ n * (9 ^ m) ^ (n / (4 * m))) ^ m ≤ (9 ^ m) ^ n := by
  have h1 : 4 * m * (n / (4 * m)) ≤ n := Nat.mul_div_le _ _
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
  calc ((2 ^ n * (9 ^ m) ^ (n / (4 * m))) ^ m) ^ 4
      = 16 ^ (n * m) * 9 ^ (m * (4 * m * (n / (4 * m)))) := by
        rw [show (16 : ℕ) = 2 ^ 4 by norm_num]
        simp only [mul_pow, ← pow_mul]
        ring_nf
    _ ≤ (9 ^ 2) ^ (n * m) * 9 ^ (m * n) := by
        gcongr; norm_num
    _ = 9 ^ (3 * (m * n)) := by rw [← pow_mul, ← pow_add]; ring_nf
    _ ≤ 9 ^ (4 * (m * n)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = ((9 ^ m) ^ n) ^ 4 := by rw [← pow_mul, ← pow_mul]; ring_nf

/-- The total number of flats is at most `6m` times the size of a phase. -/
theorem total (hm : 0 < m) (M G : ℕ) (hG : 4 * m * G ≤ p)
    (h1 : 2 * (p ^ 2 * 9 ^ m) ^ m ≤ (9 ^ m) ^ G)
    (h2 : (2 / 3 : ℝ) ^ s * (23 * m ^ 4 * p ^ 3) ≤ 1 / 2) :
    (∑ k ∈ range M, (flatCount (gr m p s) k : ℝ)) ≤
      6 * m * (9 ^ (p ^ 2 * m) * 3 ^ (Fintype.card (AE m p) * s)) := by
  classical
  have hcard : Fintype.card (Fin m → Fin 9) = 9 ^ m := by simp
  have t1 := sum_flatCount_le (gr m p s) M
  have t2 := card_conn_le (endA m p) (endB m p) (s := s)
  have t3 := card_compat_le (m := m) (p := p) (Loc := Fin m → Fin 9) hm G hG
    (by rw [hcard]; positivity) (by rw [hcard]; exact h1)
    (by rw [hcard]; exact side_condition _)
  have t4 : (#(univ.filter fun S : Finset (AV m p) => Indep (endA m p) (endB m p) S) : ℝ) ≤
      3 * m * 9 ^ (p ^ 2 * m) := by
    have h3 : (#(univ.filter fun S : Finset (AV m p) => Indep (endA m p) (endB m p) S) : ℝ) ≤
        #(univ.filter fun g : Fin m → Site p → (Fin m → Fin 9) => Compat g) := by
      exact_mod_cast card_indep_le
    refine h3.trans (t3.trans (le_of_eq ?_))
    rw [hcard]; push_cast; rw [← pow_mul, mul_comm m (p ^ 2)]
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have t5 : (1 + (2 / 3 : ℝ) ^ s) ^ (Fintype.card (AV m p) + Fintype.card (AE m p)) ≤ 2 := by
    have h4 : Fintype.card (AV m p) + Fintype.card (AE m p) ≤ 23 * m ^ 4 * p ^ 3 := by
      have h5 := card_AE_le m p hm
      have h6 : 4 * m ^ 2 * p ^ 2 ≤ 4 * m ^ 4 * p ^ 3 := by
        gcongr <;> omega
      rw [card_AV]; linarith
    have h4' : ((Fintype.card (AV m p) + Fintype.card (AE m p) : ℕ) : ℝ) ≤
        23 * m ^ 4 * p ^ 3 := by exact_mod_cast h4
    calc (1 + (2 / 3 : ℝ) ^ s) ^ (Fintype.card (AV m p) + Fintype.card (AE m p))
        ≤ (Real.exp ((2 / 3 : ℝ) ^ s)) ^ (Fintype.card (AV m p) + Fintype.card (AE m p)) := by
          gcongr
          linarith [Real.add_one_le_exp ((2 / 3 : ℝ) ^ s)]
      _ = Real.exp ((Fintype.card (AV m p) + Fintype.card (AE m p) : ℕ) * (2 / 3 : ℝ) ^ s) := by
          rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (1 / 2) := by
          rw [Real.exp_le_exp]
          refine le_trans ?_ h2
          rw [mul_comm]
          gcongr
      _ ≤ 2 := by
          have h7 : Real.exp (1 / 2) ^ 2 ≤ 2 ^ 2 := by
            rw [← Real.exp_nat_mul]
            have := Real.exp_one_lt_d9
            norm_num at this ⊢
            linarith
          exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h7
  have t1' : (∑ k ∈ range M, (flatCount (gr m p s) k : ℝ)) ≤
      Nat.card {r : Setoid (Vert (AV m p) (AE m p) s) // IsConnPart (gr m p s) r} := by
    exact_mod_cast t1
  calc _ ≤ _ := t1'
    _ ≤ _ := t2
    _ ≤ 3 ^ (s * Fintype.card (AE m p)) * (3 * m * 9 ^ (p ^ 2 * m)) * 2 := by
        gcongr
    _ = _ := by rw [mul_comm s]; ring

open Filter Topology in
/-- The conditions on `s` hold for all large `s`. -/
theorem exists_params (m : ℕ) : ∃ s : ℕ, 400000000 * m ^ 6 ≤ s ∧
    2 * ((2 * s ^ 2) ^ 2 * 9 ^ m) ^ m ≤ 9 ^ s ∧
    (2 / 3 : ℝ) ^ s * (23 * m ^ 4 * (2 * (s : ℝ) ^ 2) ^ 3) ≤ 1 / 2 := by
  have h1 : Tendsto (fun s : ℕ => (23 * m ^ 4 * 8 : ℝ) * ((s : ℝ) ^ 6 * (2 / 3 : ℝ) ^ s)) atTop
      (𝓝 ((23 * m ^ 4 * 8 : ℝ) * 0)) :=
    (tendsto_pow_const_mul_const_pow_of_abs_lt_one 6
      (by rw [abs_of_nonneg] <;> norm_num)).const_mul _
  have h2 : Tendsto (fun s : ℕ => (2 * (4 * 9 ^ m) ^ m : ℝ) * ((s : ℝ) ^ (4 * m) * (1 / 9 : ℝ) ^ s))
      atTop (𝓝 ((2 * (4 * 9 ^ m) ^ m : ℝ) * 0)) :=
    (tendsto_pow_const_mul_const_pow_of_abs_lt_one (4 * m)
      (by rw [abs_of_nonneg] <;> norm_num)).const_mul _
  rw [mul_zero] at h1 h2
  have e1 := h1.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  have e2 := h2.eventually (ge_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨s, hs1, hs2, hs3⟩ :=
    (e1.and (e2.and (eventually_ge_atTop (400000000 * m ^ 6)))).exists
  refine ⟨s, hs3, ?_, ?_⟩
  · have h3 : (2 * ((2 * s ^ 2) ^ 2 * 9 ^ m) ^ m : ℝ) ≤ 9 ^ s := by
      have h4 : (2 * ((2 * (s : ℝ) ^ 2) ^ 2 * 9 ^ m) ^ m : ℝ) =
          (2 * (4 * 9 ^ m) ^ m : ℝ) * (s : ℝ) ^ (4 * m) := by
        rw [show ((2 * (s : ℝ) ^ 2) ^ 2 * 9 ^ m) = (4 * 9 ^ m) * s ^ 4 by ring, mul_pow, ← pow_mul]
        ring
      rw [h4]
      rw [← mul_assoc, one_div, inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)] at hs2
      exact hs2
    exact_mod_cast h3
  · calc _ = (23 * m ^ 4 * 8 : ℝ) * ((s : ℝ) ^ 6 * (2 / 3 : ℝ) ^ s) := by ring
      _ ≤ _ := hs1

/-- **Theorem 1.** For every `m` there is a finite bipartite graph whose numbers of partitions into
connected blocks, indexed by the rank of the corresponding flat, have at least `m` peaks. -/
theorem exists_bipartite_graph_many_peaks (m : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), G.Colorable 2 ∧ HasPeaks (flatCount G) m := by
  rcases Nat.lt_or_ge m 2 with hm | hm
  · exact ⟨Unit, inferInstance, ⊥, SimpleGraph.Coloring.colorable
      (SimpleGraph.Coloring.mk (fun _ => (0 : Fin 2)) fun {_ _} h => absurd h (by simp)), fun _ => 0, fun _ => 0, fun i hi => by omega⟩
  obtain ⟨s, hs, hs1, hs2⟩ := exists_params m
  have hm6 : m ≤ m ^ 6 := Nat.le_self_pow (by norm_num) m
  have hs0 : s ≠ 0 := by
    have : 0 < m ^ 6 := by positivity
    omega
  obtain ⟨p, hp, hsp, hps⟩ := Nat.exists_prime_lt_and_le_two_mul (s ^ 2) (by positivity)
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨Vert (AV m p) (AE m p) s, inferInstance, gr m p s, gadget_colorable _ _ _, ?_⟩
  have hpR : (s : ℝ) ^ 2 ≤ p := by exact_mod_cast hsp.le
  have hpR2 : (p : ℝ) ≤ 2 * (s : ℝ) ^ 2 := by exact_mod_cast hps
  have hsR : (400000000 : ℝ) * m ^ 6 ≤ s := by exact_mod_cast hs
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hsR0 : (0 : ℝ) < s := by positivity
  have hpR0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hsbig : (s : ℝ) * (400000000 * m ^ 6) ≤ p := by
    calc (s : ℝ) * (400000000 * m ^ 6) ≤ s * s := by gcongr
      _ = (s : ℝ) ^ 2 := by ring
      _ ≤ p := hpR
  have hm36 : (m : ℝ) ^ 3 ≤ m ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hm16 : (m : ℝ) ≤ m ^ 6 := by exact_mod_cast hm6
  have hs1' : (1 : ℝ) ≤ s := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hs0
  have hp1 : (400000000 : ℝ) * m ^ 6 ≤ p := by
    refine le_trans ?_ hsbig
    exact le_mul_of_one_le_left (by positivity) hs1'
  have hp2 : (400000000 : ℝ) * m ^ 6 ≤ (p : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp.pos
    nlinarith
  set R : ℝ := (p : ℝ) ^ 2 / (1000 * m) with hRdef
  have hR : 0 < R := by positivity
  have hRm : R * (1000 * m) = (p : ℝ) ^ 2 := by rw [hRdef]; field_simp
  have c1 : (p : ℝ) ^ 2 * m * 9 ≤ 1 / 4 * (R / 2) ^ 2 := by
    have : 1 / 4 * (R / 2) ^ 2 = (p : ℝ) ^ 2 * ((p : ℝ) ^ 2 / (16000000 * m ^ 2)) := by
      rw [hRdef]; field_simp; ring
    rw [this, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [le_div_iff₀ (by positivity)]
    calc (m : ℝ) * 9 * (16000000 * (m : ℝ) ^ 2) = 144000000 * (m : ℝ) ^ 3 := by ring
      _ ≤ 400000000 * (m : ℝ) ^ 6 := by nlinarith [show (0 : ℝ) ≤ m ^ 6 by positivity]
      _ ≤ _ := hp2
  have c2 : (Fintype.card (AE m p) * s : ℝ) ≤ 1 / 4 * (R / 2) ^ 2 := by
    have h3 : (Fintype.card (AE m p) : ℝ) ≤ 19 * m ^ 4 * p ^ 3 := by
      exact_mod_cast card_AE_le m p (by omega)
    have : 1 / 4 * (R / 2) ^ 2 = (p : ℝ) ^ 3 * (p / (16000000 * m ^ 2)) := by
      rw [hRdef]; field_simp; ring
    rw [this]
    calc (Fintype.card (AE m p) * s : ℝ) ≤ 19 * m ^ 4 * p ^ 3 * s := by gcongr
      _ = (p : ℝ) ^ 3 * (19 * m ^ 4 * s) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [le_div_iff₀ (by positivity)]
          calc 19 * (m : ℝ) ^ 4 * s * (16000000 * (m : ℝ) ^ 2) = s * (304000000 * (m : ℝ) ^ 6) := by ring
            _ ≤ s * (400000000 * (m : ℝ) ^ 6) := by gcongr; norm_num
            _ ≤ p := hsbig
  have hG : 4 * m * s ≤ p := by
    have : 4 * m ≤ s := by omega
    calc 4 * m * s ≤ s * s := Nat.mul_le_mul_right _ this
      _ = s ^ 2 := by ring
      _ ≤ p := hsp.le
  have c3 : 2 * (p ^ 2 * 9 ^ m) ^ m ≤ (9 ^ m) ^ s := by
    calc 2 * (p ^ 2 * 9 ^ m) ^ m ≤ 2 * ((2 * s ^ 2) ^ 2 * 9 ^ m) ^ m := by gcongr
      _ ≤ 9 ^ s := hs1
      _ ≤ (9 ^ m) ^ s := Nat.pow_le_pow_left (Nat.le_self_pow (by omega) 9) s
  have c4 : (2 / 3 : ℝ) ^ s * (23 * m ^ 4 * p ^ 3) ≤ 1 / 2 := by
    refine le_trans ?_ hs2
    gcongr
  choose M0 hM0 using fun i : Fin m => mass (p := p) (s := s) i R hR c1 c2
  refine peaks_of_mass (flatCount (gr m p s)) m (univ.sup M0) (mean m p s) R (6 * m)
    (9 ^ (p ^ 2 * m) * 3 ^ (Fintype.card (AE m p) * s)) ((p : ℝ) ^ 2 / 9) (by positivity) hR
    (total (by omega) _ s hG c3 c4) (fun i hi => ?_) (fun i _ => ?_) ?_
  · exact hM0 ⟨i, hi⟩ _ (Finset.le_sup (f := M0) (Finset.mem_univ _))
  · unfold mean; push_cast; linarith
  · have e1 : R * m = (p : ℝ) ^ 2 / 1000 := by linarith
    have e2 : 2 * R ≤ (p : ℝ) ^ 2 / 1000 := by nlinarith
    have e3 : (400000000 : ℝ) * m ≤ (p : ℝ) ^ 2 := by nlinarith
    nlinarith

/-- **Theorem 1, for matroids.** For every `m` there is a finite bipartite graph whose cycle matroid
has Whitney numbers with at least `m` peaks. -/
theorem exists_cycleMatroid_many_peaks (m : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Colorable 2 ∧ HasPeaks (whitney (cycleMatroid G)) m := by
  obtain ⟨V, hV, G, hG, h⟩ := exists_bipartite_graph_many_peaks m
  refine ⟨V, hV, G, hG, ?_⟩
  rwa [show whitney (cycleMatroid G) = flatCount G from funext (whitney_cycleMatroid G)]

/-- **Rota's unimodality conjecture fails for cycle matroids of graphs.** -/
theorem exists_cycleMatroid_not_unimodal :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Colorable 2 ∧ ¬ Unimodal (whitney (cycleMatroid G)) := by
  obtain ⟨V, hV, G, hG, h⟩ := exists_cycleMatroid_many_peaks 2
  exact ⟨V, hV, G, hG, h.not_unimodal⟩

end GraphicFlatCounts
