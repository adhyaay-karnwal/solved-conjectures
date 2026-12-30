import Conjectures.GraphicFlatCounts.Defs

/-! Chebyshev's inequality for a uniformly random function, and the pigeonhole argument that turns
concentration into peaks. -/

namespace GraphicFlatCounts

open Finset

theorem sum_mul_eq_zero {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [Fintype Ω] [DecidableEq Ω]
    (g : κ → Ω → ℝ) (h0 : ∀ k, ∑ ω, g k ω = 0) {k l : κ} (hkl : k ≠ l) :
    ∑ f : κ → Ω, g k (f k) * g l (f l) = 0 := by
  let φ : κ → Ω → ℝ := fun i => if i = k then g k else if i = l then g l else fun _ => 1
  have h1 : ∀ f : κ → Ω, g k (f k) * g l (f l) = ∏ i, φ i (f i) := by
    intro f
    rw [← Finset.mul_prod_erase _ _ (mem_univ k),
      ← Finset.mul_prod_erase _ _ (mem_erase.2 ⟨hkl.symm, mem_univ l⟩), ← mul_assoc,
      Finset.prod_eq_one, mul_one]
    · simp [φ, hkl.symm]
    · intro i hi
      simp only [mem_erase] at hi
      simp [φ, hi.1, hi.2.1]
  simp_rw [h1]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
  exact Finset.prod_eq_zero (mem_univ k) (by simp [φ, h0])

theorem second_moment {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [Fintype Ω] [DecidableEq Ω]
    (g : κ → Ω → ℝ) (h0 : ∀ k, ∑ ω, g k ω = 0) (B : ℝ) (hB : ∀ k ω, g k ω ^ 2 ≤ B) :
    ∑ f : κ → Ω, (∑ k, g k (f k)) ^ 2 ≤
      Fintype.card κ * B * (Fintype.card Ω : ℝ) ^ Fintype.card κ := by
  calc ∑ f : κ → Ω, (∑ k, g k (f k)) ^ 2
      = ∑ k, ∑ l, ∑ f : κ → Ω, g k (f k) * g l (f l) := by
        simp_rw [sq, Finset.sum_mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ k, ∑ f : κ → Ω, g k (f k) * g k (f k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        exact Finset.sum_eq_single k (fun l _ h => sum_mul_eq_zero g h0 h.symm) (by simp)
    _ ≤ ∑ _k : κ, ∑ _f : κ → Ω, B := by
        refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun f _ => ?_
        rw [← sq]; exact hB _ _
    _ = _ := by simp; ring

/-- Few functions have a sum far from its mean. -/
theorem chebyshev {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [Fintype Ω] [DecidableEq Ω]
    (g : κ → Ω → ℝ) (h0 : ∀ k, ∑ ω, g k ω = 0) (B : ℝ) (hB : ∀ k ω, g k ω ^ 2 ≤ B)
    (R ε : ℝ) (hR : 0 < R) (hε : Fintype.card κ * B ≤ ε * R ^ 2) :
    (#{f : κ → Ω | R < |∑ k, g k (f k)|} : ℝ) ≤ ε * (Fintype.card Ω : ℝ) ^ Fintype.card κ := by
  have h1 := second_moment g h0 B hB
  have h2 : (#{f : κ → Ω | R < |∑ k, g k (f k)|} : ℝ) * R ^ 2 ≤
      ∑ f : κ → Ω, (∑ k, g k (f k)) ^ 2 := by
    calc (#{f : κ → Ω | R < |∑ k, g k (f k)|} : ℝ) * R ^ 2
        = ∑ f ∈ {f : κ → Ω | R < |∑ k, g k (f k)|}, R ^ 2 := by simp
      _ ≤ ∑ f ∈ {f : κ → Ω | R < |∑ k, g k (f k)|}, (∑ k, g k (f k)) ^ 2 := by
          refine Finset.sum_le_sum fun f hf => ?_
          rw [mem_filter] at hf
          rw [← sq_abs (∑ k, g k (f k))]
          exact pow_le_pow_left₀ hR.le hf.2.le 2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have h3 : (#{f : κ → Ω | R < |∑ k, g k (f k)|} : ℝ) * R ^ 2 ≤
      (ε * (Fintype.card Ω : ℝ) ^ Fintype.card κ) * R ^ 2 := by
    refine h2.trans (h1.trans ?_)
    calc _ ≤ ε * R ^ 2 * (Fintype.card Ω : ℝ) ^ Fintype.card κ := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_right h3 (by positivity)

/-- A sequence with mass at least `Z / 2` near each of the points `μ i`, and total mass at most
`T * Z`, has `m` peaks if the points are far apart. -/
theorem peaks_of_mass (w : ℕ → ℕ) (m M : ℕ) (μ : ℕ → ℝ) (R T Z D : ℝ) (hZ : 0 < Z) (hR : 0 < R)
    (htot : (∑ k ∈ range M, w k : ℝ) ≤ T * Z)
    (hmass : ∀ i < m, Z / 2 ≤ ∑ k ∈ (range M).filter (fun k : ℕ => |(k : ℝ) - μ i| ≤ R), (w k : ℝ))
    (hμ : ∀ i, i + 1 < m → μ i + D ≤ μ (i + 1))
    (hD : 2 * T * (2 * R + 1) + 2 * R + 1 < D) :
    HasPeaks w m := by
  have hpos : (0 : ℝ) < 2 * (2 * R + 1) := by linarith
  have key : ∀ i < m, ∃ k, k < M ∧ |(k : ℝ) - μ i| ≤ R ∧ Z / (2 * (2 * R + 1)) ≤ w k := by
    intro i hi
    by_contra hcon
    push Not at hcon
    set A := (range M).filter (fun k : ℕ => |(k : ℝ) - μ i| ≤ R) with hA
    have hne : A.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have := hmass i hi
      rw [← hA, h] at this
      simp at this
      linarith
    have hcard : (#A : ℝ) ≤ 2 * R + 1 := by
      have hmin := A.min'_mem hne
      have hmax := A.max'_mem hne
      have hsub : A ⊆ Finset.Icc (A.min' hne) (A.max' hne) := fun x hx =>
        Finset.mem_Icc.2 ⟨A.min'_le x hx, A.le_max' x hx⟩
      have h1 := Finset.card_le_card hsub
      rw [Nat.card_Icc] at h1
      have hle : A.min' hne ≤ A.max' hne := A.min'_le _ hmax
      have h2 : (#A : ℝ) ≤ (A.max' hne : ℝ) + 1 - A.min' hne := by
        have : #A + A.min' hne ≤ A.max' hne + 1 := by omega
        have : ((#A + A.min' hne : ℕ) : ℝ) ≤ ((A.max' hne + 1 : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at this
        linarith
      have a1 := abs_le.1 (Finset.mem_filter.1 hmin).2
      have a2 := abs_le.1 (Finset.mem_filter.1 hmax).2
      linarith [a1.1, a2.2]
    have hlt : ∑ k ∈ A, (w k : ℝ) < ∑ k ∈ A, Z / (2 * (2 * R + 1)) := by
      refine Finset.sum_lt_sum_of_nonempty hne fun k hk => ?_
      rw [hA, Finset.mem_filter, Finset.mem_range] at hk
      exact hcon k hk.1 hk.2
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    have h3 : (#A : ℝ) * (Z / (2 * (2 * R + 1))) ≤ Z / 2 := by
      calc (#A : ℝ) * (Z / (2 * (2 * R + 1))) ≤ (2 * R + 1) * (Z / (2 * (2 * R + 1))) := by gcongr
        _ = Z / 2 := by field_simp
    exact absurd (hmass i hi) (not_le.2 (hlt.trans_le h3))
  choose! k hk using key
  have val : ∀ i, i + 1 < m → ∃ l, k i < l ∧ l < k (i + 1) ∧ w l < w (k i) ∧ w l < w (k (i + 1)) := by
    intro i hi
    obtain ⟨a1, b1, c1⟩ := hk i (by omega)
    obtain ⟨a2, b2, c2⟩ := hk (i + 1) hi
    by_contra hcon
    push Not at hcon
    have hall : ∀ l ∈ Finset.Ioo (k i) (k (i + 1)), Z / (2 * (2 * R + 1)) ≤ (w l : ℝ) := by
      intro l hl
      rw [Finset.mem_Ioo] at hl
      by_cases h : w l < w (k i)
      · exact c2.trans (by exact_mod_cast hcon l hl.1 hl.2 h)
      · exact c1.trans (by exact_mod_cast not_lt.1 h)
    have hsum := Finset.card_nsmul_le_sum _ _ _ hall
    rw [nsmul_eq_mul, Nat.card_Ioo] at hsum
    have hsub : ∑ l ∈ Finset.Ioo (k i) (k (i + 1)), (w l : ℝ) ≤ ∑ l ∈ range M, (w l : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => ?_) fun _ _ _ => Nat.cast_nonneg _
      rw [Finset.mem_Ioo] at hl
      exact Finset.mem_range.2 (by omega)
    have e1 := abs_le.1 b1
    have e2 := abs_le.1 b2
    have hgap : 2 * T * (2 * R + 1) < ((k (i + 1) - k i - 1 : ℕ) : ℝ) := by
      have h1 : (k (i + 1) : ℝ) ≤ ((k (i + 1) - k i - 1 : ℕ) : ℝ) + k i + 1 := by
        have : k (i + 1) ≤ (k (i + 1) - k i - 1) + k i + 1 := by omega
        exact_mod_cast this
      linarith [hμ i hi, e1.1, e1.2, e2.1, e2.2]
    have hc : 0 < Z / (2 * (2 * R + 1)) := by positivity
    have : T * Z < ((k (i + 1) - k i - 1 : ℕ) : ℝ) * (Z / (2 * (2 * R + 1))) := by
      calc T * Z = 2 * T * (2 * R + 1) * (Z / (2 * (2 * R + 1))) := by field_simp
        _ < _ := by gcongr
    linarith
  choose! l hl using val
  exact ⟨k, l, fun i hi => hl i hi⟩

end GraphicFlatCounts
