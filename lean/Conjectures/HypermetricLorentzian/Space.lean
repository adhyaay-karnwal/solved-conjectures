import Conjectures.HypermetricLorentzian.Planar

/-! From the plane to a real inner product space of any dimension: projection to the plane of the
three finite ideal points, and the cases of one and two interior points. -/

namespace HypermetricLorentzian

open Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Orthogonal projection to a plane that contains `p` and `r`, in coordinates `φ`, with rest
`z`. -/
theorem exists_plane (p r : E) : ∃ (φ : E → ℂ) (z : E → E),
    (∀ x y, φ (x - y) = φ x - φ y) ∧ (∀ x y, z (x - y) = z x - z y) ∧
    (∀ x, ‖x‖ ^ 2 = nsq (φ x) + ‖z x‖ ^ 2) ∧ z p = 0 ∧ z r = 0 := by
  obtain ⟨u, hu, hpu⟩ : ∃ u : E, (⟪u, u⟫ = 1 ∨ u = 0) ∧ p = ⟪u, p⟫ • u := by
    by_cases h : p = 0
    · exact ⟨0, Or.inr rfl, by simp [h]⟩
    · have hn : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 h
      refine ⟨‖p‖⁻¹ • p, Or.inl ?_, ?_⟩
      · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
      · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, smul_smul]
        field_simp; simp
  obtain ⟨v, hv, huv, hrv⟩ : ∃ v : E, (⟪v, v⟫ = 1 ∨ v = 0) ∧ ⟪u, v⟫ = 0 ∧
      r = ⟪u, r⟫ • u + ⟪v, r⟫ • v := by
    set w := r - ⟪u, r⟫ • u with hw
    have huw : ⟪u, w⟫ = 0 := by
      rw [hw, inner_sub_right, real_inner_smul_right]
      rcases hu with h | h
      · rw [h]; ring
      · simp [h]
    by_cases h : w = 0
    · exact ⟨0, Or.inr rfl, by simp, by simpa using sub_eq_zero.1 h⟩
    · have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 h
      refine ⟨‖w‖⁻¹ • w, Or.inl ?_, ?_, ?_⟩
      · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
      · rw [real_inner_smul_right, huw, mul_zero]
      · have hwr : ⟪w, r⟫ = ‖w‖ ^ 2 := by
          have : r = w + ⟪u, r⟫ • u := by rw [hw]; abel
          conv_lhs => rw [this]
          rw [inner_add_right, real_inner_smul_right, real_inner_comm u w, huw,
            real_inner_self_eq_norm_sq]
          ring
        rw [real_inner_smul_left, hwr, smul_smul]
        have : ‖w‖⁻¹ * ‖w‖ ^ 2 * ‖w‖⁻¹ = 1 := by field_simp
        rw [this, one_smul, hw]; abel
  refine ⟨fun x => ⟨⟪u, x⟫, ⟪v, x⟫⟩, fun x => x - ⟪u, x⟫ • u - ⟪v, x⟫ • v, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y; apply Complex.ext <;> simp [inner_sub_right]
  · intro x y; simp only [inner_sub_right, sub_smul]; abel
  · intro x
    have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm]; exact huv
    simp only [nsq, Complex.normSq_mk, ← real_inner_self_eq_norm_sq, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right, huv, hvu,
      real_inner_comm u x, real_inner_comm v x]
    rcases hu with h | h <;> rcases hv with h' | h' <;>
      simp only [h, h', inner_zero_left, inner_zero_right] <;> ring
  · have hvp : ⟪v, p⟫ = 0 := by
      have : ⟪v, ⟪u, p⟫ • u⟫ = 0 := by
        rw [real_inner_smul_right, real_inner_comm u v, huv, mul_zero]
      rwa [← hpu] at this
    simp only [hvp, zero_smul, sub_zero]
    exact sub_eq_zero.2 hpu
  · change r - _ - _ = 0
    rw [sub_sub]; exact sub_eq_zero.2 hrv

/-- The pairing of two points `(b, q)`. -/
def pairing (b b' : E) (q q' : ℝ) : ℝ := ‖b - b'‖ ^ 2 + q + q'

/-- Raising two points while projecting them. -/
theorem raise {C C' q q' t t' : ℝ} (hq : 0 < q) (hq' : 0 < q') (ht : 0 ≤ t) (ht' : 0 ≤ t')
    (hC : 0 ≤ C) (h : C ≤ C' + 2 * t * t') (h' : (q + t ^ 2) + (q' + t' ^ 2) ≤ C') :
    C ^ 2 * (q * q') ≤ C' ^ 2 * ((q + t ^ 2) * (q' + t' ^ 2)) := by
  set r := √(q * q') with hr
  have hr2 : r ^ 2 = q * q' := Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hC' : 2 * r ≤ C' := by
    have : 2 * r ≤ q + q' := by nlinarith [sq_nonneg (q - q'), sq_nonneg (q + q' - 2 * r)]
    nlinarith [sq_nonneg t, sq_nonneg t']
  have h0 : 0 ≤ C' := by nlinarith
  have h1 : C * r ≤ C' * (r + t * t') := by nlinarith [mul_nonneg ht ht', mul_nonneg hC hr0]
  have h2 : (r + t * t') ^ 2 ≤ (q + t ^ 2) * (q' + t' ^ 2) := by
    have : 2 * r * (t * t') ≤ q * t' ^ 2 + q' * t ^ 2 := by
      have e : (2 * r * (t * t')) ^ 2 ≤ (q * t' ^ 2 + q' * t ^ 2) ^ 2 := by
        have : (2 * r * (t * t')) ^ 2 = 4 * (q * q') * (t * t') ^ 2 := by rw [← hr2]; ring
        rw [this]; nlinarith [sq_nonneg (q * t' ^ 2 - q' * t ^ 2)]
      exact abs_le_of_sq_le_sq' e (by positivity) |>.2
    nlinarith
  calc C ^ 2 * (q * q') = (C * r) ^ 2 := by rw [← hr2]; ring
    _ ≤ (C' * (r + t * t')) ^ 2 := pow_le_pow_left₀ (mul_nonneg hC hr0) h1 2
    _ = C' ^ 2 * (r + t * t') ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)

/-- Three finite ideal points and three interior points, strict. -/
theorem three (a b : Fin 3 → E) (q : Fin 3 → ℝ) (hq : ∀ j, 0 < q j) :
    (‖a 1 - a 0‖ ^ 2 * ‖a 2 - a 0‖ ^ 2 * ‖a 2 - a 1‖ ^ 2) * ((q 0 * q 1 * q 2) *
        (pairing (b 0) (b 1) (q 0) (q 1) * pairing (b 0) (b 2) (q 0) (q 2) *
          pairing (b 1) (b 2) (q 1) (q 2))) <
      ∏ i, ∏ j, (‖a i - b j‖ ^ 2 + q j) := by
  obtain ⟨φ, z, hφ, hz, hn, h1, h2⟩ := exists_plane (a 1 - a 0) (a 2 - a 0)
  have hza : ∀ i, z (a i) = z (a 0) := by
    intro i
    fin_cases i
    · rfl
    · have := hz (a 1) (a 0); rw [h1] at this; exact (sub_eq_zero.1 this.symm)
    · have := hz (a 2) (a 0); rw [h2] at this; exact (sub_eq_zero.1 this.symm)
  set t : Fin 3 → ℝ := fun j => ‖z (a 0) - z (b j)‖ with ht
  have ht0 : ∀ j, 0 ≤ t j := fun j => norm_nonneg _
  set q' : Fin 3 → ℝ := fun j => q j + t j ^ 2 with hq'
  have hq0' : ∀ j, 0 < q' j := fun j => by have := hq j; positivity
  have haa : ∀ i k, ‖a i - a k‖ ^ 2 = nsq (φ (a i) - φ (a k)) := fun i k => by
    rw [hn, hφ, hz, hza i, hza k]; simp
  have hab : ∀ i j, ‖a i - b j‖ ^ 2 + q j = nsq (φ (a i) - φ (b j)) + q' j := fun i j => by
    rw [hn, hφ, hz, hza i]; simp only [hq', ht]; ring
  have hbb : ∀ j l, pairing (b j) (b l) (q j) (q l) ≤
      pr (φ (b j)) (φ (b l)) (q' j) (q' l) + 2 * t j * t l := fun j l => by
    have e : z (b j) - z (b l) = (z (a 0) - z (b l)) - (z (a 0) - z (b j)) := by abel
    have := norm_sub_le (z (a 0) - z (b l)) (z (a 0) - z (b j))
    have h3 : ‖z (b j) - z (b l)‖ ^ 2 ≤ (t l + t j) ^ 2 := by
      rw [e]; exact pow_le_pow_left₀ (norm_nonneg _) this 2
    simp only [pairing, pr, hq']
    rw [hn, hφ, hz]
    nlinarith
  have hpp : ∀ j l, 0 < pairing (b j) (b l) (q j) (q l) := fun j l => by
    have := hq j; have := hq l; unfold pairing; positivity
  have hpp' : ∀ j l, (q j + t j ^ 2) + (q l + t l ^ 2) ≤ pr (φ (b j)) (φ (b l)) (q' j) (q' l) :=
    fun j l => by
      have := Complex.normSq_nonneg (φ (b j) - φ (b l))
      simp only [pr, hq', nsq]; linarith
  have hr : ∀ j l, _ := fun j l => raise (hq j) (hq l) (ht0 j) (ht0 l) (hpp j l).le (hbb j l)
    (hpp' j l)
  have hpl := planar (φ ∘ a) (φ ∘ b) q' hq0'
  simp only [Function.comp] at hpl
  simp only [haa, hab]
  have hP' : ∀ j l, 0 < pr (φ (b j)) (φ (b l)) (q' j) (q' l) := fun j l =>
    lt_of_lt_of_le (add_pos (hq0' j) (hq0' l)) (hpp' j l)
  -- the product of the three raised pairs
  have hprod : (q 0 * q 1 * q 2) * (pairing (b 0) (b 1) (q 0) (q 1) *
      pairing (b 0) (b 2) (q 0) (q 2) * pairing (b 1) (b 2) (q 1) (q 2)) ≤
      (q' 0 * q' 1 * q' 2) * (pr (φ (b 0)) (φ (b 1)) (q' 0) (q' 1) *
        pr (φ (b 0)) (φ (b 2)) (q' 0) (q' 2) * pr (φ (b 1)) (φ (b 2)) (q' 1) (q' 2)) := by
    have e1 := hr 0 1
    have e2 := hr 0 2
    have e3 := hr 1 2
    have := hq 0; have := hq 1; have := hq 2
    have := hq0' 0; have := hq0' 1; have := hq0' 2
    have := hpp 0 1; have := hpp 0 2; have := hpp 1 2
    have := hP' 0 1; have := hP' 0 2; have := hP' 1 2
    refine le_of_sq_le_sq ?_ (by positivity)
    have := mul_le_mul (mul_le_mul e1 e2 (by positivity) (by positivity)) e3 (by positivity)
      (by positivity)
    calc _ = _ := ?_
      _ ≤ _ := this
      _ = _ := ?_
    · ring
    · simp only [hq']; ring
  have hR : 0 < ∏ i, ∏ j, (nsq (φ (a i) - φ (b j)) + q' j) :=
    prod_pos fun i _ => prod_pos fun j _ =>
      add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (hq0' j)
  set V := nsq (φ (a 1) - φ (a 0)) * nsq (φ (a 2) - φ (a 0)) * nsq (φ (a 2) - φ (a 1))
  have hV : 0 ≤ V := mul_nonneg (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
    (Complex.normSq_nonneg _)
  rcases hV.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]; exact hR
  · refine lt_of_lt_of_le ?_ hpl
    refine mul_lt_mul_of_pos_left (lt_of_le_of_lt hprod ?_) h0
    have := hq0' 0; have := hq0' 1; have := hq0' 2
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    have : 0 < q' 0 * q' 1 * q' 2 := by positivity
    linarith

/-- Two finite ideal points and two interior points: a limit of `three`. -/
theorem two [Nontrivial E] (a b : Fin 2 → E) (q : Fin 2 → ℝ) (hq : ∀ j, 0 < q j) :
    ‖a 1 - a 0‖ ^ 2 * ((q 0 * q 1) * pairing (b 0) (b 1) (q 0) (q 1)) ≤
      ∏ i, ∏ j, (‖a i - b j‖ ^ 2 + q j) := by
  have : Infinite E := Module.Free.infinite ℝ E
  obtain ⟨A, hA⟩ := (Set.toFinite {a 0, a 1}).exists_notMem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hA
  have hN0 : 0 < ‖a 0 - A‖ ^ 2 := by
    have := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hA.1)); positivity
  have hN1 : 0 < ‖a 1 - A‖ ^ 2 := by
    have := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hA.2)); positivity
  set N0 := ‖a 0 - A‖ ^ 2
  set N1 := ‖a 1 - A‖ ^ 2
  set R := ∏ i, ∏ j, (‖a i - b j‖ ^ 2 + q j) with hR
  set L := ‖a 1 - a 0‖ ^ 2 * ((q 0 * q 1) * pairing (b 0) (b 1) (q 0) (q 1)) with hL
  have hq0 := hq 0
  have hq1 := hq 1
  have hL0 : 0 ≤ L := by unfold L pairing; positivity
  have key : ∀ ε : ℝ, 0 < ε → L * (N0 * N1) ≤ R * ((N0 + ε) * (N1 + ε)) := by
    intro ε hε
    have h := three ![a 0, a 1, A] ![b 0, b 1, A] ![q 0, q 1, ε] (by
      intro j; fin_cases j <;> simp [hq0, hq1, hε])
    simp only [Fin.prod_univ_three, pairing, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, sub_self, norm_zero] at h
    rw [norm_sub_rev A (a 0), norm_sub_rev A (a 1), norm_sub_rev A (b 0),
      norm_sub_rev A (b 1)] at h
    set B0 := ‖b 0 - A‖ ^ 2 + q 0
    set B1 := ‖b 1 - A‖ ^ 2 + q 1
    have hB0 : 0 < B0 := by positivity
    have hB1 : 0 < B1 := by positivity
    have h1 : L * (N0 * N1) * (ε * (B0 * B1)) ≤ L * (N0 * N1) * (ε * ((B0 + ε) * (B1 + ε))) := by
      gcongr <;> linarith
    have h2 : L * (N0 * N1) * (ε * (B0 * B1)) ≤ R * ((N0 + ε) * (N1 + ε)) * (ε * (B0 * B1)) := by
      refine h1.trans (le_of_eq_of_le ?_ (h.le.trans_eq ?_))
      · simp only [hL, pairing]; ring
      · simp only [hR, Fin.prod_univ_two]; ring
    exact le_of_mul_le_mul_right h2 (by positivity)
  have hlim : L * (N0 * N1) ≤ R * ((N0 + 0) * (N1 + 0)) := by
    refine ge_of_tendsto (x := nhdsWithin 0 (Set.Ioi 0))
      (f := fun ε : ℝ => R * ((N0 + ε) * (N1 + ε))) ?_ ?_
    · have : Continuous fun ε : ℝ => R * ((N0 + ε) * (N1 + ε)) := by fun_prop
      exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε using key ε hε
  simp only [add_zero] at hlim
  exact le_of_mul_le_mul_right hlim (by positivity)

end HypermetricLorentzian
