module

public import Clipping.AdaptedNorm

@[expose] public section
noncomputable section
namespace Clipping
open WithLp Set Filter Polynomial
open scoped Topology NNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p v : E} {T : ℝ} {Φ : ℝ → E → E} {τ : E → ℝ} {L : E → transverse v}

/-- A partial sum of the time errors has a geometric tail. -/
theorem geometric_offset {u : ℕ → ℝ} {b q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (hu : ∀ i, |u i| ≤ b * q ^ i) :
    Summable u ∧ ∀ n : ℕ,
      |(∑' i, u i) - ∑ i ∈ Finset.range n, u i| ≤ b / (1 - q) * q ^ n := by
  have hg := summable_geometric_of_lt_one hq.1.le hq.2
  have hs : Summable u := Summable.of_norm_bounded (hg.mul_left b)
    fun i => by rw [Real.norm_eq_abs]; exact hu i
  refine ⟨hs, fun n => ?_⟩
  have ht (i : ℕ) : ‖u (i + n)‖ ≤ b * q ^ n * q ^ i := by
    rw [Real.norm_eq_abs, mul_assoc, ← pow_add, add_comm n]
    exact hu _
  have hs' := Summable.of_norm_bounded (hg.mul_left (b * q ^ n)) ht
  rw [← hs.sum_add_tsum_nat_add n, add_sub_cancel_left, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hs'.norm).trans
    ((hs'.norm.tsum_le_tsum ht (hg.mul_left (b * q ^ n))).trans_eq ?_)
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq.1.le hq.2, div_eq_mul_inv]
  ring

/-- A C¹ germ is Lipschitz relative to its base point. -/
theorem germ_bound {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : E → Y} (hf : ContDiffAt ℝ 1 f p) :
    ∃ B > 0, ∀ᶠ y in 𝓝 p, ‖f y - f p‖ ≤ B * ‖y - p‖ := by
  obtain ⟨K, U, hu, hk⟩ := (hf.hasStrictFDerivAt_fderiv one_ne_zero).exists_lipschitzOnWith
  refine ⟨(K : ℝ) + 1, by positivity, ?_⟩
  filter_upwards [hu] with y hy
  exact (lipschitzOnWith_iff_norm_sub_le.mp hk hy (mem_of_mem_nhds hu)).trans
    (mul_le_mul_of_nonneg_right (by simp) (norm_nonneg _))

/-- Successive returns, beginning with the first crossing from y at time τ(y).
Both the section displacements and the excess flight times decay geometrically. -/
theorem geometric_returns (h : SectionReturn Φ p v T τ L) (hT : 0 < T)
    {N : transverse v → ℝ} {M q : ℝ} (hN : EquivalentNorm N M) (hq : q ∈ Ioo (0 : ℝ) 1)
    {U : Set (transverse v)} (hU : U ∈ 𝓝 0)
    (hP : ∀ x ∈ U, ∀ y ∈ U, N (poincareMap p L x - poincareMap p L y) ≤ q * N (x - y)) :
    ∃ B > 0, ∀ᶠ y in 𝓝 p, T / 2 < τ y ∧ τ y < 2 * T ∧
      ∀ n : ℕ, let x := (poincareMap p L)^[n] (L y)
        ‖x‖ ≤ B * ‖y - p‖ * q ^ n ∧
        |τ (p + (x : E)) - T| ≤ B * ‖y - p‖ * q ^ n ∧
        T / 2 < τ (p + (x : E)) ∧
        Φ (τ (p + (x : E))) (p + (x : E)) = p + (poincareMap p L x : E) := by
  obtain ⟨K, hK, ht⟩ := germ_bound h.timeC1
  obtain ⟨A, hA, hl⟩ := germ_bound h.landC1
  have hτ : ∀ᶠ y in 𝓝 p, T / 2 < τ y ∧ τ y < 2 * T :=
    h.timeC1.continuousAt.eventually (Ioo_mem_nhds (by rw [h.time]; linarith)
      (by rw [h.time]; linarith))
  have he : Tendsto (fun x : transverse v => p + (x : E)) (𝓝 0) (𝓝 p) := by
    have hcont : Continuous (fun x : transverse v => p + (x : E)) :=
      continuous_const.add (transverse v).subtypeL.continuous
    simpa using (hcont.continuousAt (x := 0)).tendsto
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    ((show ∀ᶠ x in 𝓝 0, x ∈ U from hU).and
      ((he.eventually (ht.and hτ)).and (poincare_local h).2.2))
  have hM := hN.positive
  refine ⟨(K + 1) * (M * A), by positivity, ?_⟩
  have hs : ∀ᶠ y in 𝓝 p, M * A * ‖y - p‖ < r :=
    (isOpen_lt (continuous_const.mul (continuous_id.sub continuous_const).norm)
      continuous_const).mem_nhds (by simpa using hr)
  filter_upwards [hl, hs, hτ] with y hy hsmall hyτ
  refine ⟨hyτ.1, hyτ.2, ?_⟩
  let z := fun n => (poincareMap p L)^[n] (L y)
  have hz (n : ℕ) : z (n + 1) = poincareMap p L (z n) := Function.iterate_succ_apply' _ _ _
  let b := M * A * ‖y - p‖
  have hbn : 0 ≤ b := by unfold b; positivity
  have hstep (n : ℕ) (hn : N (z n) ≤ b * q ^ n) : z n ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, dist_zero_right]
    exact ((hN.lower _).trans hn).trans_lt
      ((mul_le_of_le_one_right hbn (pow_le_one₀ hq.1.le hq.2.le)).trans_lt hsmall)
  have hzn (n : ℕ) : N (z n) ≤ b * q ^ n := by
    induction n with
    | zero =>
      rw [h.fixed, sub_zero] at hy
      rw [pow_zero, mul_one]
      exact (hN.upper (L y)).trans ((mul_le_mul_of_nonneg_left hy hM.le).trans_eq
        (mul_assoc M A _).symm)
    | succ n ih =>
      have hh := hP (z n) (hball (hstep n ih)).1 0 (mem_of_mem_nhds hU)
      rw [(poincare_local h).1, sub_zero, sub_zero] at hh
      rw [hz, pow_succ', mul_left_comm]
      exact hh.trans (mul_le_mul_of_nonneg_left ih hq.1.le)
  intro n
  obtain ⟨-, ⟨htn, htn', -⟩, hret⟩ := hball (hstep n (hzn n))
  have hnorm := (hN.lower _).trans (hzn n)
  change ‖τ (p + (z n : E)) - τ p‖ ≤ K * ‖p + (z n : E) - p‖ at htn
  rw [h.time, Real.norm_eq_abs, add_sub_cancel_left, Submodule.norm_coe] at htn
  refine ⟨?_, ?_, htn', hret⟩
  · have := mul_nonneg hK.le (mul_nonneg hbn (pow_nonneg hq.1.le n))
    unfold b at *
    change ‖z n‖ ≤ _
    nlinarith only [hnorm, this]
  · have hh := htn.trans (mul_le_mul_of_nonneg_left hnorm hK.le)
    have hpos := mul_nonneg hbn (pow_nonneg hq.1.le n)
    unfold b at hh hpos
    change |τ (p + (z n : E)) - T| ≤ _
    nlinarith only [hh, hpos]

/-- A single limiting offset for the actual crossing times. The fourth bound gives
a uniform comparison window around nT, including the initial crossing. -/
theorem crossing_offsets (h : SectionReturn Φ p v T τ L) (hT : 0 < T)
    (hadd : ∀ s t y, Φ (s + t) y = Φ s (Φ t y))
    {N : transverse v → ℝ} {M q : ℝ} (hN : EquivalentNorm N M) (hq : q ∈ Ioo (0 : ℝ) 1)
    {U : Set (transverse v)} (hU : U ∈ 𝓝 0)
    (hP : ∀ x ∈ U, ∀ y ∈ U, N (poincareMap p L x - poincareMap p L y) ≤ q * N (x - y)) :
    ∃ B > 0, ∀ᶠ y in 𝓝 p, ∃ S : ℝ, ∀ n : ℕ, ∃ t : ℝ,
      ‖Φ t y - p‖ ≤ B * ‖y - p‖ * q ^ n ∧
      |t - n * T - S| ≤ B * ‖y - p‖ * q ^ n ∧ |t - n * T| ≤ 4 * T := by
  obtain ⟨A, hA, hg⟩ := geometric_returns h hT hN hq hU hP
  let B := A / (1 - q)
  have hB : 0 < B := div_pos hA (sub_pos.mpr hq.2)
  have hab : A ≤ B := (le_div_iff₀ (sub_pos.mpr hq.2)).mpr (by nlinarith [hq.1])
  have hs : ∀ᶠ y in 𝓝 p, B * ‖y - p‖ < T :=
    (isOpen_lt (continuous_const.mul (continuous_id.sub continuous_const).norm)
      continuous_const).mem_nhds (by simpa using hT)
  refine ⟨B, hB, ?_⟩
  filter_upwards [hg, hs, h.lands] with y hy hyT hy0
  let z := fun n => (poincareMap p L)^[n] (L y)
  let u := fun n => τ (p + (z n : E)) - T
  let e := fun n => ∑ i ∈ Finset.range n, u i
  let d := ∑' i, u i
  have hoff (n : ℕ) : |d - e n| ≤ B * ‖y - p‖ * q ^ n := by
    have hh := (geometric_offset (u := u) (b := A * ‖y - p‖) hq
      (fun i => (hy.2.2 i).2.1)).2 n
    exact hh.trans_eq (by unfold B; ring)
  have hd : |d| ≤ B * ‖y - p‖ := by simpa [e] using hoff 0
  let t := fun n : ℕ => τ y + n * T + e n
  have ht (n : ℕ) : Φ (t n) y = p + (z n : E) := by
    induction n with
    | zero => simpa [t, e, z] using hy0
    | succ n ih =>
      have he : t (n + 1) = τ (p + (z n : E)) + t n := by
        simp only [t, e, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, u]
        ring
      rw [he, hadd, ih, show z (n + 1) = poincareMap p L (z n) from
        Function.iterate_succ_apply' _ _ _]
      exact (hy.2.2 n).2.2.2
  refine ⟨τ y + d, fun n => ⟨t n, ?_, ?_, ?_⟩⟩
  · rw [ht, add_sub_cancel_left, Submodule.norm_coe]
    exact (hy.2.2 n).1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hab (norm_nonneg _)) (pow_nonneg hq.1.le _))
  · rw [show t n - n * T - (τ y + d) = -(d - e n) by unfold t; ring, abs_neg]
    exact hoff n
  · have hh := (hoff n).trans (mul_le_of_le_one_right (mul_nonneg hB.le (norm_nonneg _))
      (pow_le_one₀ hq.1.le hq.2.le))
    unfold t
    rw [abs_le] at hh hd ⊢
    constructor <;> linarith [hy.1, hy.2.1]

end Clipping
