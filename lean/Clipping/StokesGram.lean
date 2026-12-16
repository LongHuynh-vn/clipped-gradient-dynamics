module

public import Clipping.Stokes
public import Mathlib.Analysis.ODE.Gronwall

@[expose] public section
noncomputable section
namespace Clipping
open scoped RealInnerProductSpace
open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Minus half the rate of change of `gram e v` under ė = −A e, v̇ = −A v. It equals `gram e v`
times the trace of `A` on the plane of `e` and `v`. -/
def gramRate (A : E → E) (e v : E) : ℝ :=
  ⟪e, A e⟫ * ⟪v, v⟫ + ⟪e, e⟫ * ⟪v, A v⟫ - ⟪e, v⟫ * (⟪e, A v⟫ + ⟪v, A e⟫)

/-- The trace of `A` on the plane spanned by `e` and `v`; zero for a degenerate pair. -/
def gramTrace (A : E → E) (e v : E) : ℝ := gramRate A e v / gram e v

/-- The Gram determinant is nonnegative. -/
theorem gram_nonneg (e v : E) : 0 ≤ gram e v := by
  have h := real_inner_mul_inner_self_le e v
  rw [gram, sq]
  linarith

/-- The derivative of the Gram determinant along the variational equation, at any frame. -/
theorem gram_deriv {e v : ℝ → E} {t : ℝ} (A : E → E)
    (de : HasDerivAt e (-A (e t)) t) (dv : HasDerivAt v (-A (v t)) t) :
    HasDerivAt (fun r => gram (e r) (v r)) (-2 * gramRate A (e t) (v t)) t := by
  refine (((de.inner ℝ de).fun_mul (dv.inner ℝ dv)).fun_sub
    ((de.inner ℝ dv).fun_pow 2)).congr_deriv ?_
  simp [gramRate, real_inner_comm (e t) (A (e t)), real_inner_comm (v t) (A (v t)),
    real_inner_comm (v t) (A (e t))]
  ring

/-- Gram determinant, trace rate and skew part of a pair written in an orthonormal frame. -/
theorem gram_frame (A : E →ₗ[ℝ] E) {e₁ e₂ : E} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
    (ho : ⟪e₁, e₂⟫ = 0) (a b c d : ℝ) :
    gram (a • e₁ + b • e₂) (c • e₁ + d • e₂) = (a * d - b * c) ^ 2 ∧
    gramRate A (a • e₁ + b • e₂) (c • e₁ + d • e₂) = (a * d - b * c) ^ 2 * T A e₁ e₂ ∧
    W A (a • e₁ + b • e₂) (c • e₁ + d • e₂) = (a * d - b * c) * W A e₁ e₂ := by
  have h11 : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₁, one_pow]
  have h22 : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₂, one_pow]
  have h21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact ho
  refine ⟨?_, ?_, ?_⟩ <;>
  simp only [gram, gramRate, T, W, map_add, map_smul, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, h11, h22, ho, h21] <;>
  ring

/-- In every orthonormal frame of the plane of a nondegenerate pair, `gramTrace` is the trace
`T` of the operator on that plane. -/
theorem gram_trace_frame (A : E →ₗ[ℝ] E) {e₁ e₂ : E} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
    (ho : ⟪e₁, e₂⟫ = 0) {a b c d : ℝ} (hdet : a * d - b * c ≠ 0) :
    gramTrace A (a • e₁ + b • e₂) (c • e₁ + d • e₂) = T A e₁ e₂ := by
  obtain ⟨hg, hr, -⟩ := gram_frame A h₁ h₂ ho a b c d
  rw [gramTrace, hg, hr, mul_div_cancel_left₀ _ (pow_ne_zero 2 hdet)]

/-- A nondegenerate pair is a combination of an orthonormal frame of its plane. -/
theorem gram_frame_exists {e v : E} (h : gram e v ≠ 0) :
    ∃ (e₁ e₂ : E) (a b c d : ℝ), ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧
      e = a • e₁ + b • e₂ ∧ v = c • e₁ + d • e₂ := by
  have he : e ≠ 0 := by
    rintro rfl
    simp [gram] at h
  have hn : ‖e‖ ≠ 0 := norm_ne_zero_iff.mpr he
  have hee : ⟪e, e⟫ = ‖e‖ ^ 2 := real_inner_self_eq_norm_sq e
  set w := v - (⟪e, v⟫ / ‖e‖ ^ 2) • e with hw
  have hwe : ⟪e, w⟫ = 0 := by
    rw [hw, inner_sub_right, real_inner_smul_right, hee]
    field_simp
    ring
  have hww : ⟪w, w⟫ = gram e v / ‖e‖ ^ 2 := by
    have h1 : ⟪w, w⟫ = ⟪v, w⟫ := by
      conv_lhs => rw [hw, inner_sub_left, real_inner_smul_left, hwe]
      rw [mul_zero, sub_zero]
    rw [h1, hw, inner_sub_right, real_inner_smul_right, gram, hee, real_inner_comm e v]
    field_simp
  have hw0 : w ≠ 0 := by
    intro h0
    rw [h0, inner_zero_left] at hww
    exact h (by
      have := hww.symm
      field_simp at this
      linarith)
  have hnw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
  refine ⟨‖e‖⁻¹ • e, ‖w‖⁻¹ • w, ‖e‖, 0, ⟪e, v⟫ / ‖e‖, ‖w‖, ?_, ?_, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnw]
  · rw [real_inner_smul_left, real_inner_smul_right, hwe, mul_zero, mul_zero]
  · rw [smul_smul, mul_inv_cancel₀ hn, one_smul, zero_smul, add_zero]
  · rw [smul_smul, smul_smul, mul_inv_cancel₀ hnw, one_smul, hw]
    have : ⟪e, v⟫ / ‖e‖ * ‖e‖⁻¹ = ⟪e, v⟫ / ‖e‖ ^ 2 := by
      field_simp
    rw [this]
    abel

/-- On a degenerate pair both the trace rate and the skew part vanish. -/
theorem gram_degenerate (A : E →ₗ[ℝ] E) {e v : E} (h : gram e v = 0) :
    gramRate A e v = 0 ∧ W A e v = 0 := by
  by_cases he : e = 0
  · subst he
    simp [gramRate, W]
  have hn : ‖e‖ ≠ 0 := norm_ne_zero_iff.mpr he
  have hee : ⟪e, e⟫ = ‖e‖ ^ 2 := real_inner_self_eq_norm_sq e
  have hv : v = (⟪e, v⟫ / ‖e‖ ^ 2) • e := by
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hee,
      real_inner_comm e v]
    rw [gram, hee] at h
    refine Eq.trans ?_ (show (‖e‖ ^ 2 * ⟪v, v⟫ - ⟪e, v⟫ ^ 2) / ‖e‖ ^ 2 = 0 by rw [h, zero_div])
    field_simp
    ring
  rw [hv]
  simp only [gramRate, W, map_smul, real_inner_smul_left, real_inner_smul_right]
  constructor <;> ring

/-- A plane inequality W² ≤ L·T on orthonormal frames extends to every pair, with the trace
weighted by the Gram determinant. -/
theorem gram_skew_trace (A : E →ₗ[ℝ] E) {L : ℝ}
    (h : ∀ e v : E, ‖e‖ = 1 → ‖v‖ = 1 → ⟪e, v⟫ = 0 → W A e v ^ 2 ≤ L * T A e v) (e v : E) :
    W A e v ^ 2 ≤ L * gramRate A e v := by
  by_cases hg : gram e v = 0
  · rw [(gram_degenerate A hg).1, (gram_degenerate A hg).2]
    simp
  obtain ⟨e₁, e₂, a, b, c, d, h₁, h₂, ho, rfl, rfl⟩ := gram_frame_exists hg
  obtain ⟨-, hr, hw⟩ := gram_frame A h₁ h₂ ho a b c d
  rw [hr, hw, mul_pow]
  linarith [mul_le_mul_of_nonneg_left (h e₁ e₂ h₁ h₂ ho) (sq_nonneg (a * d - b * c))]

/-- The trace rate is at most twice the operator norm times the Gram determinant. -/
theorem gram_rate_bound (A : E →L[ℝ] E) (e v : E) :
    |gramRate A e v| ≤ 2 * ‖A‖ * gram e v := by
  by_cases hg : gram e v = 0
  · have h0 : gramRate A e v = 0 := (gram_degenerate (A : E →ₗ[ℝ] E) hg).1
    rw [h0, hg]
    simp
  obtain ⟨e₁, e₂, a, b, c, d, h₁, h₂, ho, rfl, rfl⟩ := gram_frame_exists hg
  have hgr := (gram_frame (A : E →ₗ[ℝ] E) h₁ h₂ ho a b c d).1
  have hr : gramRate A (a • e₁ + b • e₂) (c • e₁ + d • e₂) = (a * d - b * c) ^ 2 * T A e₁ e₂ :=
    (gram_frame (A : E →ₗ[ℝ] E) h₁ h₂ ho a b c d).2.1
  have hb (x : E) (hx : ‖x‖ = 1) : |⟪x, A x⟫| ≤ ‖A‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have := A.le_opNorm x
    rw [hx] at this ⊢
    linarith
  have hT : |T A e₁ e₂| ≤ 2 * ‖A‖ := by
    unfold T
    exact (abs_add_le _ _).trans (by linarith [hb e₁ h₁, hb e₂ h₂])
  rw [hgr, hr, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right hT (sq_nonneg _)

/-- The rate of change of the area density is the plane trace times the density, and is bounded
by twice the operator norm times the density. -/
theorem gram_density_rate (A : E →L[ℝ] E) (e v : E) :
    gramRate A e v / √(gram e v) = gramTrace A e v * √(gram e v) ∧
      |gramRate A e v / √(gram e v)| ≤ 2 * ‖A‖ * √(gram e v) := by
  by_cases h0 : gram e v = 0
  · simp [h0, gramTrace]
  have hpos : 0 < gram e v := lt_of_le_of_ne (gram_nonneg _ _) (Ne.symm h0)
  have hs : 0 < √(gram e v) := Real.sqrt_pos.mpr hpos
  have hss : √(gram e v) * √(gram e v) = gram e v := Real.mul_self_sqrt hpos.le
  refine ⟨?_, ?_⟩
  · rw [gramTrace, div_mul_eq_mul_div, div_eq_div_iff hs.ne' h0, mul_assoc, hss]
  · rw [abs_div, abs_of_pos hs, div_le_iff₀ hs, mul_assoc, hss]
    exact gram_rate_bound A e v

/-- Rank is constant along the variational equation: a frame that is degenerate at one time is
degenerate at all times. -/
theorem gram_rank {e v : ℝ → E} {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    (de : ∀ τ, HasDerivAt e (-(A τ (e τ))) τ) (dv : ∀ τ, HasDerivAt v (-(A τ (v τ))) τ)
    {τ₀ : ℝ} (h0 : gram (e τ₀) (v τ₀) = 0) (τ : ℝ) : gram (e τ) (v τ) = 0 := by
  have fwd (g g' B : ℝ → ℝ) (hB : Continuous B) (hg : ∀ r, HasDerivAt g (g' r) r)
      (hb : ∀ r, |g' r| ≤ B r * |g r|) (a b : ℝ) (hab : a ≤ b) (ha : g a = 0) : g b = 0 := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hB.continuousOn (s := Icc a b))
    refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := C) (f' := g')
      (fun r _ => (hg r).continuousAt.continuousWithinAt) (fun r _ => (hg r).hasDerivWithinAt) ha
      (fun r hr => ?_) b ⟨hab, le_rfl⟩
    refine (hb r).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    exact (le_abs_self _).trans (hC r ⟨hr.1, hr.2.le⟩)
  have hg (r : ℝ) := gram_deriv (A r) (de r) (dv r)
  have hb (r : ℝ) : |-2 * gramRate (A r) (e r) (v r)| ≤ 4 * ‖A r‖ * |gram (e r) (v r)| := by
    rw [abs_mul, abs_of_nonneg (gram_nonneg _ _)]
    have := gram_rate_bound (A r) (e r) (v r)
    norm_num
    linarith
  have hB : Continuous fun r => 4 * ‖A r‖ := continuous_const.mul hA.norm
  rcases le_total τ₀ τ with h | h
  · exact fwd _ _ _ hB hg hb τ₀ τ h h0
  · refine fwd (fun r => gram (e (-r)) (v (-r))) (fun r => 2 * gramRate (A (-r)) (e (-r)) (v (-r)))
      (fun r => 4 * ‖A (-r)‖) (hB.comp continuous_neg) (fun r => ?_) (fun r => ?_) (-τ₀) (-τ)
      (neg_le_neg h) (by simpa using h0) |> fun h => by simpa using h
    · exact ((hg (-r)).comp r (hasDerivAt_neg r)).congr_deriv (by ring)
    · have := hb (-r)
      rw [abs_mul] at this ⊢
      norm_num at this ⊢
      exact this

/-- The derivative of the area density along the variational equation, including degenerate
frames. -/
theorem gram_sqrt_deriv {e v : ℝ → E} {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    (de : ∀ τ, HasDerivAt e (-(A τ (e τ))) τ) (dv : ∀ τ, HasDerivAt v (-(A τ (v τ))) τ) (τ : ℝ) :
    HasDerivAt (fun r => √(gram (e r) (v r)))
      (-(gramRate (A τ) (e τ) (v τ) / √(gram (e τ) (v τ)))) τ := by
  by_cases h0 : gram (e τ) (v τ) = 0
  · have hz : (fun r => √(gram (e r) (v r))) = fun _ => 0 := by
      funext r
      rw [gram_rank hA de dv h0 r, Real.sqrt_zero]
    rw [hz, h0, Real.sqrt_zero, div_zero, neg_zero]
    exact hasDerivAt_const τ 0
  · refine ((gram_deriv (A τ) (de τ) (dv τ)).sqrt h0).congr_deriv ?_
    have hs : √(gram (e τ) (v τ)) ≠ 0 := Real.sqrt_ne_zero'.mpr
      (lt_of_le_of_ne (gram_nonneg _ _) (Ne.symm h0))
    field_simp

end Clipping
