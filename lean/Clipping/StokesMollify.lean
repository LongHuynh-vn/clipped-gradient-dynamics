module

public import Clipping.Tangent
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
noncomputable section
namespace Clipping
open scoped RealInnerProductSpace NNReal ContDiff Convolution
open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Jensen's inequality in the form used for mollification: a pointwise bound w² ≤ L·t, valid
almost everywhere where the weight does not vanish, is inherited by the averages of `w` and `t`
against a nonnegative weight of unit mass. -/
theorem mollify_average {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {ρ w t : Ω → ℝ} {L : ℝ}
    (hρ : ∀ a, 0 ≤ ρ a) (h1 : ∫ a, ρ a ∂ν = 1) (hw : Integrable (fun a => ρ a * w a) ν)
    (hw2 : Integrable (fun a => ρ a * w a ^ 2) ν) (ht : Integrable (fun a => ρ a * t a) ν)
    (h : ∀ᵐ a ∂ν, ρ a ≠ 0 → w a ^ 2 ≤ L * t a) :
    (∫ a, ρ a * w a ∂ν) ^ 2 ≤ L * ∫ a, ρ a * t a ∂ν := by
  have hρi : Integrable ρ ν := integrable_of_integral_eq_one h1
  set c := ∫ a, ρ a * w a ∂ν with hc
  have h0 : 0 ≤ ∫ a, (ρ a * w a ^ 2 - 2 * c * (ρ a * w a) + c ^ 2 * ρ a) ∂ν :=
    integral_nonneg fun a => by
      have : ρ a * w a ^ 2 - 2 * c * (ρ a * w a) + c ^ 2 * ρ a = ρ a * (w a - c) ^ 2 := by ring
      rw [this]
      exact mul_nonneg (hρ a) (sq_nonneg _)
  have hs : Integrable (fun a => ρ a * w a ^ 2 - 2 * c * (ρ a * w a)) ν :=
    hw2.sub (hw.const_mul _)
  rw [integral_add hs (hρi.const_mul _), integral_sub hw2 (hw.const_mul _), integral_const_mul,
    integral_const_mul, h1, ← hc] at h0
  have hb : ∫ a, ρ a * w a ^ 2 ∂ν ≤ ∫ a, L * (ρ a * t a) ∂ν :=
    integral_mono_ae hw2 (ht.const_mul L) (h.mono fun a ha => by
      by_cases h0 : ρ a = 0
      · simp [h0]
      · have := mul_le_mul_of_nonneg_left (ha h0) (hρ a)
        linarith)
  rw [integral_const_mul] at hb
  linarith

section Mollify

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
  [μ.IsAddHaarMeasure] {φ : E → ℝ} {G : E → E} {k : ℝ≥0}

/-- The mollification `x ↦ ∫ φ(y) G(x − y) dy` of a field `G` by a weight `φ`. -/
def mollify (φ : E → ℝ) (G : E → E) (x : E) : E := ∫ y, φ y • G (x - y) ∂μ

/-- Mollifiers of every radius: a smooth nonnegative weight of unit mass supported in the ball
of radius `ε`. -/
theorem mollify_weight {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : E → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ (∀ y, 0 ≤ φ y) ∧ ∫ y, φ y ∂μ = 1 ∧
      ∀ y, ε < ‖y‖ → φ y = 0 := by
  let b : ContDiffBump (0 : E) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  refine ⟨b.normed μ, b.contDiff_normed, b.hasCompactSupport_normed, b.nonneg_normed,
    b.integral_normed, fun y hy => ?_⟩
  have hs : y ∉ Function.support (b.normed μ) := by
    rw [b.support_normed_eq, Metric.mem_ball, dist_zero_right]
    exact not_lt.mpr hy.le
  simpa using hs

/-- The mollification of a continuous field by a smooth compactly supported weight is smooth. -/
theorem mollify_contDiff (hG : Continuous G) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ContDiff ℝ ∞ (mollify μ φ G) := by
  have h : mollify μ φ G = φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] G := by
    ext x
    simp [mollify, convolution]
  rw [h]
  exact hφc.contDiff_convolution_left _ hφ hG.locallyIntegrable

/-- The derivative of the mollification of a Lipschitz field is the mollification of its almost
everywhere defined derivative. -/
theorem mollify_hasFDerivAt (hG : LipschitzWith k G) (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (x : E) :
    Integrable (fun y => φ y • fderiv ℝ G (x - y)) μ ∧
      HasFDerivAt (mollify μ φ G) (∫ y, φ y • fderiv ℝ G (x - y) ∂μ) x := by
  have hint (z : E) : Integrable (fun y => φ y • G (z - y)) μ :=
    (hφ.smul (hG.continuous.comp (continuous_const.sub continuous_id))
      ).integrable_of_hasCompactSupport hφc.smul_right
  have hφi : Integrable φ μ := hφ.integrable_of_hasCompactSupport hφc
  have hd : ∀ᵐ y ∂μ, DifferentiableAt ℝ G (x - y) :=
    (μ.measurePreserving_sub_left x).quasiMeasurePreserving.ae hG.ae_differentiableAt
  have hm : AEStronglyMeasurable (fun y => φ y • fderiv ℝ G (x - y)) μ :=
    hφ.aestronglyMeasurable.smul
      ((measurable_fderiv ℝ G).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  exact hasFDerivAt_integral_of_dominated_loc_of_lip' (μ := μ)
    (F := fun z y => φ y • G (z - y)) (bound := fun y => |φ y| * k) (s := univ) Filter.univ_mem
    (fun z _ => (hint z).aestronglyMeasurable) (hint x) hm
    (Filter.Eventually.of_forall fun y z _ => by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have := hG.dist_le_mul (z - y) (x - y)
      simpa [dist_eq_norm] using this)
    (hφi.abs.mul_const _) (hd.mono fun y hy => by
      have := (hy.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)).const_smul (φ y)
      simp only [ContinuousLinearMap.comp_id] at this
      exact this)

/-- Mollification by a nonnegative weight of unit mass preserves W² ≤ L·T: if the inequality
holds for the derivative of a Lipschitz field at almost every point of a set `s`, then it holds
for the derivative of the mollified field at every point `x` such that `x − y ∈ s` for all `y`
in the support of the weight. -/
theorem mollify_skew (hG : LipschitzWith k G) (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hφ0 : ∀ y, 0 ≤ φ y) (hφ1 : ∫ y, φ y ∂μ = 1) {L : ℝ} {s : Set E}
    (h : ∀ᵐ x ∂μ, x ∈ s → ∀ e v : E, ‖e‖ = 1 → ‖v‖ = 1 → ⟪e, v⟫ = 0 →
      W (fderiv ℝ G x) e v ^ 2 ≤ L * T (fderiv ℝ G x) e v)
    {x : E} (hx : ∀ y, φ y ≠ 0 → x - y ∈ s) {e v : E} (he : ‖e‖ = 1) (hv : ‖v‖ = 1)
    (ho : ⟪e, v⟫ = 0) :
    W (fderiv ℝ (mollify μ φ G) x) e v ^ 2 ≤ L * T (fderiv ℝ (mollify μ φ G) x) e v := by
  obtain ⟨hi, hd⟩ := mollify_hasFDerivAt μ hG hφ hφc x
  rw [hd.fderiv]
  have hφi : Integrable φ μ := hφ.integrable_of_hasCompactSupport hφc
  have hAm : Measurable fun y => fderiv ℝ G (x - y) :=
    (measurable_fderiv ℝ G).comp (measurable_const.sub measurable_id)
  -- The skew part and the trace as continuous linear functionals of the operator.
  let ℓW : (E →L[ℝ] E) →L[ℝ] ℝ := (innerSL ℝ e).comp (ContinuousLinearMap.apply ℝ E v) -
    (innerSL ℝ v).comp (ContinuousLinearMap.apply ℝ E e)
  let ℓT : (E →L[ℝ] E) →L[ℝ] ℝ := (innerSL ℝ e).comp (ContinuousLinearMap.apply ℝ E e) +
    (innerSL ℝ v).comp (ContinuousLinearMap.apply ℝ E v)
  have hW (B : E →L[ℝ] E) : W B e v = ℓW B := by simp [W, ℓW]
  have hT (B : E →L[ℝ] E) : T B e v = ℓT B := by simp [T, ℓT]
  have hb (ℓ : (E →L[ℝ] E) →L[ℝ] ℝ) (y : E) : ‖ℓ (fderiv ℝ G (x - y))‖ ≤ ‖ℓ‖ * k :=
    (ℓ.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_fderiv_le_of_lipschitz ℝ hG) (norm_nonneg _))
  have hmeas (ℓ : (E →L[ℝ] E) →L[ℝ] ℝ) :
      AEStronglyMeasurable (fun y => ℓ (fderiv ℝ G (x - y))) μ :=
    (ℓ.continuous.measurable.comp hAm).aestronglyMeasurable
  have hcomm (ℓ : (E →L[ℝ] E) →L[ℝ] ℝ) :
      ℓ (∫ y, φ y • fderiv ℝ G (x - y) ∂μ) = ∫ y, φ y * ℓ (fderiv ℝ G (x - y)) ∂μ := by
    rw [← ContinuousLinearMap.integral_comp_comm ℓ hi]
    simp only [map_smul, smul_eq_mul]
  rw [hW, hT, hcomm, hcomm]
  refine mollify_average hφ0 hφ1 (hφi.mul_bdd (hmeas ℓW) (Filter.Eventually.of_forall (hb ℓW)))
    (hφi.mul_bdd (c := (‖ℓW‖ * k) ^ 2) ((hmeas ℓW).pow 2)
      (Filter.Eventually.of_forall fun y => ?_))
    (hφi.mul_bdd (hmeas ℓT) (Filter.Eventually.of_forall (hb ℓT))) ?_
  · rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb ℓW y) 2
  · refine ((μ.measurePreserving_sub_left x).quasiMeasurePreserving.ae h).mono fun y hy hy0 => ?_
    rw [← hW, ← hT]
    exact hy (hx y hy0) e v he hv ho

omit [FiniteDimensional ℝ E] in
/-- Mollification by a nonnegative weight of unit mass does not increase the Lipschitz
constant. -/
theorem mollify_lipschitz (hG : LipschitzWith k G) (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (hφ0 : ∀ y, 0 ≤ φ y) (hφ1 : ∫ y, φ y ∂μ = 1) :
    LipschitzWith k (mollify μ φ G) := by
  have hint (z : E) : Integrable (fun y => φ y • G (z - y)) μ :=
    (hφ.smul (hG.continuous.comp (continuous_const.sub continuous_id))
      ).integrable_of_hasCompactSupport hφc.smul_right
  have hφi : Integrable φ μ := hφ.integrable_of_hasCompactSupport hφc
  refine LipschitzWith.of_dist_le_mul fun x x' => ?_
  rw [dist_eq_norm, mollify, mollify, ← integral_sub (hint x) (hint x')]
  refine (norm_integral_le_of_norm_le (hφi.mul_const (k * dist x x'))
    (Filter.Eventually.of_forall fun y => ?_)).trans_eq (by rw [integral_mul_const, hφ1, one_mul])
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hφ0 y)]
  refine mul_le_mul_of_nonneg_left ?_ (hφ0 y)
  have := hG.dist_le_mul (x - y) (x' - y)
  simpa [dist_eq_norm] using this

/-- Uniform convergence of mollifications: for a weight of unit mass supported in the ball of
radius `ε`, the mollified field is within `k·ε` of a `k`-Lipschitz field. -/
theorem mollify_dist (hG : LipschitzWith k G) (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hφ0 : ∀ y, 0 ≤ φ y) (hφ1 : ∫ y, φ y ∂μ = 1) {ε : ℝ} (hsupp : ∀ y, ε < ‖y‖ → φ y = 0)
    (x : E) : ‖mollify μ φ G x - G x‖ ≤ k * ε := by
  have hint : Integrable (fun y => φ y • G (x - y)) μ :=
    (hφ.smul (hG.continuous.comp (continuous_const.sub continuous_id))
      ).integrable_of_hasCompactSupport hφc.smul_right
  have hφi : Integrable φ μ := hφ.integrable_of_hasCompactSupport hφc
  have e1 : mollify μ φ G x - G x = ∫ y, φ y • (G (x - y) - G x) ∂μ := by
    simp only [smul_sub]
    rw [integral_sub hint (hφi.smul_const _), integral_smul_const, hφ1, one_smul, mollify]
  rw [e1]
  refine (norm_integral_le_of_norm_le (hφi.mul_const (k * ε))
    (Filter.Eventually.of_forall fun y => ?_)).trans_eq (by rw [integral_mul_const, hφ1, one_mul])
  rw [norm_smul, Real.norm_of_nonneg (hφ0 y)]
  by_cases hy : ε < ‖y‖
  · simp [hsupp y hy]
  · refine mul_le_mul_of_nonneg_left ?_ (hφ0 y)
    have := hG.dist_le_mul (x - y) x
    rw [dist_eq_norm, dist_eq_norm, sub_sub_cancel_left, norm_neg] at this
    exact this.trans (mul_le_mul_of_nonneg_left (not_lt.mp hy) k.coe_nonneg)

end Mollify

end Clipping
