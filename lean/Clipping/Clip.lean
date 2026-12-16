module

public import Clipping.Plane
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
noncomputable section
namespace Clipping
open scoped RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {c : ℝ} {g : E}

/-- The clipping rule of equation (1). -/
def clip (c : ℝ) (g : E) : E := (c / max c ‖g‖) • g

/-- The derivative of the clipping rule at a strictly clipped point. -/
def clipDeriv (c : ℝ) (g : E) : E →L[ℝ] E :=
  (c / ‖g‖) • (ContinuousLinearMap.id ℝ E - (innerSL ℝ (‖g‖⁻¹ • g)).smulRight (‖g‖⁻¹ • g))

theorem clip_of_le (hc : 0 < c) (h : ‖g‖ ≤ c) : clip c g = g := by
  rw [clip, max_eq_left h, div_self hc.ne', one_smul]

theorem clip_of_ge (h : c ≤ ‖g‖) : clip c g = (c / ‖g‖) • g := by
  rw [clip, max_eq_right h]

theorem clip_norm_le (hc : 0 ≤ c) (g : E) : ‖clip c g‖ ≤ c := by
  have hm : 0 ≤ max c ‖g‖ := hc.trans (le_max_left _ _)
  rw [clip, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hc hm), div_mul_eq_mul_div]
  exact div_le_of_le_mul₀ hm hc (mul_le_mul_of_nonneg_left (le_max_right _ _) hc)

theorem clipDeriv_apply (c : ℝ) (g v : E) :
    clipDeriv c g v = (c / ‖g‖) • Q (‖g‖⁻¹ • g) v := by
  have h : ⟪v, ‖g‖⁻¹ • g⟫ = ‖g‖⁻¹ * ⟪g, v⟫ := by
    rw [real_inner_smul_right, real_inner_comm]
  simp [clipDeriv, Q, h]

theorem clipDeriv_norm_le (hc : 0 ≤ c) (g : E) : ‖clipDeriv c g‖ ≤ c / ‖g‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hc (norm_nonneg _)) fun v => ?_
  rw [clipDeriv_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hc (norm_nonneg _))]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hc (norm_nonneg _))
  by_cases hg : g = 0
  · simp [hg, Q]
  have hu : ‖‖g‖⁻¹ • g‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)]
  have hq := (projection_sq hu v).2
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by linarith only [hq, sq_nonneg ⟪v, ‖g‖⁻¹ • g⟫])

theorem clip_hasFDerivAt_unclipped (h : ‖g‖ < c) :
    HasFDerivAt (clip c) (ContinuousLinearMap.id ℝ E) g := by
  have hc : 0 < c := (norm_nonneg g).trans_lt h
  refine (hasFDerivAt_id g).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with x hx
  exact clip_of_le hc (le_of_lt hx)

theorem clip_hasFDerivAt_saturated (hc : 0 < c) (h : c < ‖g‖) :
    HasFDerivAt (clip c) (clipDeriv c g) g := by
  have hn : 0 < ‖g‖ := hc.trans h
  have hs : √(‖g‖ ^ 2) = ‖g‖ := Real.sqrt_sq hn.le
  have h1 := (hasStrictFDerivAt_norm_sq g).hasFDerivAt.sqrt (by positivity)
  have h2 := (hasDerivAt_inv (by rw [hs]; exact hn.ne')).comp_hasFDerivAt g h1
  have h3 := (h2.const_mul c).smul (hasFDerivAt_id g)
  refine (h3.congr_of_eventuallyEq ?_).congr_fderiv ?_
  · filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with x hx
    simp only [Pi.smul_apply', Function.comp_apply, id_eq, Real.sqrt_sq (norm_nonneg x)]
    rw [clip_of_ge hx.le, div_eq_mul_inv]
  · ext v
    simp only [hs, clipDeriv]
    simp
    field_simp
    module

end Clipping
