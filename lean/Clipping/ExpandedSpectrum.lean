module

public import Clipping.ModelFactors

@[expose] public section
noncomputable section
namespace Clipping
open WithLp Set Filter Polynomial
open scoped Topology NNReal RealInnerProductSpace

/-- The original samples appear without the common gradient scaling. At c = 1
this is the doubled-clock rate from Section 3.4. -/
theorem eight_added_rate {c : ℝ} (hc : 0 < c) (η : ℝ) (v : V ℝ) :
    addedRate c (eightU c) (eightA c η) (fun _ => 2 * c) v =
      (c / 8) * ∑ i : Fin 8, (length3 (sampleGrad η (frameIndex i) (ofLp v)))⁻¹ := by
  rw [addedRate, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hg : eightU c i + eightA c η i v =
      (2 * c) • toLp 2 (sampleGrad η (frameIndex i) (ofLp v)) := by
    rw [← (tenLoss_gradient c η 0 0).1 (frameIndex i) v]
    show _ = _root_.gradient (quadraticLoss (eightU c i) (eightA c η i)) v
    rw [quadraticLoss_gradient (eightA_selfAdjoint c η i)]
  have hl : length3 (sampleGrad η (frameIndex i) (ofLp v)) =
      ‖toLp 2 (sampleGrad η (frameIndex i) (ofLp v))‖ := rfl
  rw [hg, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * c), ← hl,
    Fintype.card_fin, div_eq_mul_inv c (2 * c * _), mul_inv]
  push_cast
  have hh : (2 * c)⁻¹ * (2 * c) = 1 := inv_mul_cancel₀ (by positivity)
  linear_combination c * (length3 (sampleGrad η (frameIndex i) (ofLp v)))⁻¹ / 8 * hh

/-- Scalar solution of the added block of the variational equation at every time. -/
theorem added_variation {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c)
    {u : ι → E} {A : ι → E →L[ℝ] E} (hA : ∀ i, IsSelfAdjoint (A i))
    (κ : ι → ℝ) {γ : ℝ → E} (hg : Continuous γ)
    (hs : ∀ t i, c < ‖u i + A i (γ t)‖) (z : Z) (t : ℝ) :
    let F := clippedFlow c fun i => quadraticLoss (toLp 2 (u i, (0 : Z))) (blockOp (A i) (κ i))
    let y := fun s => blockFactor (fun a => addedRate c u A κ (γ a)) s • toLp 2 ((0 : E), z)
    y 0 = toLp 2 (0, z) ∧ HasDerivAt y (fderiv ℝ F (toLp 2 (γ t, 0)) (y t)) t := by
  intro F y
  have hσ : Continuous (fun t => addedRate c u A κ (γ t)) := by
    refine continuous_finsetSum _ fun i _ => continuous_const.mul
      ((continuous_const.div (continuous_const.add ((A i).continuous.comp hg)).norm ?_).mul
        continuous_const)
    exact fun s => (hc.trans (hs s i)).ne'
  refine ⟨by simp [y, blockFactor], ?_⟩
  unfold y F
  rw [map_smul, added_field_deriv hc hA κ (hs t), smul_smul]
  exact (blockFactor_deriv hσ t).smul_const _

/-- Expanded time-T polynomial for every flow and every time-T derivative at
the chosen base point. Repeated transverse factors are allowed. -/
theorem full_charpoly {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → E} {γ : ℝ → E} {T μ ν lam : ℝ}
    (h : FactoredCycle F γ T μ ν lam (Module.finrank ℝ E - 3))
    {Φ : ℝ → E → E} (h0 : ∀ x, Φ 0 x = x)
    (hd : ∀ t x, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t)
    {D : E →L[ℝ] E} (hD : HasFDerivAt (Φ T) D (γ 0)) :
    LinearMap.charpoly (D : E →ₗ[ℝ] E) =
      (X - 1) * (X - C μ) * (X - C ν) * (X - C lam) ^ (Module.finrank ℝ E - 3) := by
  obtain ⟨K, hK⟩ := h.lip
  obtain ⟨Ψ, hΨ0, hΨ, J, hJ, hq⟩ := h.mono
  have he : Φ T = Ψ T := by
    funext x
    have hh : (fun s => Φ s x) = (fun s => Ψ s x) :=
      (ode_lipschitz_existsUnique hK x).unique
        ⟨h0 x, fun t => hd t x⟩ ⟨hΨ0 x, fun t => hΨ t x⟩
    exact congrFun hh T
  rw [he] at hD
  rw [hD.unique hJ, hq]
  simp only [transversePoly, map_one, mul_assoc]

end Clipping
