module

public import Clipping.Tangent
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

@[expose] public section
noncomputable section
namespace Clipping
open scoped RealInnerProductSpace
open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Green's identity for a C² map of a rectangle and a C¹ field: the counterclockwise circulation
of `G` along the image of the boundary equals the integral of the skew part of `DG` on the pair
`(∂ₜX, ∂ₛX)`. -/
theorem green_rectangle {X : ℝ × ℝ → E} {G : E → E} (hX : ContDiff ℝ 2 X) (hG : ContDiff ℝ 1 G)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    (∫ s in a..b, ⟪G (X (s, c)), fderiv ℝ X (s, c) (1, 0)⟫)
        + (∫ t in c..d, ⟪G (X (b, t)), fderiv ℝ X (b, t) (0, 1)⟫)
        - (∫ s in a..b, ⟪G (X (s, d)), fderiv ℝ X (s, d) (1, 0)⟫)
        - (∫ t in c..d, ⟪G (X (a, t)), fderiv ℝ X (a, t) (0, 1)⟫) =
      ∫ p in Icc a b ×ˢ Icc c d,
        W (fderiv ℝ G (X p)) (fderiv ℝ X p (0, 1)) (fderiv ℝ X p (1, 0)) := by
  have hXd : Differentiable ℝ X := hX.differentiable (by norm_num)
  have hGd : Differentiable ℝ G := hG.differentiable one_ne_zero
  have hX1 : ContDiff ℝ 1 (fderiv ℝ X) := hX.fderiv_right (by norm_num)
  have hX1d : Differentiable ℝ (fderiv ℝ X) := hX1.differentiable one_ne_zero
  have hXc : Continuous (fderiv ℝ X) := hX1.continuous
  have hGc : Continuous (fderiv ℝ G) := hG.continuous_fderiv one_ne_zero
  have hGX (p : ℝ × ℝ) :
      HasFDerivAt (fun q => G (X q)) ((fderiv ℝ G (X p)).comp (fderiv ℝ X p)) p :=
    (hGd (X p)).hasFDerivAt.comp p (hXd p).hasFDerivAt
  have hDX (w p : ℝ × ℝ) : HasFDerivAt (fun q => fderiv ℝ X q w)
      ((ContinuousLinearMap.apply ℝ E w).comp (fderiv ℝ (fderiv ℝ X) p)) p :=
    (ContinuousLinearMap.apply ℝ E w).hasFDerivAt.comp p (hX1d p).hasFDerivAt
  have hsymm (p : ℝ × ℝ) := hX.contDiffAt.isSymmSndFDerivAt (x := p) (by simp)
  have hcont (w : ℝ × ℝ) : Continuous fun p => ⟪G (X p), fderiv ℝ X p w⟫ :=
    (hG.continuous.comp hX.continuous).inner (hXc.clm_apply continuous_const)
  have hW : Continuous fun p =>
      W (fderiv ℝ G (X p)) (fderiv ℝ X p (0, 1)) (fderiv ℝ X p (1, 0)) := by
    have h1 (w : ℝ × ℝ) : Continuous fun p => fderiv ℝ X p w := hXc.clm_apply continuous_const
    have h2 (w : ℝ × ℝ) : Continuous fun p => fderiv ℝ G (X p) (fderiv ℝ X p w) :=
      (hGc.comp hX.continuous).clm_apply (h1 w)
    exact ((h1 _).inner (h2 _)).sub ((h1 _).inner (h2 _))
  have key := integral_divergence_prod_Icc_of_hasFDerivAt_of_le
    (fun p => ⟪G (X p), fderiv ℝ X p (0, 1)⟫) (fun p => -⟪G (X p), fderiv ℝ X p (1, 0)⟫)
    (fun p => (fderivInnerCLM ℝ (G (X p), fderiv ℝ X p (0, 1))).comp
      (((fderiv ℝ G (X p)).comp (fderiv ℝ X p)).prod
        ((ContinuousLinearMap.apply ℝ E (0, 1)).comp (fderiv ℝ (fderiv ℝ X) p))))
    (fun p => -(fderivInnerCLM ℝ (G (X p), fderiv ℝ X p (1, 0))).comp
      (((fderiv ℝ G (X p)).comp (fderiv ℝ X p)).prod
        ((ContinuousLinearMap.apply ℝ E (1, 0)).comp (fderiv ℝ (fderiv ℝ X) p))))
    (a, c) (b, d) ⟨hab, hcd⟩ (hcont _).continuousOn (hcont _).neg.continuousOn
    (fun p _ => (hGX p).inner ℝ (hDX _ p)) (fun p _ => ((hGX p).inner ℝ (hDX _ p)).neg)
  have hint (p : ℝ × ℝ) :
      ((fderivInnerCLM ℝ (G (X p), fderiv ℝ X p (0, 1))).comp
        (((fderiv ℝ G (X p)).comp (fderiv ℝ X p)).prod
          ((ContinuousLinearMap.apply ℝ E (0, 1)).comp (fderiv ℝ (fderiv ℝ X) p)))) (1, 0) +
      (-(fderivInnerCLM ℝ (G (X p), fderiv ℝ X p (1, 0))).comp
        (((fderiv ℝ G (X p)).comp (fderiv ℝ X p)).prod
          ((ContinuousLinearMap.apply ℝ E (1, 0)).comp (fderiv ℝ (fderiv ℝ X) p)))) (0, 1) =
      W (fderiv ℝ G (X p)) (fderiv ℝ X p (0, 1)) (fderiv ℝ X p (1, 0)) := by
    simp only [neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, ContinuousLinearMap.apply_apply, W,
      hsymm p (1, 0) (0, 1), real_inner_comm (fderiv ℝ X p (0, 1))]
    rw [real_inner_comm (fderiv ℝ X p (1, 0))]
    ring
  simp only [hint] at key
  rw [Icc_prod_Icc, key (hW.continuousOn.integrableOn_compact isCompact_Icc)]
  simp only [intervalIntegral.integral_neg]
  ring

/-- Green's identity when one edge is collapsed to a point and the two side edges coincide: the
side edges cancel and only the outer edge contributes. -/
theorem green_collapsed {X : ℝ × ℝ → E} {G : E → E} (hX : ContDiff ℝ 2 X) (hG : ContDiff ℝ 1 G)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hpoint : ∀ t ∈ Icc c d, X (a, t) = X (a, c))
    (hside : ∀ s ∈ Icc a b, X (s, c) = X (s, d)) :
    ∫ t in c..d, ⟪G (X (b, t)), fderiv ℝ X (b, t) (0, 1)⟫ =
      ∫ p in Icc a b ×ˢ Icc c d,
        W (fderiv ℝ G (X p)) (fderiv ℝ X p (0, 1)) (fderiv ℝ X p (1, 0)) := by
  have hXd : Differentiable ℝ X := hX.differentiable (by norm_num)
  have hs (s t : ℝ) : HasDerivAt (fun r => X (r, t)) (fderiv ℝ X (s, t) (1, 0)) s :=
    (hXd (s, t)).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
  have ht (s t : ℝ) : HasDerivAt (fun r => X (s, r)) (fderiv ℝ X (s, t) (0, 1)) t :=
    (hXd (s, t)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
  have hside' : ∫ s in a..b, ⟪G (X (s, c)), fderiv ℝ X (s, c) (1, 0)⟫ =
      ∫ s in a..b, ⟪G (X (s, d)), fderiv ℝ X (s, d) (1, 0)⟫ := by
    refine intervalIntegral.integral_congr_Ioo_of_le hab fun s hs' => ?_
    have hev : (fun r => X (r, d)) =ᶠ[nhds s] fun r => X (r, c) := by
      filter_upwards [Icc_mem_nhds hs'.1 hs'.2] with r hr using (hside r hr).symm
    have e1 : X (s, c) = X (s, d) := hside s ⟨hs'.1.le, hs'.2.le⟩
    have e2 : fderiv ℝ X (s, c) (1, 0) = fderiv ℝ X (s, d) (1, 0) :=
      ((hs s c).congr_of_eventuallyEq hev).unique (hs s d)
    simp only [e1, e2]
  have hpoint' : ∫ t in c..d, ⟪G (X (a, t)), fderiv ℝ X (a, t) (0, 1)⟫ = 0 := by
    refine (intervalIntegral.integral_congr_Ioo_of_le hcd fun t ht' => ?_).trans
      intervalIntegral.integral_zero
    have hev : (fun r => X (a, r)) =ᶠ[nhds t] fun _ => X (a, c) := by
      filter_upwards [Icc_mem_nhds ht'.1 ht'.2] with r hr using hpoint r hr
    have e1 : fderiv ℝ X (a, t) (0, 1) = 0 :=
      (ht a t).unique ((hasDerivAt_const t (X (a, c))).congr_of_eventuallyEq hev)
    simp only [e1, inner_zero_right]
  have h := green_rectangle hX hG hab hcd
  rw [hside', hpoint'] at h
  rw [← h]
  ring

/-- The cone with vertex `x₀` over a curve `γ`. -/
def coneMap (x₀ : E) (γ : ℝ → E) (p : ℝ × ℝ) : E := (1 - p.1) • x₀ + p.1 • γ p.2

/-- The cone over a C² curve is C², with partial derivatives `γ t − x₀` and `s • γ' t`. -/
theorem cone_contDiff {γ : ℝ → E} (hγ : ContDiff ℝ 2 γ) (x₀ : E) :
    ContDiff ℝ 2 (coneMap x₀ γ) ∧
      ∀ p, fderiv ℝ (coneMap x₀ γ) p (1, 0) = γ p.2 - x₀ ∧
        fderiv ℝ (coneMap x₀ γ) p (0, 1) = p.1 • deriv γ p.2 := by
  have hX : ContDiff ℝ 2 (coneMap x₀ γ) :=
    ((contDiff_const.sub contDiff_fst).smul contDiff_const).add
      (contDiff_fst.smul (hγ.comp contDiff_snd))
  have hXd : Differentiable ℝ (coneMap x₀ γ) := hX.differentiable (by norm_num)
  have hγd : Differentiable ℝ γ := hγ.differentiable (by norm_num)
  refine ⟨hX, fun ⟨s, t⟩ => ⟨?_, ?_⟩⟩
  · have h1 : HasDerivAt (fun r => coneMap x₀ γ (r, t)) (fderiv ℝ (coneMap x₀ γ) (s, t) (1, 0)) s :=
      HasFDerivAt.comp_hasDerivAt (f := fun r => (r, t)) s (hXd (s, t)).hasFDerivAt
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
    have h2 : HasDerivAt (fun r => coneMap x₀ γ (r, t)) (γ t - x₀) s := by
      have := (((hasDerivAt_id s).const_sub 1).smul_const x₀).add
        ((hasDerivAt_id s).smul_const (γ t))
      refine this.congr_deriv ?_
      simp only [neg_smul, one_smul]
      abel
    exact h1.unique h2
  · have h1 : HasDerivAt (fun r => coneMap x₀ γ (s, r)) (fderiv ℝ (coneMap x₀ γ) (s, t) (0, 1)) t :=
      HasFDerivAt.comp_hasDerivAt (f := fun r => (s, r)) t (hXd (s, t)).hasFDerivAt
        ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
    have h2 : HasDerivAt (fun r => coneMap x₀ γ (s, r)) (s • deriv γ t) t := by
      simpa [coneMap] using ((hγd t).hasDerivAt.const_smul s).const_add ((1 - s) • x₀)
    exact h1.unique h2

/-- Stokes' identity for the cone over a closed C² curve: the circulation of `G` along the curve
equals the integral of the skew part of `DG` over the parameter rectangle of the cone. -/
theorem cone_circulation {γ : ℝ → E} {G : E → E} (hγ : ContDiff ℝ 2 γ) (hG : ContDiff ℝ 1 G)
    (x₀ : E) {P : ℝ} (hP : 0 ≤ P) (hclosed : γ P = γ 0) :
    ∫ t in 0..P, ⟪G (γ t), deriv γ t⟫ =
      ∫ p in Icc 0 1 ×ˢ Icc 0 P,
        W (fderiv ℝ G (coneMap x₀ γ p)) (p.1 • deriv γ p.2) (γ p.2 - x₀) := by
  obtain ⟨hX, hd⟩ := cone_contDiff hγ x₀
  have h := green_collapsed hX hG zero_le_one hP (fun t _ => by simp [coneMap])
    (fun s _ => by simp [coneMap, hclosed])
  simp only [hd] at h
  rw [← h]
  simp [coneMap]

/-- The circulation of the field along a solution of γ' = −G(γ) is minus the energy. -/
theorem orbit_circulation {γ : ℝ → E} {G : E → E} (hγ : ∀ t, HasDerivAt γ (-G (γ t)) t)
    (a b : ℝ) : ∫ t in a..b, ⟪G (γ t), deriv γ t⟫ = -∫ t in a..b, ‖deriv γ t‖ ^ 2 := by
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [(hγ t).deriv, inner_neg_right, norm_neg, real_inner_self_eq_norm_sq]

/-- A periodic solution of γ' = −G(γ) with zero circulation over one period is constant. -/
theorem orbit_const {γ : ℝ → E} {G : E → E} {P : ℝ} (hG : Continuous G) (hP : 0 < P)
    (hγ : ∀ t, HasDerivAt γ (-G (γ t)) t) (hper : ∀ t, γ (t + P) = γ t)
    (h : ∫ t in 0..P, ⟪G (γ t), deriv γ t⟫ = 0) (t : ℝ) : γ t = γ 0 := by
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  have hf : Continuous fun t => ‖G (γ t)‖ ^ 2 := ((hG.comp hc).norm).pow 2
  have hint : ∫ t in 0..P, ‖G (γ t)‖ ^ 2 = 0 := by
    have h1 := orbit_circulation hγ 0 P
    simp only [(hγ _).deriv, norm_neg] at h1 h
    linarith
  have hae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hP.le
    (Filter.Eventually.of_forall fun t => sq_nonneg _) (hf.intervalIntegrable 0 P)).mp hint
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hae
  have hzero := Measure.eqOn_Icc_of_ae_eq volume hP.ne hae hf.continuousOn continuousOn_const
  have hG0 (s : ℝ) : G (γ s) = 0 := by
    obtain ⟨y, hy, hys⟩ := Function.Periodic.exists_mem_Ico₀ (f := γ) hper hP s
    have := hzero ⟨hy.1, hy.2.le⟩
    rw [hys]
    simpa using this
  exact is_const_of_deriv_eq_zero (fun s => (hγ s).differentiableAt)
    (fun s => by rw [(hγ s).deriv, hG0 s, neg_zero]) t 0

end Clipping
