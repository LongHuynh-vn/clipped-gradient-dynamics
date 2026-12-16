module

public import Clipping.Area
public import Clipping.StokesGram
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
noncomputable section
namespace Clipping
open scoped RealInnerProductSpace
open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cauchy-Schwarz with the area density: for continuous frame fields `e`, `v` and operators `A`
satisfying W² ≤ L·T on every plane at the points of `R`, the square of the integral of the skew
part is at most `L` times the area times the integral of the plane trace against the area
density. -/
theorem surface_circulation_bound {e v : ℝ × ℝ → E} {A : ℝ × ℝ → E →L[ℝ] E} {L : ℝ}
    {R : Set (ℝ × ℝ)} (he : Continuous e) (hv : Continuous v) (hA : Continuous A)
    (hR : IsCompact R)
    (hskew : ∀ p ∈ R, ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ⟪x, y⟫ = 0 →
      W (A p) x y ^ 2 ≤ L * T (A p) x y) :
    (∫ p in R, W (A p) (v p) (e p)) ^ 2 ≤
      L * (∫ p in R, √(gram (e p) (v p))) *
        ∫ p in R, gramTrace (A p) (e p) (v p) * √(gram (e p) (v p)) := by
  have hgc : Continuous fun p => gram (e p) (v p) := by
    simp only [gram]
    fun_prop
  have hρc : Continuous fun p => √(gram (e p) (v p)) := hgc.sqrt
  have hρ0 (p : ℝ × ℝ) : 0 ≤ √(gram (e p) (v p)) := Real.sqrt_nonneg _
  have hWc : Continuous fun p => W (A p) (v p) (e p) := by
    simp only [W]
    fun_prop
  have hRc : Continuous fun p => gramRate (A p) (e p) (v p) := by
    simp only [gramRate]
    fun_prop
  -- Pointwise relations between the skew part, the trace and the density.
  have hWz (p : ℝ × ℝ) (h0 : gram (e p) (v p) = 0) : W (A p) (v p) (e p) = 0 := by
    have h := (gram_degenerate (A p : E →ₗ[ℝ] E) h0).2
    simp only [W] at h ⊢
    simp only [ContinuousLinearMap.coe_coe] at h
    linarith
  have hsq (p : ℝ × ℝ) (hp : p ∈ R) :
      W (A p) (v p) (e p) ^ 2 ≤ L * gramRate (A p) (e p) (v p) := by
    have h := gram_skew_trace (A p : E →ₗ[ℝ] E) (hskew p hp) (e p) (v p)
    simp only [W] at h ⊢
    simp only [ContinuousLinearMap.coe_coe] at h
    nlinarith
  have hloc (p : ℝ × ℝ) (hp : p ∈ R) : (W (A p) (v p) (e p) / √(gram (e p) (v p))) ^ 2 ≤
      L * gramTrace (A p) (e p) (v p) := by
    rw [div_pow, Real.sq_sqrt (gram_nonneg _ _), gramTrace, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hsq p hp) (gram_nonneg _ _)
  have hwρ (p : ℝ × ℝ) :
      W (A p) (v p) (e p) / √(gram (e p) (v p)) * √(gram (e p) (v p)) = W (A p) (v p) (e p) := by
    by_cases h0 : gram (e p) (v p) = 0
    · rw [hWz p h0, zero_div, zero_mul]
    · exact div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr
        (lt_of_le_of_ne (gram_nonneg _ _) (Ne.symm h0)))
  have htb (p : ℝ × ℝ) : ‖gramTrace (A p) (e p) (v p) * √(gram (e p) (v p))‖ ≤
      2 * ‖A p‖ * √(gram (e p) (v p)) := by
    rw [← (gram_density_rate (A p) (e p) (v p)).1, Real.norm_eq_abs]
    exact (gram_density_rate (A p) (e p) (v p)).2
  -- The area measure and the integrals against it.
  set ρ : ℝ × ℝ → ENNReal := fun p => ENNReal.ofReal √(gram (e p) (v p)) with hρ
  have hρm : Measurable ρ := hρc.measurable.ennreal_ofReal
  have hρlt : ∀ᵐ p ∂(volume.restrict R), ρ p < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hρr (p : ℝ × ℝ) : (ρ p).toReal = √(gram (e p) (v p)) := ENNReal.toReal_ofReal (hρ0 p)
  have hρi : IntegrableOn (fun p => √(gram (e p) (v p))) R :=
    hρc.continuousOn.integrableOn_compact hR
  set μ : Measure (ℝ × ℝ) := (volume.restrict R).withDensity ρ with hμ
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hρi.2
  have hmem : ∀ᵐ p ∂μ, p ∈ R :=
    (ae_restrict_mem hR.measurableSet).filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  have htm : Measurable fun p => gramTrace (A p) (e p) (v p) := by
    simp only [gramTrace]
    exact hRc.measurable.div hgc.measurable
  have hwm : Measurable fun p => W (A p) (v p) (e p) / √(gram (e p) (v p)) :=
    hWc.measurable.div hρc.measurable
  have hw : Integrable (fun p => W (A p) (v p) (e p) / √(gram (e p) (v p))) μ := by
    rw [hμ, integrable_withDensity_iff hρm hρlt]
    simp only [hρr, hwρ]
    exact hWc.continuousOn.integrableOn_compact hR
  have ht : Integrable (fun p => gramTrace (A p) (e p) (v p)) μ := by
    rw [hμ, integrable_withDensity_iff hρm hρlt]
    simp only [hρr]
    refine Integrable.mono'
      ((continuous_const.mul hA.norm).mul hρc |>.continuousOn.integrableOn_compact hR)
      (htm.mul hρc.measurable).aestronglyMeasurable (Filter.Eventually.of_forall htb)
  have hw2 : Integrable (fun p => (W (A p) (v p) (e p) / √(gram (e p) (v p))) ^ 2) μ :=
    Integrable.mono' (ht.const_mul L) (hwm.pow_const 2).aestronglyMeasurable
      (hmem.mono fun p hp => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hloc p hp)
  have hI : ∫ p in R, W (A p) (v p) (e p) =
      ∫ p, W (A p) (v p) (e p) / √(gram (e p) (v p)) ∂μ := by
    rw [hμ, integral_withDensity_eq_integral_toReal_smul hρm hρlt]
    simp only [hρr, smul_eq_mul, mul_comm √(gram _ _), hwρ]
  have hAr : ∫ p in R, √(gram (e p) (v p)) = μ.real univ := by
    rw [measureReal_def, hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hρ0)
        hρc.aestronglyMeasurable]
  have hT : ∫ p in R, gramTrace (A p) (e p) (v p) * √(gram (e p) (v p)) =
      ∫ p, gramTrace (A p) (e p) (v p) ∂μ := by
    rw [hμ, integral_withDensity_eq_integral_toReal_smul hρm hρlt]
    simp only [hρr, smul_eq_mul, mul_comm √(gram _ _)]
  have key := circulation_bound (μ := μ) (L := L)
    (A' := -∫ p, gramTrace (A p) (e p) (v p) ∂μ) hw hw2 ht (hmem.mono hloc) hI hAr rfl
  rw [hT]
  linarith [key.1, key.2]

/-- The area density of a parametrized surface. -/
def surfaceDensity (X : ℝ × ℝ → E) (p : ℝ × ℝ) : ℝ :=
  √(gram (fderiv ℝ X p (1, 0)) (fderiv ℝ X p (0, 1)))

/-- The area, counted with multiplicity, of the image of a parameter set. -/
def surfaceArea (X : ℝ × ℝ → E) (R : Set (ℝ × ℝ)) : ℝ := ∫ p in R, surfaceDensity X p

section Transport

variable {Y : ℝ → ℝ × ℝ → E} {G : E → E}

/-- The tangent vectors of the slices of a jointly C² family are partial derivatives of the
family, and they are jointly continuous. -/
theorem transport_slice (hY : ContDiff ℝ 2 fun q : ℝ × ℝ × ℝ => Y q.1 q.2) (w : ℝ × ℝ) :
    (∀ τ p, fderiv ℝ (Y τ) p w = fderiv ℝ (fun q : ℝ × ℝ × ℝ => Y q.1 q.2) (τ, p) (0, w)) ∧
      Continuous fun q : ℝ × ℝ × ℝ => fderiv ℝ (Y q.1) q.2 w := by
  have hZd : Differentiable ℝ fun q : ℝ × ℝ × ℝ => Y q.1 q.2 := hY.differentiable (by norm_num)
  have hs (τ : ℝ) (p : ℝ × ℝ) :
      fderiv ℝ (Y τ) p w = fderiv ℝ (fun q : ℝ × ℝ × ℝ => Y q.1 q.2) (τ, p) (0, w) := by
    have h : HasFDerivAt (Y τ) ((fderiv ℝ (fun q : ℝ × ℝ × ℝ => Y q.1 q.2) (τ, p)).comp
        (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) p :=
      (hZd (τ, p)).hasFDerivAt.comp p (hasFDerivAt_prodMk_right τ p)
    rw [h.fderiv]
    simp
  refine ⟨hs, ?_⟩
  have hc : Continuous fun q : ℝ × ℝ × ℝ => fderiv ℝ (fun q : ℝ × ℝ × ℝ => Y q.1 q.2) q (0, w) :=
    (hY.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have he : (fun q : ℝ × ℝ × ℝ => fderiv ℝ (Y q.1) q.2 w) =
      fun q : ℝ × ℝ × ℝ => fderiv ℝ (fun q : ℝ × ℝ × ℝ => Y q.1 q.2) q (0, w) :=
    funext fun q => hs q.1 q.2
  rw [he]
  exact hc

/-- The tangent vectors of a transported surface solve the variational equation. -/
theorem transport_variation (hY : ContDiff ℝ 2 fun q : ℝ × ℝ × ℝ => Y q.1 q.2)
    (hG : ContDiff ℝ 1 G) (hflow : ∀ τ p, HasDerivAt (fun r => Y r p) (-G (Y τ p)) τ)
    (w : ℝ × ℝ) (τ : ℝ) (p : ℝ × ℝ) :
    HasDerivAt (fun r => fderiv ℝ (Y r) p w) (-(fderiv ℝ G (Y τ p) (fderiv ℝ (Y τ) p w))) τ := by
  have hslice := (transport_slice hY w).1
  set Z : ℝ × ℝ × ℝ → E := fun q => Y q.1 q.2 with hZ
  have hZd : Differentiable ℝ Z := hY.differentiable (by norm_num)
  have hZ1 : ContDiff ℝ 1 (fderiv ℝ Z) := hY.fderiv_right (by norm_num)
  have hZ1d : Differentiable ℝ (fderiv ℝ Z) := hZ1.differentiable one_ne_zero
  have hGd : Differentiable ℝ G := hG.differentiable one_ne_zero
  have htime (q : ℝ × ℝ × ℝ) : fderiv ℝ Z q (1, 0) = -G (Z q) := by
    obtain ⟨r, x⟩ := q
    have h : HasDerivAt (fun s => Z (s, x)) (fderiv ℝ Z (r, x) (1, 0)) r :=
      HasFDerivAt.comp_hasDerivAt (f := fun s => (s, x)) r (hZd (r, x)).hasFDerivAt
        ((hasDerivAt_id r).prodMk (hasDerivAt_const r x))
    exact h.unique (hflow r x)
  have hD (w' q : ℝ × ℝ × ℝ) : HasFDerivAt (fun q => fderiv ℝ Z q w')
      ((ContinuousLinearMap.apply ℝ E w').comp (fderiv ℝ (fderiv ℝ Z) q)) q :=
    (ContinuousLinearMap.apply ℝ E w').hasFDerivAt.comp q (hZ1d q).hasFDerivAt
  have hsymm := hY.contDiffAt.isSymmSndFDerivAt (x := (τ, p)) (by simp)
  have h2 : HasFDerivAt (fun q => fderiv ℝ Z q (1, 0))
      (-((fderiv ℝ G (Z (τ, p))).comp (fderiv ℝ Z (τ, p)))) (τ, p) := by
    have : (fun q => fderiv ℝ Z q (1, 0)) = fun q => -G (Z q) := funext htime
    rw [this]
    exact ((hGd (Z (τ, p))).hasFDerivAt.comp (τ, p) (hZd (τ, p)).hasFDerivAt).neg
  have h4 : fderiv ℝ (fderiv ℝ Z) (τ, p) (0, w) (1, 0) =
      -(fderiv ℝ G (Z (τ, p)) (fderiv ℝ Z (τ, p) (0, w))) := by
    have := DFunLike.congr_fun ((hD (1, 0) (τ, p)).unique h2) (0, w)
    simpa using this
  have h5 : HasDerivAt (fun r => fderiv ℝ Z (r, p) (0, w))
      (fderiv ℝ (fderiv ℝ Z) (τ, p) (1, 0) (0, w)) τ := by
    have := HasFDerivAt.comp_hasDerivAt (f := fun s => (s, p)) τ (hD (0, w) (τ, p))
      (HasDerivAt.prodMk (hasDerivAt_id τ) (hasDerivAt_const τ p))
    exact this.congr_deriv (by simp)
  rw [hsymm (1, 0) (0, w), h4] at h5
  simpa only [hslice] using h5

/-- The area-decrease identity: the area of a transported surface is differentiable in time, with
derivative minus the integral of the tangent-plane trace of `DG` against the area density. -/
theorem transport_area_deriv (hY : ContDiff ℝ 2 fun q : ℝ × ℝ × ℝ => Y q.1 q.2)
    (hG : ContDiff ℝ 1 G) (hflow : ∀ τ p, HasDerivAt (fun r => Y r p) (-G (Y τ p)) τ)
    {R : Set (ℝ × ℝ)} (hR : IsCompact R) (τ : ℝ) :
    HasDerivAt (fun r => surfaceArea (Y r) R)
      (-∫ p in R, gramTrace (fderiv ℝ G (Y τ p)) (fderiv ℝ (Y τ) p (1, 0))
        (fderiv ℝ (Y τ) p (0, 1)) * surfaceDensity (Y τ) p) τ := by
  have hc₁ := (transport_slice hY (1, 0)).2
  have hc₂ := (transport_slice hY (0, 1)).2
  have hAc : Continuous fun q : ℝ × ℝ × ℝ => fderiv ℝ G (Y q.1 q.2) :=
    (hG.continuous_fderiv one_ne_zero).comp hY.continuous
  have hgc : Continuous fun q : ℝ × ℝ × ℝ =>
      gram (fderiv ℝ (Y q.1) q.2 (1, 0)) (fderiv ℝ (Y q.1) q.2 (0, 1)) := by
    simp only [gram]
    fun_prop
  have hρc : Continuous fun q : ℝ × ℝ × ℝ => surfaceDensity (Y q.1) q.2 := hgc.sqrt
  have hRc : Continuous fun q : ℝ × ℝ × ℝ => gramRate (fderiv ℝ G (Y q.1 q.2))
      (fderiv ℝ (Y q.1) q.2 (1, 0)) (fderiv ℝ (Y q.1) q.2 (0, 1)) := by
    simp only [gramRate]
    fun_prop
  have hB : Continuous fun q : ℝ × ℝ × ℝ =>
      2 * ‖fderiv ℝ G (Y q.1 q.2)‖ * surfaceDensity (Y q.1) q.2 :=
    (continuous_const.mul hAc.norm).mul hρc
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := τ - 1) (b := τ + 1)).prod hR
    |>.exists_bound_of_continuousOn hB.continuousOn
  have hsl (r : ℝ) : Continuous fun p : ℝ × ℝ => ((r, p) : ℝ × ℝ × ℝ) :=
    Continuous.prodMk_right r
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict R)
    (F := fun r p => surfaceDensity (Y r) p)
    (F' := fun r p => -(gramRate (fderiv ℝ G (Y r p)) (fderiv ℝ (Y r) p (1, 0))
      (fderiv ℝ (Y r) p (0, 1)) / surfaceDensity (Y r) p))
    (x₀ := τ) (s := Ioo (τ - 1) (τ + 1)) (bound := fun _ => C)
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Filter.Eventually.of_forall fun r => (hρc.comp (hsl r)).aestronglyMeasurable)
    ((hρc.comp (hsl τ)).continuousOn.integrableOn_compact hR)
    (((hRc.comp (hsl τ)).measurable.div (hρc.comp (hsl τ)).measurable).neg.aestronglyMeasurable)
    (ae_restrict_of_forall_mem hR.measurableSet fun p hp r hr => by
      rw [norm_neg, Real.norm_eq_abs]
      refine ((gram_density_rate _ _ _).2).trans ((le_abs_self _).trans ?_)
      exact hC (r, p) ⟨⟨hr.1.le, hr.2.le⟩, hp⟩)
    (integrableOn_const hR.measure_lt_top.ne)
    (Filter.Eventually.of_forall fun p r _ =>
      gram_sqrt_deriv (A := fun r => fderiv ℝ G (Y r p))
        (hAc.comp (Continuous.prodMk_left p))
        (fun r => transport_variation hY hG hflow (1, 0) r p)
        (fun r => transport_variation hY hG hflow (0, 1) r p) r)
  refine key.2.congr_deriv ?_
  rw [← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [surfaceDensity, (gram_density_rate _ _ _).1]

/-- The circulation inequality I² ≤ −L·A·A′ for a transported surface, where `I` is the integral
of the skew part of `DG` over the surface. The inequality W² ≤ L·T is only needed at the points
of the surface. -/
theorem transport_circulation_bound (hY : ContDiff ℝ 2 fun q : ℝ × ℝ × ℝ => Y q.1 q.2)
    (hG : ContDiff ℝ 1 G) (hflow : ∀ τ p, HasDerivAt (fun r => Y r p) (-G (Y τ p)) τ) {L : ℝ}
    {R : Set (ℝ × ℝ)} (hR : IsCompact R) (τ : ℝ)
    (hskew : ∀ p ∈ R, ∀ e v : E, ‖e‖ = 1 → ‖v‖ = 1 → ⟪e, v⟫ = 0 →
      W (fderiv ℝ G (Y τ p)) e v ^ 2 ≤ L * T (fderiv ℝ G (Y τ p)) e v) :
    (∫ p in R, W (fderiv ℝ G (Y τ p)) (fderiv ℝ (Y τ) p (0, 1)) (fderiv ℝ (Y τ) p (1, 0))) ^ 2 ≤
      -L * surfaceArea (Y τ) R * deriv (fun r => surfaceArea (Y r) R) τ := by
  rw [(transport_area_deriv hY hG hflow hR τ).deriv]
  have hsl : Continuous fun p : ℝ × ℝ => ((τ, p) : ℝ × ℝ × ℝ) := Continuous.prodMk_right τ
  have h := surface_circulation_bound (L := L) (R := R)
    ((transport_slice hY (1, 0)).2.comp hsl) ((transport_slice hY (0, 1)).2.comp hsl)
    (((hG.continuous_fderiv one_ne_zero).comp hY.continuous).comp hsl) hR hskew
  simp only [surfaceArea, surfaceDensity]
  simp only [Function.comp_def] at h
  linarith

end Transport

end Clipping
