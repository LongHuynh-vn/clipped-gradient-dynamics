module

public import Clipping.Field
public import Clipping.StokesMollify
public import Clipping.StokesOrbit
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Convex.Integral

@[expose] public section
noncomputable section
namespace Clipping
open scoped RealInnerProductSpace NNReal ContDiff
open MeasureTheory Set Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A substitute for integration by parts: the pairing of a periodic Lipschitz function `h` with
the derivative of a periodic C¹ function `w` is at most the Lipschitz constant of `h` times the
supremum of `‖w‖` times the period. -/
theorem periodic_pairing_bound {h w w' : ℝ → E} {M δ P : ℝ} (hP : 0 ≤ P) (hM : 0 ≤ M)
    (hh : ∀ s t, ‖h s - h t‖ ≤ M * |s - t|) (hhP : ∀ t, h (t + P) = h t)
    (hw : ∀ t, HasDerivAt w (w' t) t) (hw' : Continuous w') (hwP : ∀ t, w (t + P) = w t)
    (hδ : ∀ t, ‖w t‖ ≤ δ) : |∫ t in 0..P, ⟪h t, w' t⟫| ≤ M * δ * P := by
  have hhc : Continuous h :=
    (LipschitzWith.of_dist_le_mul (K := M.toNNReal) fun s t => by
      rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal M hM]
      exact hh s t).continuous
  have hwc : Continuous w := continuous_iff_continuousAt.mpr fun t => (hw t).continuousAt
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ 0)
  obtain ⟨H, hH⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := P)).exists_bound_of_continuousOn
    hhc.continuousOn
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := P + 1)).exists_bound_of_continuousOn
    hw'.continuousOn
  -- The translated pairing and its derivative at zero.
  have hd : HasDerivAt (fun η => ∫ t in 0..P, ⟪h t, w (t + η)⟫) (∫ t in 0..P, ⟪h t, w' t⟫) 0 := by
    have key := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (a := 0) (b := P) (F := fun η t => ⟪h t, w (t + η)⟫)
      (F' := fun η t => ⟪h t, w' (t + η)⟫) (x₀ := 0) (bound := fun _ => H * C)
      (Metric.ball_mem_nhds 0 one_pos)
      (Filter.Eventually.of_forall fun η =>
        (hhc.inner (hwc.comp (continuous_id.add continuous_const))).aestronglyMeasurable)
      ((hhc.inner (hwc.comp (continuous_id.add continuous_const))).intervalIntegrable _ _)
      ((hhc.inner (hw'.comp (continuous_id.add continuous_const))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t ht η hη => ?_) intervalIntegrable_const
      (Filter.Eventually.of_forall fun t _ η _ => ?_)).2
    · simpa using key
    · rw [uIoc_of_le hP] at ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hη
      have h1 := hH t ⟨ht.1.le, ht.2⟩
      have h2 := hC (t + η) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1))
    · have := (hasDerivAt_const η (h t)).inner ℝ ((hw (t + η)).comp_const_add t η)
      simpa using this
  -- Moving the translation to the other factor, by periodicity.
  have hshift (η : ℝ) :
      ∫ t in 0..P, ⟪h t, w (t + η)⟫ = ∫ t in 0..P, ⟪h (t - η), w t⟫ := by
    have hper : Function.Periodic (fun u => ⟪h (u - η), w u⟫) P := fun u => by
      simp only [hwP u, show u + P - η = u - η + P by ring, hhP]
    have e := intervalIntegral.integral_comp_add_right (a := 0) (b := P)
      (fun u => ⟪h (u - η), w u⟫) η
    simp only [add_sub_cancel_right] at e
    rw [e, zero_add, add_comm P η, hper.intervalIntegral_add_eq η 0, zero_add]
  have hlip (η : ℝ) : ‖(∫ t in 0..P, ⟪h t, w (t + η)⟫) - ∫ t in 0..P, ⟪h t, w (t + 0)⟫‖ ≤
      M * δ * P * ‖η - 0‖ := by
    have hci (η : ℝ) : IntervalIntegrable (fun t => ⟪h (t - η), w t⟫) volume 0 P :=
      ((hhc.comp (continuous_id.sub continuous_const)).inner hwc).intervalIntegrable _ _
    rw [hshift η, hshift 0, ← intervalIntegral.integral_sub (hci η) (hci 0)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M * |η| * δ)
      fun t _ => ?_).trans_eq ?_
    · rw [← inner_sub_left]
      refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ (hδ t) (norm_nonneg _) (by positivity))
      simpa using hh (t - η) (t - 0)
    · rw [sub_zero, sub_zero, abs_of_nonneg hP, Real.norm_eq_abs]
      ring
  have := hd.le_of_lip' (by positivity) (Filter.Eventually.of_forall hlip)
  simpa [Real.norm_eq_abs] using this

/-- Smoothing of a periodic C¹ curve by a moving average: the average over a window of length
`h` is C², has the same period, is within `V·h` of the curve, has speed at most `V`, where `V`
bounds the speed of the curve, and stays in every closed convex set that contains the curve. -/
theorem periodic_smoothing [CompleteSpace E] {γ γ' : ℝ → E} {P V h : ℝ}
    (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : Continuous γ') (hper : ∀ t, γ (t + P) = γ t)
    (hV : ∀ t, ‖γ' t‖ ≤ V) (hh : 0 < h) :
    ∃ c : ℝ → E, ContDiff ℝ 2 c ∧ (∀ t, c (t + P) = c t) ∧ (∀ t, ‖c t - γ t‖ ≤ V * h) ∧
      (∀ t, ‖deriv c t‖ ≤ V) ∧
      ∀ s : Set E, Convex ℝ s → IsClosed s → (∀ t, γ t ∈ s) → ∀ t, c t ∈ s := by
  have hγc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  have hγd : deriv γ = γ' := funext fun t => (hγ t).deriv
  have hγ1 : ContDiff ℝ 1 γ :=
    contDiff_one_iff_deriv.mpr ⟨fun t => (hγ t).differentiableAt, hγd ▸ hγ'⟩
  have hlip (a b : ℝ) : ‖γ b - γ a‖ ≤ V * ‖b - a‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := γ) (f' := γ') (s := univ)
      (fun x _ => (hγ x).hasDerivWithinAt) (fun x _ => hV x) convex_univ (mem_univ a) (mem_univ b)
  have hΓd (t : ℝ) : HasDerivAt (fun r => ∫ u in 0..r, γ u) (γ t) t :=
    intervalIntegral.integral_hasDerivAt_right (hγc.intervalIntegrable _ _)
      (hγc.stronglyMeasurableAtFilter _ _) hγc.continuousAt
  have hΓ2 : ContDiff ℝ 2 fun r => ∫ u in 0..r, γ u := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv,
      funext fun t => (hΓd t).deriv]
    exact ⟨fun t => (hΓd t).differentiableAt, by simp, hγ1⟩
  have hc (t : ℝ) : (∫ u in 0..t + h, γ u) - ∫ u in 0..t, γ u = ∫ u in t..t + h, γ u :=
    intervalIntegral.integral_interval_sub_left (hγc.intervalIntegrable _ _)
      (hγc.intervalIntegrable _ _)
  refine ⟨fun t => h⁻¹ • ((∫ u in 0..t + h, γ u) - ∫ u in 0..t, γ u), ?_, fun t => ?_,
    fun t => ?_, fun t => ?_, fun s hs hsc hγs t => ?_⟩
  · exact ((hΓ2.comp (contDiff_id.add contDiff_const)).sub hΓ2).const_smul _
  · have e := intervalIntegral.integral_comp_add_right (a := t) (b := t + h) γ P
    simp only [hper] at e
    beta_reduce
    rw [hc, hc, e, show t + P + h = t + h + P by ring]
  · have e : h⁻¹ • ((∫ u in 0..t + h, γ u) - ∫ u in 0..t, γ u) - γ t =
        h⁻¹ • ∫ u in t..t + h, (γ u - γ t) := by
      rw [intervalIntegral.integral_sub (hγc.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, hc, smul_sub, add_sub_cancel_left, inv_smul_smul₀ hh.ne']
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := t + h)
      (f := fun u => γ u - γ t) (C := V * h) fun u hu => by
        rw [uIoc_of_le (by linarith)] at hu
        refine (hlip t u).trans (mul_le_mul_of_nonneg_left ?_ ((norm_nonneg _).trans (hV 0)))
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [add_sub_cancel_left, abs_of_pos hh] at hb
    rw [e, norm_smul, norm_inv, Real.norm_of_nonneg hh.le, inv_mul_le_iff₀ hh]
    linarith
  · have hd : HasDerivAt (fun t => h⁻¹ • ((∫ u in 0..t + h, γ u) - ∫ u in 0..t, γ u))
        (h⁻¹ • (γ (t + h) - γ t)) t :=
      (((hΓd (t + h)).comp_add_const t h).sub (hΓd t)).const_smul _
    rw [hd.deriv, norm_smul, norm_inv, Real.norm_of_nonneg hh.le, inv_mul_le_iff₀ hh]
    have := hlip t (t + h)
    rw [add_sub_cancel_left, Real.norm_of_nonneg hh.le] at this
    linarith
  · have hav : h⁻¹ • ((∫ u in 0..t + h, γ u) - ∫ u in 0..t, γ u) =
        ⨍ u in Ioc t (t + h), γ u := by
      rw [hc, setAverage_eq, Real.volume_real_Ioc_of_le (by linarith), add_sub_cancel_left,
        intervalIntegral.integral_of_le (by linarith)]
    beta_reduce
    rw [hav]
    refine hs.set_average_mem hsc ?_ ?_ (Filter.Eventually.of_forall hγs) hγc.integrableOn_Ioc
    · rw [Real.volume_Ioc, add_sub_cancel_left]
      simpa using hh
    · rw [Real.volume_Ioc]
      exact ENNReal.ofReal_ne_top

/-- Forward invariance of a ball: if `F` points strictly outward on the sphere of radius `r`,
then a solution of y' = −F(y) that starts in the closed ball of radius `r` stays in it. -/
theorem orbit_ball_invariant {F : E → E} {y : ℝ → E} {r : ℝ}
    (hin : ∀ x, ‖x‖ = r → 0 < ⟪x, F x⟫) (hy : ∀ t, HasDerivAt y (-F (y t)) t)
    (h0 : ‖y 0‖ ≤ r) {τ : ℝ} (hτ : 0 ≤ τ) : ‖y τ‖ ≤ r := by
  have hr : 0 ≤ r := (norm_nonneg _).trans h0
  have hd (t : ℝ) : HasDerivAt (fun t => ‖y t‖ ^ 2) (2 * ⟪y t, -F (y t)⟫) t := (hy t).norm_sq
  have key := image_le_of_deriv_right_lt_deriv_boundary' (f := fun t => ‖y t‖ ^ 2)
    (f' := fun t => 2 * ⟪y t, -F (y t)⟫) (a := 0) (b := τ) (B := fun _ => r ^ 2)
    (B' := fun _ => 0) (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).hasDerivWithinAt) (pow_le_pow_left₀ (norm_nonneg _) h0 2)
    continuousOn_const (fun t _ => hasDerivWithinAt_const _ _ _) (fun t _ ht => by
      have hn : ‖y t‖ = r := (sq_eq_sq₀ (norm_nonneg _) hr).mp ht
      rw [inner_neg_right]
      linarith [hin _ hn])
  exact (sq_le_sq₀ (norm_nonneg _) hr).mp (key ⟨hτ, le_rfl⟩)

/-- Stability of the boundary circulation. Let `γ` be a periodic solution of γ' = −G(γ) for a
`k`-Lipschitz field `G` with speed at most `V`, let `F` be a C¹ `k`-Lipschitz field within `ε`
of `G`, and let `c` be a closed C² curve within `δ` of `γ` with speed at most `V`. If the cone
over `c` is carried by a jointly C² family `Y` solving ∂Y/∂τ = −F(Y), then for times in
`[0, S]` the circulation of `F` along the transported outer edge differs from the circulation
of `G` along `γ` by an explicit multiple of `ε` and `δ`. -/
theorem transport_circulation_close {G F : E → E} {k : ℝ≥0} {P S V ε δ : ℝ} {γ c : ℝ → E}
    {x₀ : E} {Y : ℝ → ℝ × ℝ → E} (hG : LipschitzWith k G) (hP : 0 ≤ P)
    (hγ : ∀ t, HasDerivAt γ (-G (γ t)) t) (hper : ∀ t, γ (t + P) = γ t)
    (hVγ : ∀ t, ‖G (γ t)‖ ≤ V) (hF : ContDiff ℝ 1 F) (hFk : LipschitzWith k F)
    (hFG : ∀ x, ‖F x - G x‖ ≤ ε) (hc : ContDiff ℝ 2 c) (hcP : ∀ t, c (t + P) = c t)
    (hcγ : ∀ t, ‖c t - γ t‖ ≤ δ) (hVc : ∀ t, ‖deriv c t‖ ≤ V)
    (hY : ContDiff ℝ 2 fun q : ℝ × ℝ × ℝ => Y q.1 q.2)
    (hflow : ∀ τ p, HasDerivAt (fun r => Y r p) (-F (Y τ p)) τ)
    (hcone : ∀ p, Y 0 p = coneMap x₀ c p) {τ : ℝ} (hτ : τ ∈ Icc 0 S) :
    |(∫ s in 0..P, ⟪F (Y τ (1, s)), fderiv ℝ (Y τ) (1, s) (0, 1)⟫) -
        ∫ s in 0..P, ⟪G (γ s), deriv γ s⟫| ≤
      P * ((ε + k * ((δ + ε * S) * Real.exp (k * S))) * (V * Real.exp (k * S)) +
        k * V * ((δ + ε * S) * Real.exp (k * S))) := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hFG x₀)
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hcγ 0)
  have hV0 : 0 ≤ V := (norm_nonneg _).trans (hVγ 0)
  have hS0 : 0 ≤ S := hτ.1.trans hτ.2
  set e := Real.exp (k * S) with he
  set d := (δ + ε * S) * e with hd
  have he0 : 0 < e := Real.exp_pos _
  have he1 : Real.exp (k * τ) ≤ e :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.2 k.coe_nonneg)
  have hd0 : 0 ≤ d := by positivity
  have hγc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  have hγτ : Continuous fun s => γ (s + τ) := hγc.comp (continuous_id.add continuous_const)
  have hGc : Continuous G := hG.continuous
  have hγlip (a b : ℝ) : ‖γ b - γ a‖ ≤ V * ‖b - a‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := γ) (f' := fun t => -G (γ t))
      (s := univ) (fun x _ => (hγ x).hasDerivWithinAt) (fun x _ => by rw [norm_neg]; exact hVγ x)
      convex_univ (mem_univ a) (mem_univ b)
  -- The transported outer edge and its velocity.
  have hX : ContDiff ℝ 2 (Y τ) := hY.comp (contDiff_const.prodMk contDiff_id)
  have hXd : Differentiable ℝ (Y τ) := hX.differentiable (by norm_num)
  have hz (s : ℝ) : HasDerivAt (fun r => Y τ (1, r)) (fderiv ℝ (Y τ) (1, s) (0, 1)) s :=
    HasFDerivAt.comp_hasDerivAt (f := fun r => ((1 : ℝ), r)) s (hXd (1, s)).hasFDerivAt
      (HasDerivAt.prodMk (hasDerivAt_const s 1) (hasDerivAt_id s))
  have hzc : Continuous fun s => fderiv ℝ (Y τ) (1, s) (0, 1) :=
    (transport_slice hY (0, 1)).2.comp (by fun_prop : Continuous fun s : ℝ => (τ, ((1 : ℝ), s)))
  have hYc : Continuous fun s => Y τ (1, s) :=
    hX.continuous.comp (by fun_prop : Continuous fun s : ℝ => ((1 : ℝ), s))
  -- An explicit form of the Gronwall bound.
  have hgb (δ' ε' x : ℝ) (hε' : 0 ≤ ε') :
      gronwallBound δ' k ε' x ≤ (δ' + ε' * x) * Real.exp (k * x) := by
    by_cases hk : (k : ℝ) = 0
    · rw [hk, gronwallBound_K0]
      simp
    · rw [gronwallBound_of_K_ne_0 hk]
      have hk0 : 0 < (k : ℝ) := lt_of_le_of_ne k.coe_nonneg (Ne.symm hk)
      have h2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(k * x)))
        (Real.exp_pos (k * x)).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
      have h3 : ε' / k * (Real.exp (k * x) - 1) ≤ ε' * x * Real.exp (k * x) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hk0]
        nlinarith [mul_le_mul_of_nonneg_left h2 hε']
      beta_reduce
      linarith
  -- The transported edge stays close to the shifted orbit.
  have hclose (s : ℝ) : ‖Y τ (1, s) - γ (s + τ)‖ ≤ d := by
    have key := dist_le_of_approx_trajectories_ODE (v := fun _ x => -F x) (K := k)
      (f := fun r => Y r (1, s)) (f' := fun r => -F (Y r (1, s))) (g := fun r => γ (s + r))
      (g' := fun r => -G (γ (s + r))) (εf := 0) (εg := ε) (δ := δ) (a := 0) (b := S)
      (fun _ => hFk.neg)
      (continuous_iff_continuousAt.mpr fun r => (hflow r (1, s)).continuousAt).continuousOn
      (fun r _ => (hflow r (1, s)).hasDerivWithinAt) (fun r _ => by simp)
      (hγc.comp (continuous_const.add continuous_id)).continuousOn
      (fun r _ => ((hγ (s + r)).comp_const_add s r).hasDerivWithinAt)
      (fun r _ => by
        rw [dist_neg_neg, dist_comm, dist_eq_norm]
        exact hFG _)
      (by simpa [hcone, coneMap, dist_eq_norm] using hcγ s) τ hτ
    rw [dist_eq_norm, zero_add, sub_zero] at key
    refine (key.trans (hgb δ ε τ hε0)).trans ?_
    exact mul_le_mul (by linarith [mul_le_mul_of_nonneg_left hτ.2 hε0]) he1 (Real.exp_pos _).le
      (by positivity)
  -- The velocity of the transported edge grows at most exponentially.
  have hspeed (s : ℝ) : ‖fderiv ℝ (Y τ) (1, s) (0, 1)‖ ≤ V * e := by
    have hv := transport_variation hY hF hflow (0, 1)
    have key := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := fun r => fderiv ℝ (Y r) (1, s) (0, 1))
      (f' := fun r => -(fderiv ℝ F (Y r (1, s)) (fderiv ℝ (Y r) (1, s) (0, 1))))
      (δ := V) (K := k) (ε := 0) (a := 0) (b := S)
      (continuous_iff_continuousAt.mpr fun r => (hv r (1, s)).continuousAt).continuousOn
      (fun r _ => (hv r (1, s)).hasDerivWithinAt)
      (by
        have h0 : Y 0 = coneMap x₀ c := funext hcone
        rw [h0, ((cone_contDiff hc x₀).2 (1, s)).2, one_smul]
        exact hVc s)
      (fun r _ => by
        rw [norm_neg, add_zero]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hFk) (norm_nonneg _))) τ hτ
    rw [gronwallBound_ε0, sub_zero] at key
    exact key.trans (mul_le_mul_of_nonneg_left he1 hV0)
  have hYP (s : ℝ) : Y τ (1, s + P) = Y τ (1, s) :=
    orbit_unique hF.neg (fun r => hflow r (1, s + P)) (fun r => hflow r (1, s)) (t₀ := 0)
      (by simp [hcone, coneMap, hcP]) τ
  -- The circulation along the orbit, written along the shifted orbit.
  have hI : ∫ s in 0..P, ⟪G (γ s), deriv γ s⟫ =
      ∫ s in 0..P, ⟪G (γ (s + τ)), -G (γ (s + τ))⟫ := by
    have hper' : Function.Periodic (fun s => ⟪G (γ s), -G (γ s)⟫) P := fun s => by
      simp only [hper s]
    simp only [(hγ _).deriv]
    rw [intervalIntegral.integral_comp_add_right (fun s => ⟪G (γ s), -G (γ s)⟫) τ, zero_add,
      add_comm P τ, hper'.intervalIntegral_add_eq τ 0, zero_add]
  -- Splitting the difference of the circulations.
  have hc1 : Continuous fun s => ⟪F (Y τ (1, s)), fderiv ℝ (Y τ) (1, s) (0, 1)⟫ :=
    (hF.continuous.comp hYc).inner hzc
  have hc2 : Continuous fun s => ⟪G (γ (s + τ)), -G (γ (s + τ))⟫ :=
    (hGc.comp hγτ).inner (hGc.comp hγτ).neg
  have hA : Continuous fun s =>
      ⟪F (Y τ (1, s)) - G (γ (s + τ)), fderiv ℝ (Y τ) (1, s) (0, 1)⟫ :=
    ((hF.continuous.comp hYc).sub (hGc.comp hγτ)).inner hzc
  have hB : Continuous fun s =>
      ⟪G (γ (s + τ)), fderiv ℝ (Y τ) (1, s) (0, 1) - -G (γ (s + τ))⟫ :=
    (hGc.comp hγτ).inner (hzc.sub (hGc.comp hγτ).neg)
  have hsplit : (∫ s in 0..P, ⟪F (Y τ (1, s)), fderiv ℝ (Y τ) (1, s) (0, 1)⟫) -
      ∫ s in 0..P, ⟪G (γ s), deriv γ s⟫ =
      (∫ s in 0..P, ⟪F (Y τ (1, s)) - G (γ (s + τ)), fderiv ℝ (Y τ) (1, s) (0, 1)⟫) +
        ∫ s in 0..P, ⟪G (γ (s + τ)), fderiv ℝ (Y τ) (1, s) (0, 1) - -G (γ (s + τ))⟫ := by
    rw [hI, ← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _)
      (hc2.intervalIntegrable _ _), ← intervalIntegral.integral_add (hA.intervalIntegrable _ _)
      (hB.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [inner_sub_left, inner_sub_right]
    ring
  have hAb : |∫ s in 0..P, ⟪F (Y τ (1, s)) - G (γ (s + τ)), fderiv ℝ (Y τ) (1, s) (0, 1)⟫| ≤
      (ε + k * d) * (V * e) * P := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := P)
      (f := fun s => ⟪F (Y τ (1, s)) - G (γ (s + τ)), fderiv ℝ (Y τ) (1, s) (0, 1)⟫)
      (C := (ε + k * d) * (V * e)) fun s _ => by
        refine (norm_inner_le_norm _ _).trans
          (mul_le_mul ?_ (hspeed s) (norm_nonneg _) (by positivity))
        have h1 := hG.dist_le_mul (Y τ (1, s)) (γ (s + τ))
        rw [dist_eq_norm, dist_eq_norm] at h1
        calc ‖F (Y τ (1, s)) - G (γ (s + τ))‖
            ≤ ‖F (Y τ (1, s)) - G (Y τ (1, s))‖ + ‖G (Y τ (1, s)) - G (γ (s + τ))‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ ε + k * d := add_le_add (hFG _)
              (h1.trans (mul_le_mul_of_nonneg_left (hclose s) k.coe_nonneg))
    rwa [sub_zero, abs_of_nonneg hP, Real.norm_eq_abs] at h
  have hBb := periodic_pairing_bound (h := fun s => G (γ (s + τ)))
    (w := fun s => Y τ (1, s) - γ (s + τ))
    (w' := fun s => fderiv ℝ (Y τ) (1, s) (0, 1) - -G (γ (s + τ))) (M := k * V) (δ := d) hP
    (by positivity)
    (fun s t => by
      have h1 := hG.dist_le_mul (γ (s + τ)) (γ (t + τ))
      rw [dist_eq_norm, dist_eq_norm] at h1
      have h2 := hγlip (t + τ) (s + τ)
      rw [add_sub_add_right_eq_sub, Real.norm_eq_abs] at h2
      rw [mul_assoc]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 k.coe_nonneg))
    (fun t => by rw [show t + P + τ = t + τ + P by ring, hper])
    (fun t => (hz t).sub ((hγ (t + τ)).comp_add_const t τ)) (hzc.sub (hGc.comp hγτ).neg)
    (fun t => by rw [hYP, show t + P + τ = t + τ + P by ring, hper]) hclose
  rw [hsplit]
  calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
    _ ≤ (ε + k * d) * (V * e) * P + k * V * d * P := add_le_add hAb hBb
    _ = _ := by ring

/-- Theorem 1(1) by approximation, conditional on C² flows of the approximating fields: let `G`
be `k`-Lipschitz and let `s` be a closed convex set containing a periodic solution of
γ' = −G(γ). If for every `η > 0` there is a C¹ `k`-Lipschitz field within `η` of `G` which
satisfies W² ≤ L·T on every plane at the points of `s` and has a jointly C² flow that maps `s`
into itself for positive times, then the solution is constant. -/
theorem periodic_const_of_approx [CompleteSpace E] {G : E → E} {k : ℝ≥0} {L P : ℝ} {γ : ℝ → E}
    {s : Set E} (hG : LipschitzWith k G) (hL : 0 ≤ L) (hs : Convex ℝ s) (hsc : IsClosed s)
    (happrox : ∀ η : ℝ, 0 < η → ∃ (F : E → E) (Φ : ℝ → E → E), ContDiff ℝ 1 F ∧
      LipschitzWith k F ∧ (∀ x, ‖F x - G x‖ ≤ η) ∧
      (∀ x ∈ s, ∀ e v : E, ‖e‖ = 1 → ‖v‖ = 1 → ⟪e, v⟫ = 0 →
        W (fderiv ℝ F x) e v ^ 2 ≤ L * T (fderiv ℝ F x) e v) ∧
      ContDiff ℝ 2 (fun q : ℝ × E => Φ q.1 q.2) ∧
      (∀ τ x, HasDerivAt (fun r => Φ r x) (-F (Φ τ x)) τ) ∧ (∀ x, Φ 0 x = x) ∧
      ∀ x ∈ s, ∀ τ, 0 ≤ τ → Φ τ x ∈ s)
    (hP : 0 < P) (hγ : ∀ t, HasDerivAt γ (-G (γ t)) t) (hper : ∀ t, γ (t + P) = γ t)
    (hγs : ∀ t, γ t ∈ s) (t : ℝ) : γ t = γ 0 := by
  have hγc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  have hGγc : Continuous fun t => G (γ t) := hG.continuous.comp hγc
  -- A bound for the speed of the orbit.
  obtain ⟨V, hV⟩ : ∃ V, ∀ t, ‖G (γ t)‖ ≤ V := by
    obtain ⟨V, hV⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := P)).exists_bound_of_continuousOn
      hGγc.continuousOn
    refine ⟨V, fun t => ?_⟩
    have hp : Function.Periodic (fun t => G (γ t)) P := fun t => by simp only [hper t]
    obtain ⟨y, hy, hty⟩ := hp.exists_mem_Ico₀ hP t
    rw [hty]
    exact hV y ⟨hy.1, hy.2.le⟩
  have hV0 : 0 ≤ V := (norm_nonneg _).trans (hV 0)
  set R : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 P with hR
  have hRc : IsCompact R := isCompact_Icc.prod isCompact_Icc
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ s in 0..P, ⟪G (γ s), deriv γ s⟫ := ⟨_, rfl⟩
  have hzero : I = 0 := by
    refine circulation_zero (B := L * (V * P * V * volume.real R) ^ 2) fun S hS => ?_
    refine le_of_forall_pos_le_add fun θ hθ => ?_
    -- The constants of the approximation.
    obtain ⟨e, he⟩ : ∃ e, e = Real.exp (k * S) := ⟨_, rfl⟩
    have he0 : 0 < e := he ▸ Real.exp_pos _
    obtain ⟨C, hC⟩ : ∃ C, C = P * ((1 + k * ((V + S) * e)) * (V * e) + k * V * ((V + S) * e)) :=
      ⟨_, rfl⟩
    have hC0 : 0 ≤ C := by
      rw [hC]
      positivity
    obtain ⟨η, hη⟩ : ∃ η, η = √(θ / (2 * S)) / (C + 1) := ⟨_, rfl⟩
    have hη0 : 0 < η := by
      rw [hη]
      exact div_pos (Real.sqrt_pos.mpr (by positivity)) (by linarith)
    have hηC : (η * C) ^ 2 ≤ θ / (2 * S) := by
      have h1 : η * C ≤ √(θ / (2 * S)) := by
        rw [hη, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith [Real.sqrt_nonneg (θ / (2 * S))]
      calc (η * C) ^ 2 ≤ √(θ / (2 * S)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = θ / (2 * S) := Real.sq_sqrt (by positivity)
    obtain ⟨F, Φ, hF, hFk, hFG, hskew, hΦ, hflow, hΦ0, hinv⟩ := happrox η hη0
    obtain ⟨c, hc, hcP, hcγ, hVc, hcs⟩ := periodic_smoothing hγ hGγc.neg hper
      (fun t => by rw [norm_neg]; exact hV t) hη0
    have hcs' : ∀ t, c t ∈ s := hcs s hs hsc hγs
    -- The cone over the smoothed orbit, transported by the flow of the approximating field.
    obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ → ℝ × ℝ → E, Y = fun τ p => Φ τ (coneMap (c 0) c p) :=
      ⟨_, rfl⟩
    have hY : ContDiff ℝ 2 fun q : ℝ × ℝ × ℝ => Y q.1 q.2 := by
      rw [hYdef]
      exact hΦ.comp (contDiff_fst.prodMk ((cone_contDiff hc (c 0)).1.comp contDiff_snd))
    have hYflow : ∀ τ p, HasDerivAt (fun r => Y r p) (-F (Y τ p)) τ := by
      rw [hYdef]
      exact fun τ p => hflow τ _
    have hcone : ∀ p, Y 0 p = coneMap (c 0) c p := by
      rw [hYdef]
      exact fun p => hΦ0 _
    have hYs : ∀ τ, 0 ≤ τ → ∀ p ∈ R, Y τ p ∈ s := by
      rw [hYdef]
      exact fun τ hτ p hp => hinv _
        (hs (hcs' 0) (hcs' p.2) (sub_nonneg.mpr hp.1.2) hp.1.1 (sub_add_cancel 1 p.1)) τ hτ
    -- The surface integral of the skew part: continuity, energy bound, closeness to `I`.
    obtain ⟨J, hJ⟩ : ∃ J : ℝ → ℝ, J = fun τ => ∫ p in R,
        W (fderiv ℝ F (Y τ p)) (fderiv ℝ (Y τ) p (0, 1)) (fderiv ℝ (Y τ) p (1, 0)) := ⟨_, rfl⟩
    have hJc : Continuous J := by
      rw [hJ]
      exact transport_circulation_continuous hY hF hRc
    have hen : ∫ τ in 0..S, J τ ^ 2 ≤ L / 2 * surfaceArea (Y 0) R ^ 2 := by
      rw [hJ]
      exact transport_energy_bound hY hF hYflow hL hRc hS.le
        fun τ hτ p hp => hskew _ (hYs τ hτ.1 p hp)
    have hclose (τ : ℝ) (hτ : τ ∈ Icc 0 S) : |J τ - I| ≤ η * C := by
      have h1 := transport_circulation_close hG hP.le hγ hper hV hF hFk hFG hc hcP hcγ hVc hY
        hYflow hcone hτ
      rw [transport_cone_circulation hF hP.le (by simpa using hcP 0) hY hYflow hcone τ,
        ← he, ← hI] at h1
      rw [hJ]
      refine h1.trans_eq ?_
      rw [hC]
      ring
    -- The initial area is bounded independently of the approximation.
    have harea : surfaceArea (Y 0) R ^ 2 ≤ (V * P * V * volume.real R) ^ 2 := by
      have hY0 : Y 0 = coneMap (c 0) c := funext hcone
      have hcl (a b : ℝ) : ‖c b - c a‖ ≤ V * ‖b - a‖ :=
        Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := c) (f' := deriv c) (s := univ)
          (fun x _ => ((hc.differentiable (by norm_num)) x).hasDerivAt.hasDerivWithinAt)
          (fun x _ => hVc x) convex_univ (mem_univ a) (mem_univ b)
      have hb : ‖∫ p in R, surfaceDensity (Y 0) p‖ ≤ V * P * V * volume.real R :=
        norm_setIntegral_le_of_norm_le_const hRc.measure_lt_top fun p hp => by
          rw [hY0, surfaceDensity, ((cone_contDiff hc (c 0)).2 p).1,
            ((cone_contDiff hc (c 0)).2 p).2, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          have h1 : ‖c p.2 - c 0‖ ≤ V * P := by
            refine (hcl 0 p.2).trans (mul_le_mul_of_nonneg_left ?_ hV0)
            rw [sub_zero, Real.norm_of_nonneg hp.2.1]
            exact hp.2.2
          have h2 : ‖p.1 • deriv c p.2‖ ≤ V := by
            rw [norm_smul, Real.norm_of_nonneg hp.1.1]
            exact (mul_le_mul hp.1.2 (hVc p.2) (norm_nonneg _) zero_le_one).trans_eq (one_mul V)
          have h3 : gram (c p.2 - c 0) (p.1 • deriv c p.2) ≤ (V * P * V) ^ 2 := by
            have h4 : gram (c p.2 - c 0) (p.1 • deriv c p.2) ≤
                ‖c p.2 - c 0‖ ^ 2 * ‖p.1 • deriv c p.2‖ ^ 2 := by
              simp only [gram, real_inner_self_eq_norm_sq]
              nlinarith [sq_nonneg ⟪c p.2 - c 0, p.1 • deriv c p.2⟫]
            calc _ ≤ ‖c p.2 - c 0‖ ^ 2 * ‖p.1 • deriv c p.2‖ ^ 2 := h4
              _ ≤ (V * P) ^ 2 * V ^ 2 := by gcongr
              _ = _ := by ring
          exact Real.sqrt_le_iff.mpr ⟨by positivity, h3⟩
      rw [Real.norm_eq_abs] at hb
      change |surfaceArea (Y 0) R| ≤ _ at hb
      exact sq_le_sq' (by linarith [(abs_le.mp hb).1]) (abs_le.mp hb).2
    -- Comparison of the circulations and integration in time.
    have hpt (τ : ℝ) (hτ : τ ∈ Icc 0 S) : I ^ 2 ≤ 2 * J τ ^ 2 + 2 * (η * C) ^ 2 := by
      have h := abs_le.mp (hclose τ hτ)
      nlinarith [sq_nonneg (J τ + (J τ - I)), mul_nonneg (sub_nonneg.mpr h.2)
        (by linarith [h.1] : (0 : ℝ) ≤ η * C + (J τ - I))]
    have hJ2 : IntervalIntegrable (fun τ => 2 * J τ ^ 2) volume 0 S :=
      ((hJc.pow 2).const_mul 2).intervalIntegrable _ _
    have hint := intervalIntegral.integral_mono_on (f := fun _ => I ^ 2)
      (g := fun τ => 2 * J τ ^ 2 + 2 * (η * C) ^ 2) hS.le intervalIntegrable_const
      (hJ2.add intervalIntegrable_const) hpt
    rw [intervalIntegral.integral_add hJ2 intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul, sub_zero] at hint
    have h3 : S * (2 * (η * C) ^ 2) ≤ θ := by
      calc S * (2 * (η * C) ^ 2) ≤ S * (2 * (θ / (2 * S))) := by gcongr
        _ = θ := by field_simp
    linarith [mul_le_mul_of_nonneg_left harea hL]
  exact orbit_const hG.continuous hP hγ hper (hI ▸ hzero) t

section Finite

variable [FiniteDimensional ℝ E]

/-- Theorem 1(1) for a Lipschitz field, conditional on C² flows of smooth fields: let `G` be
`k`-Lipschitz on a finite-dimensional space with W² ≤ L·T for `DG` on every plane at almost
every point. If every smooth `k`-Lipschitz field has a jointly C² flow, then every periodic
solution of γ' = −G(γ) is constant. -/
theorem periodic_const_of_smooth_flows [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {G : E → E} {k : ℝ≥0} {L P : ℝ} {γ : ℝ → E} (hG : LipschitzWith k G)
    (hL : 0 ≤ L)
    (hskew : ∀ᵐ x ∂μ, ∀ e v : E, ‖e‖ = 1 → ‖v‖ = 1 → ⟪e, v⟫ = 0 →
      W (fderiv ℝ G x) e v ^ 2 ≤ L * T (fderiv ℝ G x) e v)
    (hflows : ∀ F : E → E, ContDiff ℝ ∞ F → LipschitzWith k F → ∃ Φ : ℝ → E → E,
      ContDiff ℝ 2 (fun q : ℝ × E => Φ q.1 q.2) ∧
      (∀ τ x, HasDerivAt (fun r => Φ r x) (-F (Φ τ x)) τ) ∧ ∀ x, Φ 0 x = x)
    (hP : 0 < P) (hγ : ∀ t, HasDerivAt γ (-G (γ t)) t) (hper : ∀ t, γ (t + P) = γ t) (t : ℝ) :
    γ t = γ 0 := by
  refine periodic_const_of_approx hG hL convex_univ isClosed_univ (fun η hη => ?_) hP hγ hper
    (fun t => mem_univ _) t
  obtain ⟨φ, hφs, hφc, hφ0, hφ1, hsupp⟩ := mollify_weight μ (ε := η / (k + 1)) (by positivity)
  have hφ : Continuous φ := hφs.continuous
  have hF : ContDiff ℝ ∞ (mollify μ φ G) := mollify_contDiff μ hG.continuous hφs hφc
  have hFk := mollify_lipschitz μ hG hφ hφc hφ0 hφ1
  obtain ⟨Φ, hΦ, hflow, hΦ0⟩ := hflows _ hF hFk
  refine ⟨mollify μ φ G, Φ, hF.of_le (by simp), hFk, fun x => ?_, fun x _ e v he hv ho =>
    mollify_skew μ hG hφ hφc hφ0 hφ1 (s := univ) (hskew.mono fun y hy _ => hy)
      (fun _ _ => mem_univ _) he hv ho, hΦ, hflow, hΦ0, fun _ _ _ _ => mem_univ _⟩
  refine (mollify_dist μ hG hφ hφc hφ0 hφ1 hsupp x).trans ?_
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [k.coe_nonneg]

/-- Theorem 1(1) on an invariant ball, conditional on C² flows of smooth fields: let `G` be
`k`-Lipschitz on a finite-dimensional space, pointing strictly outward on the sphere of radius
`r`, with W² ≤ L·T for `DG` on every plane at almost every point of the ball of radius `R > r`.
If every smooth `k`-Lipschitz field has a jointly C² flow, then every periodic solution of
γ' = −G(γ) inside the closed ball of radius `r` is constant. -/
theorem periodic_ball_const_of_smooth_flows [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {G : E → E} {k : ℝ≥0} {L P r R : ℝ} {γ : ℝ → E}
    (hG : LipschitzWith k G) (hL : 0 ≤ L) (hrR : r < R)
    (hskew : ∀ᵐ x ∂μ, ‖x‖ < R → ∀ e v : E, ‖e‖ = 1 → ‖v‖ = 1 → ⟪e, v⟫ = 0 →
      W (fderiv ℝ G x) e v ^ 2 ≤ L * T (fderiv ℝ G x) e v)
    (hin : ∀ x, ‖x‖ = r → 0 < ⟪x, G x⟫)
    (hflows : ∀ F : E → E, ContDiff ℝ ∞ F → LipschitzWith k F → ∃ Φ : ℝ → E → E,
      ContDiff ℝ 2 (fun q : ℝ × E => Φ q.1 q.2) ∧
      (∀ τ x, HasDerivAt (fun r => Φ r x) (-F (Φ τ x)) τ) ∧ ∀ x, Φ 0 x = x)
    (hP : 0 < P) (hγ : ∀ t, HasDerivAt γ (-G (γ t)) t) (hper : ∀ t, γ (t + P) = γ t)
    (hγr : ∀ t, ‖γ t‖ ≤ r) (t : ℝ) : γ t = γ 0 := by
  have hr : 0 ≤ r := (norm_nonneg _).trans (hγr 0)
  -- A uniform margin for the outward component on the sphere.
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x : E, ‖x‖ = r → δ ≤ ⟪x, G x⟫ := by
    by_cases hne : (Metric.sphere (0 : E) r).Nonempty
    · obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_sphere (0 : E) r).exists_isMinOn hne
        (f := fun x => ⟪x, G x⟫) (continuous_id.inner hG.continuous).continuousOn
      exact ⟨_, hin x₀ (mem_sphere_zero_iff_norm.mp hx₀), fun x hx =>
        hmin (mem_sphere_zero_iff_norm.mpr hx)⟩
    · exact ⟨1, one_pos, fun x hx => (hne ⟨x, mem_sphere_zero_iff_norm.mpr hx⟩).elim⟩
  refine periodic_const_of_approx (s := Metric.closedBall 0 r) hG hL (convex_closedBall 0 r)
    Metric.isClosed_closedBall (fun η hη => ?_) hP hγ hper
    (fun t => mem_closedBall_zero_iff.mpr (hγr t)) t
  -- The radius of the mollifier.
  obtain ⟨c₃, hc₃⟩ : ∃ c₃ : ℝ, c₃ = δ / (2 * ((r + 1) * (k + 1))) := ⟨_, rfl⟩
  have hc₃0 : 0 < c₃ := by
    rw [hc₃]
    positivity
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min (η / (k + 1)) (min ((R - r) / 2) c₃) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    exact lt_min (by positivity) (lt_min (by linarith) hc₃0)
  have hε1 : ε ≤ η / (k + 1) := hε ▸ min_le_left _ _
  have hε2 : ε ≤ (R - r) / 2 := hε ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hε3 : ε ≤ c₃ := hε ▸ (min_le_right _ _).trans (min_le_right _ _)
  have hkη : k * ε ≤ η := by
    have h1 : (k : ℝ) * (η / (k + 1)) ≤ η := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [k.coe_nonneg]
    exact (mul_le_mul_of_nonneg_left hε1 k.coe_nonneg).trans h1
  have hrk : r * (k * ε) < δ := by
    have h1 : c₃ * (2 * ((r + 1) * (k + 1))) = δ := by
      rw [hc₃]
      exact div_mul_cancel₀ _ (by positivity)
    have h2 : r * (k * ε) ≤ r * (k * c₃) := by gcongr
    nlinarith [mul_nonneg (mul_nonneg hr k.coe_nonneg) hc₃0.le, mul_nonneg hr hc₃0.le,
      mul_nonneg k.coe_nonneg hc₃0.le]
  obtain ⟨φ, hφs, hφc, hφ0, hφ1, hsupp⟩ := mollify_weight μ hε0
  have hφ : Continuous φ := hφs.continuous
  have hF : ContDiff ℝ ∞ (mollify μ φ G) := mollify_contDiff μ hG.continuous hφs hφc
  have hFk := mollify_lipschitz μ hG hφ hφc hφ0 hφ1
  have hFG := mollify_dist μ hG hφ hφc hφ0 hφ1 hsupp
  obtain ⟨Φ, hΦ, hflow, hΦ0⟩ := hflows _ hF hFk
  -- The mollified field still points outward on the sphere.
  have hFin : ∀ x, ‖x‖ = r → 0 < ⟪x, mollify μ φ G x⟫ := fun x hx => by
    have h1 : |⟪x, mollify μ φ G x - G x⟫| ≤ r * (k * ε) := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hx]
      exact mul_le_mul_of_nonneg_left (hFG x) hr
    have h2 : ⟪x, mollify μ φ G x⟫ = ⟪x, G x⟫ + ⟪x, mollify μ φ G x - G x⟫ := by
      rw [inner_sub_right]
      ring
    linarith [hδ x hx, (abs_le.mp h1).1]
  refine ⟨mollify μ φ G, Φ, hF.of_le (by simp), hFk, fun x => (hFG x).trans hkη,
    fun x hx e v he hv ho => mollify_skew μ hG hφ hφc hφ0 hφ1 (s := Metric.ball 0 R)
      (hskew.mono fun y hy hyR => hy (mem_ball_zero_iff.mp hyR)) (fun y hy => ?_) he hv ho,
    hΦ, hflow, hΦ0, fun x hx τ hτ => ?_⟩
  · have hyε : ‖y‖ ≤ ε := by
      by_contra hlt
      exact hy (hsupp y (not_le.mp hlt))
    rw [mem_ball_zero_iff]
    have := norm_sub_le x y
    linarith [mem_closedBall_zero_iff.mp hx]
  · rw [mem_closedBall_zero_iff] at hx ⊢
    exact orbit_ball_invariant hFin (fun τ => hflow τ x) (by rw [hΦ0]; exact hx) hτ

/-- Theorem 1(1) for the clipped field of C² strongly convex losses, conditional on C² flows of
smooth fields: if the Hessians satisfy the bounds of Lemma 2 at every point, with condition
number at most `K` or in dimension at most two, and every smooth globally Lipschitz field has a
jointly C² flow, then every periodic solution of equation (1) is constant. -/
theorem periodic_clipped_const_of_smooth_flows {ι : Type*} [Fintype ι] {p : ι → ℝ}
    {f : ι → E → ℝ} {a : ι → ℝ} {m M : ι → E → ℝ} {c P : ℝ} {γ : ℝ → E}
    (hc : 0 < c) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (hf : ∀ i, ContDiff ℝ 2 (f i))
    (ha : ∀ i, 0 < a i)
    (hconv : ∀ i x v, a i * ⟪v, v⟫ ≤ fderiv ℝ (fderiv ℝ (f i)) x v v)
    (hlo : ∀ i x v, m i x * ⟪v, v⟫ ≤ fderiv ℝ (fderiv ℝ (f i)) x v v)
    (hhi : ∀ i x v, fderiv ℝ (fderiv ℝ (f i)) x v v ≤ M i x * ⟪v, v⟫)
    (hm : ∀ i x, 0 < m i x) (hmM : ∀ i x, m i x ≤ M i x)
    (hK : (∀ i x, M i x / m i x ≤ K) ∨ finrank ℝ E ≤ 2)
    (hflows : ∀ (k : ℝ≥0) (F : E → E), ContDiff ℝ ∞ F → LipschitzWith k F → ∃ Φ : ℝ → E → E,
      ContDiff ℝ 2 (fun q : ℝ × E => Φ q.1 q.2) ∧
      (∀ τ x, HasDerivAt (fun r => Φ r x) (-F (Φ τ x)) τ) ∧ ∀ x, Φ 0 x = x)
    (hP : 0 < P)
    (hγ : ∀ t, HasDerivAt γ (-weightedField p c (fun i => gradient (f i)) (γ t)) t)
    (hper : ∀ t, γ (t + P) = γ t) (t : ℝ) : γ t = γ 0 := by
  borelize E
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact Subsingleton.elim _ _
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  obtain ⟨i₀⟩ : Nonempty ι := by
    by_contra hι
    rw [not_nonempty_iff] at hι
    simp at hp1
  -- Outside a ball the field points outward, and the orbit is bounded.
  have hgr (i : ι) (x : E) := jacobian_gradient (hf i).contDiffAt (x := x)
  have hmono (i : ι) (x y : E) :
      a i * ‖x - y‖ ^ 2 ≤ ⟪gradient (f i) x - gradient (f i) y, x - y⟫ :=
    monotone_strong (fun x => (hgr i x).1) (fun x v => (hconv i x v).trans_eq (by
      rw [real_inner_comm]
      exact ((hgr i x).2.1 v v).symm)) x y
  obtain ⟨R₀, hR₀, hinward⟩ :=
    inward_field (g := fun i => gradient (f i)) hc hp hp1 ha hmono
  have hγc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  obtain ⟨r₀, hr₀⟩ : ∃ r₀, ∀ t, ‖γ t‖ ≤ r₀ := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := P)).exists_bound_of_continuousOn
      hγc.continuousOn
    refine ⟨C, fun t => ?_⟩
    obtain ⟨y, hy, hty⟩ := (show Function.Periodic γ P from hper).exists_mem_Ico₀ hP t
    rw [hty]
    exact hC y ⟨hy.1, hy.2.le⟩
  obtain ⟨r, hr⟩ : ∃ r, r = max r₀ R₀ := ⟨_, rfl⟩
  have hr₀r : r₀ ≤ r := hr ▸ le_max_left _ _
  have hR₀r : R₀ ≤ r := hr ▸ le_max_right _ _
  have hρ : 0 < r + 2 := by linarith
  -- On the ball of radius r + 2 the gradients are Lipschitz and the Hessians are bounded.
  have hgC (i : ι) : ContDiff ℝ 1 (gradient (f i)) :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp ((hf i).fderiv_right (by norm_num))
  have hex (i : ι) :
      ∃ K : ℝ≥0, LipschitzOnWith K (gradient (f i)) (Metric.closedBall 0 (r + 2)) :=
    (hgC i).contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall 0 _)
      (isCompact_closedBall 0 _)
  choose kk hkk using hex
  obtain ⟨k, hk⟩ : ∃ k : ℝ≥0, k = Finset.univ.sup kk := ⟨_, rfl⟩
  have hGk : LipschitzOnWith k (weightedField p c fun i => gradient (f i))
      (Metric.closedBall 0 (r + 2)) :=
    weightedField_lipschitzOn hc hp hp1 fun i =>
      (hkk i).weaken (hk ▸ Finset.le_sup (Finset.mem_univ i))
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ x ∈ Metric.closedBall (0 : E) (r + 2),
      ‖∑ i, ‖fderiv ℝ (fderiv ℝ (f i)) x‖‖ ≤ B :=
    (isCompact_closedBall 0 _).exists_bound_of_continuousOn
      (continuous_finsetSum _ fun i _ => (((hf i).fderiv_right (m := 1)
        (by norm_num)).continuous_fderiv one_ne_zero).norm).continuousOn
  have hHB (i : ι) (x : E) (hx : ‖x‖ ≤ r + 2) (v : E) :
      fderiv ℝ (fderiv ℝ (f i)) x v v ≤ B * ⟪v, v⟫ := by
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ ‖fderiv ℝ (fderiv ℝ (f j)) x‖ :=
      fun j _ => ContinuousLinearMap.opNorm_nonneg _
    have h1 : ‖fderiv ℝ (fderiv ℝ (f i)) x‖ ≤ B :=
      (Finset.single_le_sum hnn (Finset.mem_univ i)).trans ((le_abs_self _).trans
        ((Real.norm_eq_abs _).symm.trans_le (hB x (mem_closedBall_zero_iff.mpr hx))))
    have h2 := (fderiv ℝ (fderiv ℝ (f i)) x).le_opNorm₂ v v
    have h3 := le_abs_self (fderiv ℝ (fderiv ℝ (f i)) x v v)
    rw [← Real.norm_eq_abs] at h3
    rw [real_inner_self_eq_norm_sq]
    nlinarith [mul_le_mul_of_nonneg_right h1 (mul_nonneg (norm_nonneg v) (norm_nonneg v))]
  have hmB (i : ι) (x : E) (hx : ‖x‖ ≤ r + 2) : m i x ≤ B :=
    le_of_mul_le_mul_right ((hlo i x v₀).trans (hHB i x hx v₀)) (real_inner_self_pos.mpr hv₀)
  have hB0 : 0 ≤ B := (hm i₀ 0).le.trans (hmB i₀ 0 (by simpa using hρ.le))
  have hae (hK' : (∀ i x, M i x / m i x ≤ K) ∨ finrank ℝ E = 2) :=
    weightedField_ae_losses (Measure.addHaar : Measure E)
    (s := Metric.closedBall 0 (r + 2)) (m := m) (M := fun i x => min (M i x) B) (L := B)
    hc hp hp1 hf ha hconv (fun i x _ => hlo i x)
    (fun i x hx v => by
      rcases le_total (M i x) B with h | h
      · rw [min_eq_left h]
        exact hhi i x v
      · rw [min_eq_right h]
        exact hHB i x (mem_closedBall_zero_iff.mp hx) v)
    (fun i x _ => hm i x)
    (fun i x hx => le_min (hmM i x) (hmB i x (mem_closedBall_zero_iff.mp hx)))
    (fun i x _ => min_le_right _ _)
    (hK'.imp (fun h i x _ =>
      (div_le_div_of_nonneg_right (min_le_left _ _) (hm i x).le).trans (h i x)) id)
  -- In dimension at most one there is no orthonormal pair.
  have hvac (h1 : finrank ℝ E ≤ 1) (e v : E) (he : ‖e‖ = 1) (hv : ‖v‖ = 1)
      (ho : ⟪e, v⟫ = 0) : False := by
    obtain ⟨u, hu⟩ := finrank_le_one_iff.mp h1
    obtain ⟨a, rfl⟩ := hu e
    obtain ⟨b, rfl⟩ := hu v
    rw [norm_smul, Real.norm_eq_abs] at he hv
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at ho
    have h2 : (a * (b * ‖u‖ ^ 2)) ^ 2 = (|a| * ‖u‖) ^ 2 * (|b| * ‖u‖) ^ 2 := by
      rw [mul_pow |a|, mul_pow |b|, sq_abs, sq_abs]
      ring
    rw [ho, he, hv] at h2
    norm_num at h2
  -- The field composed with the projection onto the ball is globally Lipschitz.
  obtain ⟨G', hG'⟩ : ∃ G' : E → E,
      G' = fun x => weightedField p c (fun i => gradient (f i)) (clip (r + 2) x) := ⟨_, rfl⟩
  have hG'eq (x : E) (hx : ‖x‖ ≤ r + 2) :
      G' x = weightedField p c (fun i => gradient (f i)) x := by
    rw [hG']
    exact congrArg (weightedField p c fun i => gradient (f i)) (clip_of_le hρ hx)
  have hG'k : LipschitzWith k G' := by
    rw [hG']
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    refine (hGk.dist_le_mul _ (mem_closedBall_zero_iff.mpr (clip_norm_le hρ.le x)) _
      (mem_closedBall_zero_iff.mpr (clip_norm_le hρ.le y))).trans
      (mul_le_mul_of_nonneg_left ?_ k.coe_nonneg)
    exact ((clip_lipschitz hρ).dist_le_mul x y).trans_eq (by rw [NNReal.coe_one, one_mul])
  have hskew : ∀ᵐ x ∂(Measure.addHaar : Measure E), ‖x‖ < r + 1 → ∀ e v : E, ‖e‖ = 1 →
      ‖v‖ = 1 → ⟪e, v⟫ = 0 → W (fderiv ℝ G' x) e v ^ 2 ≤ B * T (fderiv ℝ G' x) e v := by
    by_cases h1 : finrank ℝ E ≤ 1
    · exact Filter.Eventually.of_forall fun x _ e v he hv ho => (hvac h1 e v he hv ho).elim
    · refine (hae (hK.imp id fun h => by omega)).mono fun x hx hxr => ?_
      rw [(Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds
        (mem_ball_zero_iff.mpr (by linarith : ‖x‖ < r + 2)))
        fun y hy => hG'eq y (mem_ball_zero_iff.mp hy).le).fderiv_eq]
      exact (hx (mem_closedBall_zero_iff.mpr (by linarith))).2
  have hγ' (t : ℝ) : HasDerivAt γ (-G' (γ t)) t := by
    rw [hG'eq _ (by linarith [hr₀ t])]
    exact hγ t
  have hin (x : E) (hx : ‖x‖ = r) : 0 < ⟪x, G' x⟫ := by
    rw [hG'eq x (by linarith)]
    exact hinward x (hx ▸ hR₀r)
  exact periodic_ball_const_of_smooth_flows Measure.addHaar hG'k hB0 (by linarith : r < r + 1)
    hskew hin (hflows k) hP hγ' hper (fun t => (hr₀ t).trans hr₀r) t

end Finite

end Clipping
