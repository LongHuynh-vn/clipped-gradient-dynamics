module

public import Clipping.ODEFlow
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section
noncomputable section
namespace Clipping
open Metric Set Filter
open scoped NNReal Topology ContDiff

/-!
# Derivative of the time-T map near an orbit

Let `F` be a globally Lipschitz vector field on a finite-dimensional real normed space, with
global flow `Φ`, and suppose that `F` is C¹ only near an orbit segment `Φ t x₀`, `0 ≤ t ≤ T`.
This file proves that `Φ` is differentiable at `(T, x₀)` jointly in time and initial point, and
that the derivative `D` of the time-`T` map at `x₀` is computed by the variational equation
y' = DF(Φ t x₀) y along the segment: `D (y 0) = y T` for every solution `y`.

The field is first assumed to agree, on an open set containing the segment, with a field `G`
that is C¹ and Lipschitz on the whole space. The flows of `F` and `G` then agree near the
segment, and the results on flows of C¹ fields apply to `G`. A field that is C¹ on a ball
containing the segment has such a modification, obtained with a smooth cutoff.
-/

section Group

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The group law of the flow of a globally Lipschitz field: `Φ (s + t) x = Φ s (Φ t x)`. -/
theorem lipschitz_flow_add {F : E → E} {K : ℝ≥0} (hF : LipschitzWith K F) {Φ : ℝ → E → E}
    (hΦ : ∀ t x, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t) (h0 : ∀ x, Φ 0 x = x) (s t : ℝ)
    (x : E) : Φ (s + t) x = Φ s (Φ t x) := by
  have hl : ∀ T : ℝ, ∃ K' : ℝ≥0, ∀ τ ∈ Icc (-T) T, LipschitzWith K' ((fun _ : ℝ => F) τ) :=
    fun _ => ⟨K, fun _ _ => hF⟩
  have h := ode_unique (f := fun _ => F) hl (γ := fun τ => Φ (τ + t) x)
    (δ := fun τ => Φ τ (Φ t x)) (fun τ => (hΦ (τ + t) x).comp_add_const τ t)
    (fun τ => hΦ τ (Φ t x)) (t₀ := 0) (by simp [h0])
  exact congrFun h s

/-- The derivative of the time-`T` map of a globally Lipschitz field sends the field at a point
to the field at the image point: if `Φ T` has Fréchet derivative `D` at `x₀`, then
`D (F x₀) = F (Φ T x₀)`. No smoothness of the field is assumed. -/
theorem flow_fderiv_field {F : E → E} {K : ℝ≥0} (hF : LipschitzWith K F) {Φ : ℝ → E → E}
    (hΦ : ∀ t x, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t) (h0 : ∀ x, Φ 0 x = x) {x₀ : E}
    {T : ℝ} {D : E →L[ℝ] E} (hD : HasFDerivAt (Φ T) D x₀) : D (F x₀) = F (Φ T x₀) := by
  have h1 : HasDerivAt (fun s => Φ T (Φ s x₀)) (D (F x₀)) 0 := by
    have hD' : HasFDerivAt (Φ T) D (Φ 0 x₀) := by rwa [h0]
    have h := hD'.comp_hasDerivAt 0 (hΦ 0 x₀)
    rwa [h0] at h
  have h2 : HasDerivAt (fun s => Φ T (Φ s x₀)) (F (Φ T x₀)) 0 := by
    have h := (hΦ (T + 0) x₀).comp_const_add T 0
    have e : (fun s => Φ (T + s) x₀) = fun s => Φ T (Φ s x₀) :=
      funext fun s => lipschitz_flow_add hF hΦ h0 T s x₀
    rwa [e, add_zero] at h
  exact h1.unique h2

end Group

section Local

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- Flows of two fields that agree near an orbit segment agree near it: let `F` and `G` be
globally Lipschitz with global flows `Φ` and `Ψ`, `G` of class C¹, and `F = G` on an open set
`Ω` containing `Φ t x₀` for `0 ≤ t ≤ T`. Then `Φ t x₀ = Ψ t x₀` for `0 ≤ t ≤ T`, and
`Φ t x = Ψ t x` for all `(t, x)` near `(T, x₀)`. -/
theorem local_flow_eq {F G : X → X} {K KG : ℝ≥0} (hF : LipschitzWith K F) {Φ Ψ : ℝ → X → X}
    (hΦ : ∀ t x, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t) (h0 : ∀ x, Φ 0 x = x)
    (hG : ContDiff ℝ 1 G) (hGL : LipschitzWith KG G)
    (hΨ : ∀ t x, HasDerivAt (fun s => Ψ s x) (G (Ψ t x)) t) (hΨ0 : ∀ x, Ψ 0 x = x) {Ω : Set X}
    (hΩ : IsOpen Ω) (hFG : ∀ x ∈ Ω, F x = G x) {x₀ : X} {T : ℝ} (hT : 0 ≤ T)
    (hseg : ∀ t ∈ Icc 0 T, Φ t x₀ ∈ Ω) :
    (∀ t ∈ Icc 0 T, Φ t x₀ = Ψ t x₀) ∧ ∀ᶠ q : ℝ × X in 𝓝 (T, x₀), Φ q.1 q.2 = Ψ q.1 q.2 := by
  -- On the segment both curves solve the equation of `G`.
  have heq : ∀ t ∈ Icc 0 T, Φ t x₀ = Ψ t x₀ := by
    intro t ht
    have h := dist_le_of_trajectories_ODE (v := fun _ => G) (K := KG) (f := fun s => Φ s x₀)
      (g := fun s => Ψ s x₀) (a := 0) (b := T) (δ := 0) (fun _ => hGL)
      (fun s _ => (hΦ s x₀).continuousAt.continuousWithinAt)
      (fun s hs => by
        rw [← hFG _ (hseg s ⟨hs.1, hs.2.le⟩)]
        exact (hΦ s x₀).hasDerivWithinAt)
      (fun s _ => (hΨ s x₀).continuousAt.continuousWithinAt)
      (fun s _ => (hΨ s x₀).hasDerivWithinAt) (by simp [h0, hΨ0]) t ht
    rw [zero_mul] at h
    exact dist_le_zero.mp h
  refine ⟨heq, ?_⟩
  -- The flow of `G` stays in `Ω` for times near the segment and initial points near `x₀`.
  have hΨc : Continuous fun q : ℝ × X => Ψ q.1 q.2 := flow_continuous hG hΨ hΨ0
  obtain ⟨u, v, hu, hv, hsu, hxv, huv⟩ := generalized_tube_lemma (isCompact_Icc (a := 0) (b := T))
    (isCompact_singleton (x := x₀)) (hΩ.preimage hΨc) (by
      rintro ⟨t, x⟩ ⟨ht, hx⟩
      have hx' : x = x₀ := hx
      change Ψ t x ∈ Ω
      rw [hx', ← heq t ht]
      exact hseg t ht)
  obtain ⟨ε₁, hε₁, h1⟩ := Metric.isOpen_iff.mp hu 0 (hsu ⟨le_rfl, hT⟩)
  obtain ⟨ε₂, hε₂, h2⟩ := Metric.isOpen_iff.mp hu T (hsu ⟨hT, le_rfl⟩)
  obtain ⟨η, hη⟩ : ∃ η, η = min ε₁ ε₂ := ⟨_, rfl⟩
  have hη0 : 0 < η := hη ▸ lt_min hε₁ hε₂
  have hJ : ∀ s ∈ Ioo (-η) (T + η), s ∈ u := by
    intro s hs
    rcases lt_or_ge s 0 with h | h
    · refine h1 (mem_ball_zero_iff.mpr ?_)
      rw [Real.norm_eq_abs, abs_of_neg h]
      linarith [hs.1, min_le_left ε₁ ε₂]
    · rcases le_or_gt s T with h' | h'
      · exact hsu ⟨h, h'⟩
      · refine h2 (mem_ball.mpr ?_)
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        linarith [hs.2, min_le_right ε₁ ε₂]
  have hx₀ : x₀ ∈ v := hxv (mem_singleton x₀)
  filter_upwards [(isOpen_Ioo.prod hv).mem_nhds
    (show (T, x₀) ∈ Ioo (-η) (T + η) ×ˢ v from ⟨⟨by linarith, by linarith⟩, hx₀⟩)] with q hq
  exact ODE_solution_unique_of_mem_Ioo (v := fun _ => F) (s := fun _ => univ) (K := K)
    (f := fun s => Φ s q.2) (g := fun s => Ψ s q.2) (t₀ := 0)
    (fun _ _ => hF.lipschitzOnWith) ⟨by linarith, by linarith⟩
    (fun s _ => ⟨hΦ s q.2, mem_univ _⟩)
    (fun s hs => ⟨by
      have h := hΨ s q.2
      rwa [← hFG _ (huv (show (s, q.2) ∈ u ×ˢ v from ⟨hJ s hs, hq.2⟩))] at h, mem_univ _⟩)
    (by simp [h0, hΨ0]) hq.1

/-- Derivative of the flow of a Lipschitz field that agrees with a C¹ field near an orbit
segment, with solutions of the variational equation given on `[0, T]` only: let `F` be globally
Lipschitz with flow `Φ`, and let `F = G` on an open set `Ω` containing `Φ t x₀` for `0 ≤ t ≤ T`,
where `G` is C¹ and globally Lipschitz. Then there is `D` such that `Φ` has the Fréchet
derivative `(s, w) ↦ s F(Φ T x₀) + D w` at `(T, x₀)`, the time-`T` map has derivative `D` at
`x₀`, and `D (y 0) = y T` for every `y` continuous on `[0, T]` with right derivative
`DF(Φ t x₀) (y t)` at every `t` in `[0, T)`. -/
theorem local_flow_fderiv_onesided {F G : X → X} {K KG : ℝ≥0} (hF : LipschitzWith K F)
    {Φ : ℝ → X → X} (hΦ : ∀ t x, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t) (h0 : ∀ x, Φ 0 x = x)
    (hG : ContDiff ℝ 1 G) (hGL : LipschitzWith KG G) {Ω : Set X} (hΩ : IsOpen Ω)
    (hFG : ∀ x ∈ Ω, F x = G x) {x₀ : X} {T : ℝ} (hT : 0 ≤ T)
    (hseg : ∀ t ∈ Icc 0 T, Φ t x₀ ∈ Ω) :
    ∃ D : X →L[ℝ] X,
      HasFDerivAt (fun q : ℝ × X => Φ q.1 q.2)
        ((ContinuousLinearMap.fst ℝ ℝ X).smulRight (F (Φ T x₀)) +
          D ∘L ContinuousLinearMap.snd ℝ ℝ X) (T, x₀) ∧
      HasFDerivAt (Φ T) D x₀ ∧
      ∀ y : ℝ → X, ContinuousOn y (Icc 0 T) →
        (∀ t ∈ Ico 0 T, HasDerivWithinAt y (fderiv ℝ F (Φ t x₀) (y t)) (Ici t) t) →
        D (y 0) = y T := by
  obtain ⟨Ψ, hΨc, hΨ, hΨ0⟩ := lipschitz_flow_contDiff (n := 1) one_ne_zero hG hGL
  obtain ⟨heq, hev⟩ := local_flow_eq hF hΦ h0 hG hGL hΨ hΨ0 hΩ hFG hT hseg
  obtain ⟨hdiff, hU0, hU, hUc⟩ := flow_fderiv_variational hG hΨ hΨ0
  have hT' : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have hFT : F (Φ T x₀) = G (Ψ T x₀) := by rw [hFG _ (hseg T hT'), heq T hT']
  -- The flow of `G` is differentiable at `(T, x₀)`, and `Φ` agrees with it nearby.
  have hc1 : Continuous fun q : ℝ × X => ContinuousLinearMap.toSpanSingleton ℝ (G (Ψ q.1 q.2)) :=
    (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := X)).continuous.comp
      (hG.continuous.comp (flow_continuous hG hΨ hΨ0))
  have hstrict := hasStrictFDerivAt_uncurry_coprod (f := Ψ)
    (f₁ := fun t p => ContinuousLinearMap.toSpanSingleton ℝ (G (Ψ t p)))
    (f₂ := fun t p => fderiv ℝ (Ψ t) p) (u := (T, x₀))
    (Eventually.of_forall fun v => (hΨ v.1 v.2).hasFDerivAt)
    (Eventually.of_forall fun v => (hdiff v.1 v.2).hasFDerivAt) hc1.continuousAt
    hUc.continuousAt
  have hL : (ContinuousLinearMap.toSpanSingleton ℝ (G (Ψ T x₀))).coprod (fderiv ℝ (Ψ T) x₀) =
      (ContinuousLinearMap.fst ℝ ℝ X).smulRight (F (Φ T x₀)) +
        fderiv ℝ (Ψ T) x₀ ∘L ContinuousLinearMap.snd ℝ ℝ X := by
    rw [hFT]
    ext q <;> simp
  have hjoint : HasFDerivAt (fun q : ℝ × X => Φ q.1 q.2)
      ((ContinuousLinearMap.fst ℝ ℝ X).smulRight (F (Φ T x₀)) +
        fderiv ℝ (Ψ T) x₀ ∘L ContinuousLinearMap.snd ℝ ℝ X) (T, x₀) := by
    rw [← hL]
    exact hstrict.hasFDerivAt.congr_of_eventuallyEq hev
  refine ⟨fderiv ℝ (Ψ T) x₀, hjoint, ?_, fun y hyc hy => ?_⟩
  · refine (hjoint.comp x₀ (hasFDerivAt_prodMk_right T x₀)).congr_fderiv ?_
    ext w
    simp
  · -- Both `y` and `t ↦ D(Ψ t)(x₀) (y 0)` solve the variational equation of `G` on `[0, T]`.
    have hA : Continuous fun t => fderiv ℝ G (Ψ t x₀) :=
      (hG.continuous_fderiv one_ne_zero).comp
        (continuous_iff_continuousAt.mpr fun t => (hΨ t x₀).continuousAt)
    obtain ⟨KA, hKA⟩ := ode_linear_lipschitz hA T
    have hDF : ∀ t ∈ Icc 0 T, fderiv ℝ F (Φ t x₀) = fderiv ℝ G (Ψ t x₀) := fun t ht => by
      rw [(Filter.eventuallyEq_of_mem (hΩ.mem_nhds (hseg t ht)) hFG).fderiv_eq, heq t ht]
    have hw : ∀ t, HasDerivAt (fun s => fderiv ℝ (Ψ s) x₀ (y 0))
        (fderiv ℝ G (Ψ t x₀) (fderiv ℝ (Ψ t) x₀ (y 0))) t := fun t =>
      (ContinuousLinearMap.apply ℝ X (y 0)).hasFDerivAt.comp_hasDerivAt t (hU t x₀)
    have h := dist_le_of_trajectories_ODE_of_mem (v := fun t z => fderiv ℝ G (Ψ t x₀) z)
      (s := fun _ => univ) (K := KA) (f := y) (g := fun s => fderiv ℝ (Ψ s) x₀ (y 0)) (a := 0)
      (b := T) (δ := 0)
      (fun t ht => (hKA t ⟨by linarith [ht.1], ht.2.le⟩).1.lipschitzOnWith) hyc
      (fun t ht => by
        have h := hy t ht
        rwa [hDF t ⟨ht.1, ht.2.le⟩] at h)
      (fun _ _ => mem_univ _) (fun t _ => (hw t).continuousAt.continuousWithinAt)
      (fun t _ => (hw t).hasDerivWithinAt) (fun _ _ => mem_univ _) (by simp [hU0]) T hT'
    rw [zero_mul] at h
    exact (dist_le_zero.mp h).symm

/-- Derivative of the flow of a Lipschitz field that agrees with a C¹ field near an orbit
segment: let `F` be globally Lipschitz with flow `Φ`, and let `F = G` on an open set `Ω`
containing `Φ t x₀` for `0 ≤ t ≤ T`, where `G` is C¹ and globally Lipschitz. Then there is `D`
such that `Φ` has the Fréchet derivative `(s, w) ↦ s F(Φ T x₀) + D w` at `(T, x₀)`, the time-`T`
map has derivative `D` at `x₀`, and `D (y 0) = y T` for every solution `y` of the variational
equation y' = DF(Φ t x₀) y on `[0, T]`. -/
theorem local_flow_hasFDerivAt {F G : X → X} {K KG : ℝ≥0} (hF : LipschitzWith K F)
    {Φ : ℝ → X → X} (hΦ : ∀ t x, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t) (h0 : ∀ x, Φ 0 x = x)
    (hG : ContDiff ℝ 1 G) (hGL : LipschitzWith KG G) {Ω : Set X} (hΩ : IsOpen Ω)
    (hFG : ∀ x ∈ Ω, F x = G x) {x₀ : X} {T : ℝ} (hT : 0 ≤ T)
    (hseg : ∀ t ∈ Icc 0 T, Φ t x₀ ∈ Ω) :
    ∃ D : X →L[ℝ] X,
      HasFDerivAt (fun q : ℝ × X => Φ q.1 q.2)
        ((ContinuousLinearMap.fst ℝ ℝ X).smulRight (F (Φ T x₀)) +
          D ∘L ContinuousLinearMap.snd ℝ ℝ X) (T, x₀) ∧
      HasFDerivAt (Φ T) D x₀ ∧
      ∀ y : ℝ → X, (∀ t ∈ Icc 0 T, HasDerivAt y (fderiv ℝ F (Φ t x₀) (y t)) t) → D (y 0) = y T := by
  obtain ⟨D, h1, h2, h3⟩ := local_flow_fderiv_onesided hF hΦ h0 hG hGL hΩ hFG hT hseg
  exact ⟨D, h1, h2, fun y hy => h3 y (fun t ht => (hy t ht).continuousAt.continuousWithinAt)
    fun t ht => (hy t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt⟩

end Local

section Ball

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A map that is C¹ on a ball of radius `R` agrees, on a ball of some radius `ρ > r` for any
given `0 ≤ r < R`, with a map that is C¹ and Lipschitz on the whole space. The modification is
the product with a smooth cutoff supported inside the ball of radius `R`. -/
theorem contDiffOn_ball_cutoff {F : X → Y} {z : X} {r R : ℝ}
    (hsm : ContDiffOn ℝ 1 F (ball z R)) (hr0 : 0 ≤ r) (hr : r < R) :
    ∃ (G : X → Y) (KG : ℝ≥0) (ρ : ℝ), r < ρ ∧ ContDiff ℝ 1 G ∧ LipschitzWith KG G ∧
      ∀ x ∈ ball z ρ, F x = G x := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ContDiffBump z, ψ = ⟨(2 * r + R) / 3, (r + 2 * R) / 3, by linarith,
    by linarith⟩ := ⟨_, rfl⟩
  have hin : ψ.rIn = (2 * r + R) / 3 := by rw [hψ]
  have hout : ψ.rOut = (r + 2 * R) / 3 := by rw [hψ]
  have hGc : ContDiff ℝ 1 fun x => ψ x • F x := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ ball z R
    · exact ψ.contDiffAt.smul (hsm.contDiffAt (isOpen_ball.mem_nhds hx))
    · have hx' : x ∈ (closedBall z ψ.rOut)ᶜ := fun h => hx (by
        rw [mem_ball]
        rw [mem_closedBall, hout] at h
        linarith)
      have he : (fun x => ψ x • F x) =ᶠ[𝓝 x] fun _ => (0 : Y) := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx'] with y hy
        rw [ψ.zero_of_le_dist (le_of_not_ge fun h => hy (mem_closedBall.mpr h)), zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq he
  have hsupp : HasCompactSupport fun x => ψ x • F x := ψ.hasCompactSupport.smul_right
  obtain ⟨KG, hKG⟩ := hGc.lipschitzWith_of_hasCompactSupport hsupp one_ne_zero
  refine ⟨fun x => ψ x • F x, KG, ψ.rIn, by rw [hin]; linarith, hGc, hKG, fun x hx => ?_⟩
  change F x = ψ x • F x
  rw [ψ.one_of_mem_closedBall (ball_subset_closedBall hx), one_smul]

/-- Derivative of the flow of a Lipschitz field that is C¹ on a ball containing an orbit
segment, with solutions of the variational equation given on `[0, T]` only: let `F` be globally
Lipschitz with flow `Φ` and C¹ on the ball of radius `R` around `z`, and let `Φ t x₀` lie in
the closed ball of radius `r < R` for `0 ≤ t ≤ T`. Then there is `D` such that `Φ` has the
Fréchet derivative `(s, w) ↦ s F(Φ T x₀) + D w` at `(T, x₀)`, the time-`T` map has derivative
`D` at `x₀`, and `D (y 0) = y T` for every `y` continuous on `[0, T]` with right derivative
`DF(Φ t x₀) (y t)` at every `t` in `[0, T)`. -/
theorem ball_flow_fderiv_onesided {F : X → X} {K : ℝ≥0} (hF : LipschitzWith K F)
    {Φ : ℝ → X → X} (hΦ : ∀ t x, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t) (h0 : ∀ x, Φ 0 x = x)
    {z : X} {r R : ℝ} (hsm : ContDiffOn ℝ 1 F (Metric.ball z R)) (hr : r < R) {x₀ : X} {T : ℝ}
    (hT : 0 ≤ T) (hseg : ∀ t ∈ Icc 0 T, Φ t x₀ ∈ Metric.closedBall z r) :
    ∃ D : X →L[ℝ] X,
      HasFDerivAt (fun q : ℝ × X => Φ q.1 q.2)
        ((ContinuousLinearMap.fst ℝ ℝ X).smulRight (F (Φ T x₀)) +
          D ∘L ContinuousLinearMap.snd ℝ ℝ X) (T, x₀) ∧
      HasFDerivAt (Φ T) D x₀ ∧
      ∀ y : ℝ → X, ContinuousOn y (Icc 0 T) →
        (∀ t ∈ Ico 0 T, HasDerivWithinAt y (fderiv ℝ F (Φ t x₀) (y t)) (Ici t) t) →
        D (y 0) = y T := by
  have hr0 : 0 ≤ r := dist_nonneg.trans (mem_closedBall.mp (hseg 0 ⟨le_rfl, hT⟩))
  obtain ⟨G, KG, ρ, hρ, hG, hGL, hFG⟩ := contDiffOn_ball_cutoff hsm hr0 hr
  exact local_flow_fderiv_onesided hF hΦ h0 hG hGL isOpen_ball hFG hT
    fun t ht => closedBall_subset_ball hρ (hseg t ht)

/-- Derivative of the flow of a Lipschitz field that is C¹ on a ball containing an orbit
segment: let `F` be globally Lipschitz with flow `Φ` and C¹ on the ball of radius `R` around
`z`, and let `Φ t x₀` lie in the closed ball of radius `r < R` for `0 ≤ t ≤ T`. Then there is
`D` such that `Φ` has the Fréchet derivative `(s, w) ↦ s F(Φ T x₀) + D w` at `(T, x₀)`, the
time-`T` map has derivative `D` at `x₀`, and `D (y 0) = y T` for every solution `y` of the
variational equation y' = DF(Φ t x₀) y on `[0, T]`. -/
theorem ball_flow_hasFDerivAt {F : X → X} {K : ℝ≥0} (hF : LipschitzWith K F)
    {Φ : ℝ → X → X} (hΦ : ∀ t x, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t) (h0 : ∀ x, Φ 0 x = x)
    {z : X} {r R : ℝ} (hsm : ContDiffOn ℝ 1 F (Metric.ball z R)) (hr : r < R) {x₀ : X} {T : ℝ}
    (hT : 0 ≤ T) (hseg : ∀ t ∈ Icc 0 T, Φ t x₀ ∈ Metric.closedBall z r) :
    ∃ D : X →L[ℝ] X,
      HasFDerivAt (fun q : ℝ × X => Φ q.1 q.2)
        ((ContinuousLinearMap.fst ℝ ℝ X).smulRight (F (Φ T x₀)) +
          D ∘L ContinuousLinearMap.snd ℝ ℝ X) (T, x₀) ∧
      HasFDerivAt (Φ T) D x₀ ∧
      ∀ y : ℝ → X, (∀ t ∈ Icc 0 T, HasDerivAt y (fderiv ℝ F (Φ t x₀) (y t)) t) → D (y 0) = y T := by
  obtain ⟨D, h1, h2, h3⟩ := ball_flow_fderiv_onesided hF hΦ h0 hsm hr hT hseg
  exact ⟨D, h1, h2, fun y hy => h3 y (fun t ht => (hy t ht).continuousAt.continuousWithinAt)
    fun t ht => (hy t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt⟩

end Ball

end Clipping
