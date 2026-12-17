module

public import Clipping.SectionLinear
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly

@[expose] public section
noncomputable section
namespace Clipping
open WithLp Set Filter Polynomial
open scoped Topology NNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {p v : E} {T : ℝ}

/-- The product-domain implicit function theorem for a transverse crossing.
The parameter may include both the starting point and parameters of the field. -/
theorem implicit_crossing {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] {a : Y} {g : Y × ℝ → E}
    (hv : v ≠ 0) (hg : ContDiffAt ℝ 1 g (a, T)) (h0 : g (a, T) = p)
    (ht : HasDerivAt (fun t => g (a, t)) v T) :
    ∃ (τ : Y → ℝ) (L : Y → transverse v),
      τ a = T ∧ L a = 0 ∧ ContDiffAt ℝ 1 τ a ∧ ContDiffAt ℝ 1 L a ∧
      (∀ᶠ y in 𝓝 a, g (y, τ y) = p + (L y : E)) ∧
      ∀ᶠ q : Y × ℝ in 𝓝 (a, T), g q ∈ sectionThrough p v ↔ τ q.1 = q.2 := by
  let f : Y × ℝ → ℝ := fun q => along v (g q - p)
  have hf : ContDiffAt ℝ 1 f (a, T) :=
    (along v).contDiff.contDiffAt.comp _ (hg.sub contDiffAt_const)
  have hf0 : f (a, T) = 0 := by simp [f, h0]
  have hi : (fderiv ℝ f (a, T) ∘L ContinuousLinearMap.inr ℝ Y ℝ).IsInvertible := by
    have e : fderiv ℝ f (a, T) ∘L ContinuousLinearMap.inr ℝ Y ℝ =
        ContinuousLinearMap.id ℝ ℝ := by
      have h1 := (hf.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt T
        ((hasDerivAt_const T a).prodMk (hasDerivAt_id T))
      have h2 := (along v).hasFDerivAt.comp_hasDerivAt T (ht.sub_const p)
      have h3 : fderiv ℝ f (a, T) (0, 1) = along v v := h1.unique h2
      refine ContinuousLinearMap.ext fun r => ?_
      change fderiv ℝ f (a, T) (0, r) = r
      rw [show ((0 : Y), r) = r • ((0 : Y), (1 : ℝ)) by simp, map_smul, h3, along_self hv,
        smul_eq_mul, mul_one]
    rw [e]
    exact ⟨ContinuousLinearEquiv.refl ℝ ℝ, rfl⟩
  let τ := hf.implicitFunction one_ne_zero hi
  have hτ : τ a = T := hf.implicitFunction_apply_self one_ne_zero hi
  have hτc : ContDiffAt ℝ 1 τ a := hf.contDiffAt_implicitFunction one_ne_zero hi
  let L := fun y => across hv (g (y, τ y) - p)
  have hgc : ContDiffAt ℝ 1 g (a, τ a) := by rwa [hτ]
  refine ⟨τ, L, hτ, by simp [L, hτ, h0], hτc,
    (across hv).contDiff.contDiffAt.comp _
      ((hgc.comp a (contDiffAt_id.prodMk hτc)).sub contDiffAt_const), ?_, ?_⟩
  · filter_upwards [hf.eventually_apply_implicitFunction one_ne_zero hi] with y hy
    have hz : along v (g (y, τ y) - p) = 0 := hy.trans hf0
    unfold L
    rw [across_val, hz, zero_smul, sub_zero, add_comm, sub_add_cancel]
  · filter_upwards [hf.eventually_apply_eq_iff_implicitFunction one_ne_zero hi] with q hq
    rw [section_iff hv, ← hf0]
    exact hq

/-- Return in centered coordinates on the hyperplane. -/
def poincareMap (p : E) (L : E → transverse v) (x : transverse v) : transverse v :=
  L (p + (x : E))

/-- The time and landing displacement are also defined for starts just off the section.
All identities are local, with uniqueness of the crossing near T. -/
structure SectionReturn (Φ : ℝ → E → E) (p v : E) (T : ℝ)
    (τ : E → ℝ) (L : E → transverse v) : Prop where
  regular : v ≠ 0
  time : τ p = T
  fixed : L p = 0
  timeC1 : ContDiffAt ℝ 1 τ p
  landC1 : ContDiffAt ℝ 1 L p
  lands : ∀ᶠ y in 𝓝 p, Φ (τ y) y = p + (L y : E)
  unique : ∀ᶠ q : E × ℝ in 𝓝 (p, T), Φ q.2 q.1 ∈ sectionThrough p v ↔ τ q.1 = q.2

variable {Φ : ℝ → E → E} {τ : E → ℝ} {L : E → transverse v}

theorem poincare_local (h : SectionReturn Φ p v T τ L) :
    poincareMap p L 0 = 0 ∧ ContDiffAt ℝ 1 (poincareMap p L) 0 ∧
    ∀ᶠ x : transverse v in 𝓝 0,
      Φ (τ (p + (x : E))) (p + (x : E)) = p + (poincareMap p L x : E) := by
  have h1 : ContDiffAt ℝ 1 (fun x : transverse v => p + (x : E)) 0 :=
    contDiffAt_const.add (transverse v).subtypeL.contDiff.contDiffAt
  have h2 : ContDiffAt ℝ 1 L (p + ((0 : transverse v) : E)) := by simpa using h.landC1
  have ht : Tendsto (fun x : transverse v => p + (x : E)) (𝓝 0) (𝓝 p) := by
    simpa using h1.continuousAt.tendsto
  exact ⟨by simp [poincareMap, h.fixed], h2.comp (f := fun x : transverse v => p + (x : E)) 0 h1, ht.eventually h.lands⟩

/-- Chain rule on the section. Projection kills the return-time derivative. -/
theorem poincare_deriv (h : SectionReturn Φ p v T τ L) {D : E →L[ℝ] E}
    (hd : HasFDerivAt (fun q : ℝ × E => Φ q.1 q.2)
      ((ContinuousLinearMap.fst ℝ ℝ E).smulRight v + D ∘L ContinuousLinearMap.snd ℝ ℝ E)
      (T, p)) (x : transverse v) :
    across h.regular (D x) = fderiv ℝ (poincareMap p L) 0 x := by
  let s : transverse v → E := fun y => p + (y : E)
  have hs : HasFDerivAt s (transverse v).subtypeL 0 :=
    (transverse v).subtypeL.hasFDerivAt.const_add p
  have hs0 : s 0 = p := by simp [s]
  have ht : DifferentiableAt ℝ τ (s 0) := by rw [hs0]; exact h.timeC1.differentiableAt one_ne_zero
  have hj := (ht.hasFDerivAt.comp 0 hs).prodMk hs
  rw [← h.time, ← hs0] at hd
  have hw := (across h.regular).hasFDerivAt.comp 0 ((hd.comp 0 hj).sub_const p)
  have hh : poincareMap p L =ᶠ[𝓝 0] fun y => across h.regular (Φ (τ (s y)) (s y) - p) := by
    filter_upwards [(poincare_local h).2.2] with y hy
    change poincareMap p L y = across h.regular (Φ (τ (p + (y : E))) (p + (y : E)) - p)
    rw [hy, add_sub_cancel_left, across_transverse]
  rw [(hw.congr_of_eventuallyEq hh).fderiv]
  simp [ContinuousLinearMap.comp_apply, across_self]

variable [FiniteDimensional ℝ E]

/-- General characteristic polynomial identity for a local return. -/
theorem poincare_charpoly (h : SectionReturn Φ p v T τ L) {D : E →L[ℝ] E}
    (hd : HasFDerivAt (fun q : ℝ × E => Φ q.1 q.2)
      ((ContinuousLinearMap.fst ℝ ℝ E).smulRight v + D ∘L ContinuousLinearMap.snd ℝ ℝ E)
      (T, p)) (hf : D v = v) :
    LinearMap.charpoly (D : E →ₗ[ℝ] E) = (X - C 1) *
      LinearMap.charpoly (fderiv ℝ (poincareMap p L) 0 : transverse v →ₗ[ℝ] transverse v) :=
  section_charpoly h.regular D _ hf (poincare_deriv h hd)

/-- Joint C¹ regularity on a neighbourhood of a given orbit segment's endpoint in
time and starting point, obtained by localizing the vector field. -/
theorem ball_flow_C1 {F : E → E} {K : ℝ≥0} (hF : LipschitzWith K F)
    (hΦ : ∀ t x, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t) (h0 : ∀ x, Φ 0 x = x)
    {r R : ℝ} (hsm : ContDiffOn ℝ 1 F (Metric.ball 0 R)) (hr : r < R) (hT : 0 ≤ T)
    (hseg : ∀ t ∈ Icc 0 T, Φ t p ∈ Metric.closedBall 0 r) :
    ContDiffAt ℝ 1 (fun q : ℝ × E => Φ q.1 q.2) (T, p) := by
  have hr0 : 0 ≤ r := dist_nonneg.trans (Metric.mem_closedBall.mp (hseg 0 ⟨le_rfl, hT⟩))
  obtain ⟨G, _, ρ, hρ, hG, hGL, hFG⟩ := contDiffOn_ball_cutoff hsm hr0 hr
  obtain ⟨Ψ, hΨc, hΨ, hΨ0⟩ := lipschitz_flow_contDiff (n := 1) one_ne_zero hG hGL
  have he := (local_flow_eq hF hΦ h0 hG hGL hΨ hΨ0 Metric.isOpen_ball hFG hT
    fun t ht => Metric.closedBall_subset_ball hρ (hseg t ht)).2
  exact hΨc.contDiffAt.congr_of_eventuallyEq he

/-- The nontriviality clause in the definition of the orbit excludes a zero field. -/
theorem cycle_regular {F : E → E} {γ : ℝ → E} {K : ℝ≥0} (hF : LipschitzWith K F)
    (ha : AttractingPeriodicOrbit F γ T) : F (γ 0) ≠ 0 := by
  intro hz
  have hc : ∀ t : ℝ, HasDerivAt (fun _ => γ 0) (F (γ 0)) t := by
    rw [hz]; exact fun t => hasDerivAt_const _ _
  have he : γ = (fun _ => γ 0) := (ode_lipschitz_existsUnique hF (γ 0)).unique
    ⟨rfl, ha.2.1⟩ ⟨rfl, hc⟩
  exact ha.2.2.2.1 (T / 2) (by constructor <;> linarith [ha.1]) (congrFun he _)

/-- The derivative on the section, in centered coordinates. -/
def returnLinear (p : E) (L : E → transverse v) : Module.End ℝ (transverse v) :=
  (fderiv ℝ (poincareMap p L) 0).toLinearMap

/-- For a closed trajectory, divide out exactly the neutral factor. -/
theorem return_spectrum {F : E → E} {γ : ℝ → E} {K : ℝ≥0} (hF : LipschitzWith K F)
    (ha : AttractingPeriodicOrbit F γ T)
    (hΦ : ∀ t x, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t) (h0 : ∀ x, Φ 0 x = x)
    {r R : ℝ} (hsm : ContDiffOn ℝ 1 F (Metric.ball 0 R)) (hr : r < R)
    (hb : ∀ t, ‖γ t‖ ≤ r) {D : E →L[ℝ] E} (hD : HasFDerivAt (Φ T) D (γ 0))
    {q : ℝ[X]} (hq : LinearMap.charpoly (D : E →ₗ[ℝ] E) = (X - C 1) * q) :
    ∃ (τ : E → ℝ) (L : E → transverse (F (γ 0))),
      SectionReturn Φ (γ 0) (F (γ 0)) T τ L ∧ (returnLinear (γ 0) L).charpoly = q := by
  have ht := follow_flow hF hΦ h0 ha.2.1
  have he : Φ T (γ 0) = γ 0 := by rw [ht]; simpa using ha.2.2.1 0
  have hseg : ∀ t ∈ Icc 0 T, Φ t (γ 0) ∈ Metric.closedBall 0 r := fun t _ => by
    rw [ht, mem_closedBall_zero_iff]; exact hb t
  have hC := ball_flow_C1 hF hΦ h0 hsm hr ha.1.le hseg
  have hC' : ContDiffAt ℝ 1 (fun q : E × ℝ => Φ q.2 q.1) (γ 0, T) :=
    ContDiffAt.comp (g := fun q : ℝ × E => Φ q.1 q.2) (f := fun q : E × ℝ => (q.2, q.1))
      (γ 0, T) hC (contDiffAt_snd.prodMk contDiffAt_fst)
  have hv := cycle_regular hF ha
  have hd := hΦ T (γ 0)
  rw [he] at hd
  obtain ⟨τ, L, ht0, hl0, htc, hlc, hl, hu⟩ := implicit_crossing hv hC' he hd
  have h : SectionReturn Φ (γ 0) (F (γ 0)) T τ L := ⟨hv, ht0, hl0, htc, hlc, hl, hu⟩
  obtain ⟨D', hj, hD', -⟩ := ball_flow_hasFDerivAt hF hΦ h0 hsm hr ha.1.le hseg
  rw [he, hD'.unique hD] at hj
  have hf := flow_fderiv_field hF hΦ h0 hD
  rw [he] at hf
  exact ⟨τ, L, h, mul_left_cancel₀ (X_sub_C_ne_zero (1 : ℝ))
    ((poincare_charpoly h hj hf).symm.trans hq)⟩

end Clipping
