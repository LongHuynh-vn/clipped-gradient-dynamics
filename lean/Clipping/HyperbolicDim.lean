module

public import Clipping.HyperbolicTen
public import Clipping.SharpnessDim
public import Clipping.BlockSpectrum

@[expose] public section
noncomputable section
namespace Clipping
open Matrix WithLp Set Filter Polynomial
open scoped Topology NNReal RealInnerProductSpace

/-!
# Hyperbolicity in dimensions above three

The losses of `sharpness` and `mean_isotropy` on a space of dimension at least three are the
three-dimensional losses with the identity block κᵢ I appended on the extra coordinates Z. This
file checks the hypotheses of the block theorem for these extended fields along the orbit
t ↦ (γ t, 0): the field commutes with id × R for every linear isometry R of Z, it is smooth near
the orbit (all gradients are strictly clipped there), so the time-T map is differentiable at
(γ 0, 0), and the extra coordinates contract by a factor θ < 1 over one period near (γ 0, 0).
-/

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The clipping rule is smooth at every strictly clipped vector, where C_c(g) = c g / ‖g‖ on a
neighbourhood of g. -/
theorem clip_contDiffAt {n : WithTop ℕ∞} {c : ℝ} (hc : 0 < c) {g : E} (h : c < ‖g‖) :
    ContDiffAt ℝ n (clip c) g := by
  have hg : g ≠ 0 := norm_pos_iff.mp (hc.trans h)
  have h1 : ContDiffAt ℝ n (fun y : E => (c * ‖y‖⁻¹) • y) g :=
    (contDiffAt_const.mul ((contDiffAt_norm ℝ hg).inv (norm_ne_zero_iff.mpr hg))).smul
      contDiffAt_id
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with y hy
  rw [clip_of_ge hy.le, div_eq_mul_inv]

/-- The field of equation (1) for quadratic losses with self-adjoint Hessians is smooth at every
point w where all gradients uᵢ + Aᵢ w are strictly clipped. -/
theorem quadratic_flow_contDiffAt [CompleteSpace E] {n : WithTop ℕ∞} {ι : Type*} [Fintype ι]
    {c : ℝ} (hc : 0 < c) {u : ι → E} {A : ι → E →L[ℝ] E} (hA : ∀ i, IsSelfAdjoint (A i))
    {w : E} (hw : ∀ i, c < ‖u i + A i w‖) :
    ContDiffAt ℝ n (clippedFlow c fun i => quadraticLoss (u i) (A i)) w := by
  have hg : ∀ i, _root_.gradient (quadraticLoss (u i) (A i)) = fun v => u i + A i v :=
    fun i => quadraticLoss_gradient (hA i) (u i)
  have he : (clippedFlow c fun i => quadraticLoss (u i) (A i)) =
      fun v => -∑ i, (1 / (Fintype.card ι : ℝ)) • clip c (u i + A i v) := by
    funext v
    simp only [clippedFlow, weightedField, hg]
  rw [he]
  refine (ContDiffAt.sum fun i _ => ?_).neg
  exact ((clip_contDiffAt hc (hw i)).comp w
    (contDiffAt_const.add (A i).contDiff.contDiffAt)).const_smul (1 / (Fintype.card ι : ℝ))

/-- The field of equation (1) is bounded by the cap: ‖G(w)‖ ≤ c. -/
theorem clippedFlow_norm_le [CompleteSpace E] {ι : Type*} [Fintype ι] [Nonempty ι] {c : ℝ}
    (hc : 0 < c) (f : ι → E → ℝ) (w : E) : ‖clippedFlow c f w‖ ≤ c := by
  rw [clippedFlow, norm_neg]
  refine weightedField_norm_le hc (fun _ => by positivity) ?_ _ w
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one_div_cancel (by exact_mod_cast Fintype.card_ne_zero)]

end General

/-- Along a flow of a field bounded by c, ‖Φ t w - w‖ ≤ c t for t ≥ 0. -/
theorem flow_norm_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → E}
    {c : ℝ} (hF : ∀ w, ‖F w‖ ≤ c) {Φ : ℝ → E → E}
    (hΦ : ∀ t w, HasDerivAt (fun s => Φ s w) (F (Φ t w)) t) (h0 : ∀ w, Φ 0 w = w) (w : E)
    {t : ℝ} (ht : 0 ≤ t) : ‖Φ t w - w‖ ≤ c * t := by
  have h := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_deriv_le
    (f := fun s => Φ s w) (C := c) (fun s _ => (hΦ s w).differentiableAt)
    (fun s _ => by rw [(hΦ s w).deriv]; exact hF _) (left_mem_Icc.mpr ht)
    (right_mem_Icc.mpr ht)
  rwa [h0, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht] at h

section Model

variable {X Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

omit [InnerProductSpace ℝ X] [CompleteSpace X] [CompleteSpace Z] in
/-- A linear isometry R of the second factor does not change the 2-norm on X × Z:
‖(x, R z)‖ = ‖(x, z)‖. -/
theorem norm_toLp_isometry (R : Z ≃ₗᵢ[ℝ] Z) (x : X) (z : Z) :
    ‖toLp 2 (x, R z)‖ = ‖toLp 2 (x, z)‖ := by
  rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
  simp [R.norm_map]

/-- Symmetry of the extended field: for every linear isometry R of Z onto Z the field of
equation (1) for the extended losses `quadraticLoss (uᵢ, 0) (Aᵢ ⊕ κᵢ I)` commutes with id × R,
G̃(x, R z) = (G̃(x, z)₁, R G̃(x, z)₂). -/
theorem model_flow_isometry {ι : Type*} [Fintype ι] (c : ℝ) {u : ι → X} {A : ι → X →L[ℝ] X}
    (hA : ∀ i, IsSelfAdjoint (A i)) (κ : ι → ℝ) (R : Z ≃ₗᵢ[ℝ] Z) (w : WithLp 2 (X × Z)) :
    clippedFlow c (fun i => quadraticLoss (toLp 2 (u i, (0 : Z))) (blockOp (A i) (κ i)))
        (toLp 2 (w.fst, R w.snd)) =
      toLp 2 ((clippedFlow c (fun i => quadraticLoss (toLp 2 (u i, (0 : Z)))
          (blockOp (A i) (κ i))) w).fst,
        R (clippedFlow c (fun i => quadraticLoss (toLp 2 (u i, (0 : Z)))
          (blockOp (A i) (κ i))) w).snd) := by
  have hn : ∀ i, ‖toLp 2 (u i + A i w.fst, κ i • R w.snd)‖ =
      ‖toLp 2 (u i + A i w.fst, κ i • w.snd)‖ := fun i => by
    rw [show κ i • R w.snd = R (κ i • w.snd) from (map_smul R _ _).symm, norm_toLp_isometry]
  refine withLp_prod_ext ?_ ?_
  · simp only [WithLp.toLp_fst]
    rw [model_flow_fst c hA κ, model_flow_fst c hA κ]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, hn]
  · simp only [WithLp.toLp_snd]
    rw [model_flow_snd c hA κ, model_flow_snd c hA κ]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, hn, map_smul]

/-- The extended field is smooth at every point w = (x, z) where all gradients uᵢ + Aᵢ x of the
original losses are strictly clipped (then so are the extended gradients (uᵢ + Aᵢ x, κᵢ z)). -/
theorem model_flow_contDiffAt {n : WithTop ℕ∞} {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c)
    {u : ι → X} {A : ι → X →L[ℝ] X} (hA : ∀ i, IsSelfAdjoint (A i)) (κ : ι → ℝ)
    {w : WithLp 2 (X × Z)} (hw : ∀ i, c < ‖u i + A i w.fst‖) :
    ContDiffAt ℝ n (clippedFlow c fun i => quadraticLoss (toLp 2 (u i, (0 : Z)))
      (blockOp (A i) (κ i))) w := by
  refine quadratic_flow_contDiffAt hc (fun i => blockOp_selfAdjoint (hA i) (κ i)) fun i => ?_
  have h : toLp 2 (u i, (0 : Z)) + blockOp (A i) (κ i) w =
      toLp 2 (u i + A i w.fst, κ i • w.snd) := by
    rw [blockOp_apply, ← WithLp.toLp_add, Prod.mk_add_mk, zero_add]
  rw [h]
  refine (hw i).trans_le ?_
  simpa using WithLp.norm_fst_le (x := toLp 2 (u i + A i w.fst, κ i • w.snd))

/-- Decay of the extra coordinates for the extended field with all κᵢ > 0: for every flow Φ,
every point w₀ and every time T > 0 there is θ ∈ [0, 1) with ‖(Φ T w)₂‖ ≤ θ ‖w₂‖ for all w near
w₀. Explicitly θ = exp(-s₀ T), where s₀ > 0 bounds the rate σ from below on the ball of radius
‖w₀‖ + 1 + c T; this ball contains Φ t w for 0 ≤ t ≤ T and ‖w - w₀‖ < 1, since the field is
bounded by c. -/
theorem model_decay {ι : Type*} [Fintype ι] [Nonempty ι] {c : ℝ} (hc : 0 < c) {u : ι → X}
    {A : ι → X →L[ℝ] X} (hA : ∀ i, IsSelfAdjoint (A i)) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i)
    {Φ : ℝ → WithLp 2 (X × Z) → WithLp 2 (X × Z)}
    (hΦ : ∀ t w, HasDerivAt (fun s => Φ s w) (clippedFlow c (fun i =>
      quadraticLoss (toLp 2 (u i, (0 : Z))) (blockOp (A i) (κ i))) (Φ t w)) t)
    (hΦ0 : ∀ w, Φ 0 w = w) (w₀ : WithLp 2 (X × Z)) {T : ℝ} (hT : 0 < T) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ᶠ w in 𝓝 w₀, ‖(Φ T w).snd‖ ≤ θ * ‖w.snd‖ := by
  obtain ⟨s₀, hs₀, hσ⟩ := model_rate_lower (Z := Z) hc u A hκ (‖w₀‖ + 1 + c * T)
  refine ⟨Real.exp (-(s₀ * T)), (Real.exp_pos _).le,
    Real.exp_lt_one_iff.mpr (by nlinarith), ?_⟩
  filter_upwards [Metric.ball_mem_nhds w₀ one_pos] with w hw
  have hw1 : ‖w - w₀‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hw
  have hb : ∀ t ∈ Icc 0 T, ‖Φ t w‖ ≤ ‖w₀‖ + 1 + c * T := fun t ht => by
    have h1 := flow_norm_sub_le (fun v => clippedFlow_norm_le hc _ v) hΦ hΦ0 w ht.1
    have h2 : ‖Φ t w‖ ≤ ‖Φ t w - w‖ + (‖w - w₀‖ + ‖w₀‖) := by
      calc ‖Φ t w‖ = ‖(Φ t w - w) + ((w - w₀) + w₀)‖ := by
            rw [sub_add_cancel, sub_add_cancel]
        _ ≤ ‖Φ t w - w‖ + (‖w - w₀‖ + ‖w₀‖) :=
            (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    nlinarith [mul_le_mul_of_nonneg_left ht.2 hc.le]
  have h := snd_decay (model_flow_snd c hA κ) (δ := fun s => Φ s w) (fun t => hΦ t w) hT.le
    fun t ht => hσ _ (hb t ht)
  simp only [hΦ0, sub_zero] at h
  rw [mul_comm]
  exact h

/-- Hypotheses of the block theorem for the extended field along t ↦ (γ t, 0). Let X and Z be
finite-dimensional, let γ solve the original equation x' = G(x), let all gradients uᵢ + Aᵢ x be
strictly clipped on the ball ‖x‖ < R of X, and let ‖γ t‖ ≤ r < R for 0 ≤ t ≤ T, T > 0. Then for
every flow Φ of the extended field (all κᵢ > 0) the time-T map is differentiable at (γ 0, 0),
and there is θ ∈ [0, 1) with ‖(Φ T w)₂‖ ≤ θ ‖w₂‖ for all w near (γ 0, 0). -/
theorem model_time_map [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z] {ι : Type*} [Fintype ι]
    [Nonempty ι] {c : ℝ} (hc : 0 < c) {u : ι → X} {A : ι → X →L[ℝ] X}
    (hA : ∀ i, IsSelfAdjoint (A i)) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i)
    {Φ : ℝ → WithLp 2 (X × Z) → WithLp 2 (X × Z)}
    (hΦ : ∀ t w, HasDerivAt (fun s => Φ s w) (clippedFlow c (fun i =>
      quadraticLoss (toLp 2 (u i, (0 : Z))) (blockOp (A i) (κ i))) (Φ t w)) t)
    (hΦ0 : ∀ w, Φ 0 w = w) {γ : ℝ → X}
    (hγ : ∀ t, HasDerivAt γ (clippedFlow c (fun i => quadraticLoss (u i) (A i)) (γ t)) t)
    {r R T : ℝ} (hr : r < R) (hT : 0 < T) (hsat : ∀ x : X, ‖x‖ < R → ∀ i, c < ‖u i + A i x‖)
    (hball : ∀ t ∈ Icc 0 T, ‖γ t‖ ≤ r) :
    DifferentiableAt ℝ (Φ T) (toLp 2 (γ 0, (0 : Z))) ∧ ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧
      ∀ᶠ w in 𝓝 (toLp 2 (γ 0, (0 : Z))), ‖(Φ T w).snd‖ ≤ θ * ‖w.snd‖ := by
  have hF := quadratic_flow_lipschitz (u := fun i => toLp 2 (u i, (0 : Z))) hc
    fun i => blockOp_selfAdjoint (Z := Z) (hA i) (κ i)
  have hl : ∀ T : ℝ, ∃ K : ℝ≥0, ∀ t ∈ Icc (-T) T, LipschitzWith K ((fun _ : ℝ =>
      clippedFlow c fun i => quadraticLoss (toLp 2 (u i, (0 : Z))) (blockOp (A i) (κ i))) t) :=
    fun _ => ⟨_, fun _ _ => hF⟩
  have hmod : ∀ t, HasDerivAt (fun s => toLp 2 (γ s, (0 : Z))) (clippedFlow c (fun i =>
      quadraticLoss (toLp 2 (u i, (0 : Z))) (blockOp (A i) (κ i))) (toLp 2 (γ t, 0))) t :=
    fun t => by
      have h1 := (WithLp.prodContinuousLinearEquiv 2 ℝ X Z).symm.hasFDerivAt.comp_hasDerivAt t
        ((hγ t).prodMk (hasDerivAt_const t (0 : Z)))
      rw [model_flow_zero c hA κ]
      exact h1
  have htraj : ∀ t, Φ t (toLp 2 (γ 0, (0 : Z))) = toLp 2 (γ t, 0) := fun t =>
    congrFun (ode_unique hl (fun s => hΦ s _) hmod (t₀ := 0) (by rw [hΦ0])) t
  have hsm : ContDiffOn ℝ 1 (clippedFlow c fun i => quadraticLoss (toLp 2 (u i, (0 : Z)))
      (blockOp (A i) (κ i))) (Metric.ball 0 R) := fun w hw => by
    have h1 : ‖w.fst‖ < R := (WithLp.norm_fst_le (x := w)).trans_lt (mem_ball_zero_iff.mp hw)
    exact (model_flow_contDiffAt hc hA κ (hsat _ h1)).contDiffWithinAt
  obtain ⟨D, -, hD, -⟩ := ball_flow_hasFDerivAt hF hΦ hΦ0 hsm hr hT.le fun t ht => by
    rw [htraj, mem_closedBall_zero_iff, WithLp.norm_toLp_fst]
    exact hball t ht
  exact ⟨hD.differentiableAt, model_decay hc hA hκ hΦ hΦ0 _ hT⟩

/-- The extended orbit is hyperbolic. Let X and Z be finite-dimensional and let γ be both an
attracting periodic orbit and a hyperbolic attracting periodic orbit, with period T, of the
field of equation (1) for the quadratic losses ⟪uᵢ, x⟫ + ½ ⟪x, Aᵢ x⟫ on X (self-adjoint Aᵢ).
Let all gradients uᵢ + Aᵢ x be strictly clipped on the ball ‖x‖ < R and let ‖γ t‖ ≤ r < R for
all t. Then for all κᵢ > 0 the curve t ↦ (γ t, 0) is both an attracting periodic orbit and a
hyperbolic attracting periodic orbit of the field of equation (1) for the extended losses
(x, z) ↦ ⟪uᵢ, x⟫ + ½ ⟪x, Aᵢ x⟫ + ½ κᵢ ‖z‖² on X × Z. -/
theorem model_hyperbolic [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z] {ι : Type*}
    [Fintype ι] [Nonempty ι] {c : ℝ} (hc : 0 < c) {u : ι → X} {A : ι → X →L[ℝ] X}
    (hA : ∀ i, IsSelfAdjoint (A i)) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) {γ : ℝ → X} {T : ℝ}
    (hatt : AttractingPeriodicOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T)
    (hhyp : HyperbolicAttractingOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T)
    {r R : ℝ} (hr : r < R) (hsat : ∀ x : X, ‖x‖ < R → ∀ i, c < ‖u i + A i x‖)
    (hball : ∀ t, ‖γ t‖ ≤ r) :
    AttractingPeriodicOrbit (clippedFlow c fun i => quadraticLoss (toLp 2 (u i, (0 : Z)))
        (blockOp (A i) (κ i))) (fun t => toLp 2 (γ t, (0 : Z))) T ∧
      HyperbolicAttractingOrbit (clippedFlow c fun i => quadraticLoss (toLp 2 (u i, (0 : Z)))
        (blockOp (A i) (κ i))) (fun t => toLp 2 (γ t, (0 : Z))) T := by
  have hF := quadratic_flow_lipschitz (u := fun i => toLp 2 (u i, (0 : Z))) hc
    fun i => blockOp_selfAdjoint (Z := Z) (hA i) (κ i)
  choose Φ hΦ using fun w => (ode_lipschitz_existsUnique hF w).exists
  obtain ⟨hd, θ, hθ0, hθ1, hdec⟩ := model_time_map hc hA hκ (Φ := fun t w => Φ w t)
    (fun t w => (hΦ w).2 t) (fun w => (hΦ w).1) hatt.2.1 hr hatt.1 hsat fun t _ => hball t
  exact ⟨model_attracting hc hA hκ hatt, block_hyperbolic hF (fun t w => (hΦ w).2 t)
    (fun w => (hΦ w).1) (model_flow_zero c hA κ) (model_flow_isometry c hA κ) hhyp hd hθ0 hθ1
    hdec⟩

end Model

/-- Pulling a hyperbolic attracting periodic orbit back by a linear isometry L : E → M onto M:
the orbit L⁻¹ ∘ γ of the pulled-back field v ↦ L⁻¹ F(L v) is hyperbolic in the spectrum form. -/
theorem hyperbolic_conj {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [FiniteDimensional ℝ M] (L : E ≃ₗᵢ[ℝ] M) {F : M → M} {γ : ℝ → M} {T : ℝ}
    (h : HyperbolicAttractingOrbit F γ T) :
    HyperbolicAttractingOrbit (fun v => L.symm (F (L v))) (fun t => L.symm (γ t)) T :=
  hyperbolic_map L.symm.toContinuousLinearEquiv (fun x => by simp) h

section Eight

/-- On the Euclidean ball ‖v‖ ≤ 2η every gradient uᵢ + Aᵢ v of the eight losses is strictly
clipped at cap c: its norm exceeds c. -/
theorem eight_saturated {c η : ℝ} (hc : 0 < c) (hη : 0 ≤ η) (hcap : η ≤ cap) (i : Fin 8)
    {v : V ℝ} (hv : ‖v‖ ≤ 2 * η) : c < ‖eightU c i + eightA c η i v‖ := by
  have hg : eightU c i + eightA c η i v =
      (2 * c) • toLp 2 (sampleGrad η (frameIndex i) (ofLp v)) := by
    rw [← (tenLoss_gradient c η 0 0).1 (frameIndex i) v]
    show _ = _root_.gradient (quadraticLoss (eightU c i) (eightA c η i)) v
    rw [quadraticLoss_gradient (eightA_selfAdjoint c η i)]
  have hs := wide_saturated hη hcap (ofLp v) hv (frameIndex i)
  have hl : length3 (sampleGrad η (frameIndex i) (ofLp v)) =
      ‖toLp 2 (sampleGrad η (frameIndex i) (ofLp v))‖ := rfl
  rw [hg, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * c), ← hl]
  nlinarith

/-- The orbit of `eight_orbit_hyperbolic` lies in the Euclidean ball of radius η: the field of
equation (1) for the eight losses on ℝ³ has a periodic orbit γ with period T that is both an
attracting periodic orbit and a hyperbolic attracting periodic orbit in the spectrum form, with
‖γ t‖ ≤ η for all t. -/
theorem eight_orbit_ball {c η : ℝ} (hc : 0 < c) (hη : 0 < η) (hcap : η ≤ cap) :
    ∃ γ T, AttractingPeriodicOrbit
        (clippedFlow c fun i => quadraticLoss (eightU c i) (eightA c η i)) γ T ∧
      HyperbolicAttractingOrbit
        (clippedFlow c fun i => quadraticLoss (eightU c i) (eightA c η i)) γ T ∧
      ∀ t, ‖γ t‖ ≤ η := by
  obtain ⟨γ, T, hT, hhyp, hA, ⟨ρ, hρ, htube⟩, hatt, -⟩ := eight_hyperbolic hη hcap hc
  obtain ⟨L, hL⟩ : ∃ L : Coord ≃L[ℝ] V ℝ, ⇑L = toLp 2 :=
    ⟨(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm, rfl⟩
  have hhyp' := hyperbolic_map L (fun x => by rw [hL]; exact eight_flow c η x) hhyp
  rw [hL] at hhyp'
  obtain ⟨-, hd, hp, hmin, -⟩ := hhyp
  refine ⟨fun t => toLp 2 (γ t), T, attracting_of_coord (eight_flow c η) hT hd hp hmin hρ htube
    (C := η * Real.log 5 + 2 * (η ^ 3 / 1000)) (r := η ^ 2 * c / 600) (by positivity)
    fun δ hδ hN t ht => ?_, hhyp', fun t => (hA t).2.2⟩
  obtain ⟨s, hs⟩ := hatt δ hδ hN t ht
  refine ⟨s, hs.trans ?_⟩
  have h3 : |δ 0 2| ≤ η ^ 3 / 1000 := hN.2.2
  rw [show η ^ 2 * c / 600 * t = η ^ 2 * c * t / 600 by ring]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-- The eight extended losses (x, z) ↦ ⟪uᵢ, x⟫ + ½ ⟪x, Aᵢ x⟫ + c ‖z‖² on ℝ³ × Z (Hessian Aᵢ ⊕ 2c I),
Z finite-dimensional: the field of equation (1) has a periodic orbit γ with period T that is both
an attracting periodic orbit and a hyperbolic attracting periodic orbit in the spectrum form. It
is the orbit of `eight_orbit_ball` times {0}. -/
theorem eight_model_hyperbolic {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] {c η : ℝ} (hc : 0 < c) (hη : 0 < η) (hcap : η ≤ cap) :
    ∃ γ T, AttractingPeriodicOrbit (clippedFlow c fun i =>
        quadraticLoss (toLp 2 (eightU c i, (0 : Z))) (blockOp (eightA c η i) (2 * c))) γ T ∧
      HyperbolicAttractingOrbit (clippedFlow c fun i =>
        quadraticLoss (toLp 2 (eightU c i, (0 : Z))) (blockOp (eightA c η i) (2 * c))) γ T := by
  obtain ⟨γ, T, hatt, hhyp, hball⟩ := eight_orbit_ball hc hη hcap
  exact ⟨_, T, model_hyperbolic hc (fun i => eightA_selfAdjoint c η i) (fun _ => by positivity)
    hatt hhyp (r := η) (R := 2 * η) (by linarith)
    (fun x hx i => eight_saturated hc hη.le hcap i hx.le) hball⟩

end Eight

section DimHyp

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `sharpness_of_isometry` with hyperbolicity: for the eight losses `blockU`, `blockA` on E with
η = `etaFor B`, for any linear isometry L : E → ℝ³ × Z onto, the field of equation (1) has a
periodic orbit that is both an attracting periodic orbit and a hyperbolic attracting periodic
orbit in the spectrum form, and all other conclusions of `sharpness_of_isometry` hold. -/
theorem sharpness_hyperbolic_of_isometry (L : E ≃ₗᵢ[ℝ] WithLp 2 (V ℝ × Z)) {B c : ℝ}
    (hB : K < B) (hc : 0 < c) :
    (∀ i, IsSelfAdjoint (blockA L c (etaFor B) i) ∧ ∀ x, fderiv ℝ (_root_.gradient
      (quadraticLoss (blockU L c i) (blockA L c (etaFor B) i))) x = blockA L c (etaFor B) i) ∧
    (∃ m > 0, ∀ i, StrongConvexOn univ m
      (quadraticLoss (blockU L c i) (blockA L c (etaFor B) i))) ∧
    (∀ i μ, Module.End.HasEigenvalue (blockA L c (etaFor B) i : E →ₗ[ℝ] E) μ → 0 < μ) ∧
    (∀ i μ ν, Module.End.HasEigenvalue (blockA L c (etaFor B) i : E →ₗ[ℝ] E) μ →
      Module.End.HasEigenvalue (blockA L c (etaFor B) i : E →ₗ[ℝ] E) ν → μ < B * ν) ∧
    (∃ γ T, AttractingPeriodicOrbit
        (clippedFlow c fun i => quadraticLoss (blockU L c i) (blockA L c (etaFor B) i)) γ T ∧
      HyperbolicAttractingOrbit
        (clippedFlow c fun i => quadraticLoss (blockU L c i) (blockA L c (etaFor B) i)) γ T) ∧
    ∃ x₀, (∀ x, x ≠ x₀ →
        (1 / 8 : ℝ) * ∑ i, quadraticLoss (blockU L c i) (blockA L c (etaFor B) i) x₀ <
        (1 / 8 : ℝ) * ∑ i, quadraticLoss (blockU L c i) (blockA L c (etaFor B) i) x) ∧
      clippedFlow c (fun i => quadraticLoss (blockU L c i) (blockA L c (etaFor B) i)) x₀ = 0 := by
  obtain ⟨hη, hcap, -, -, -⟩ := condition_budget hB
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := sharpness_of_isometry L hB hc
  obtain ⟨γ, T, hatt, hhyp⟩ := eight_model_hyperbolic (Z := Z) hc hη hcap
  have hF : (clippedFlow c fun i => quadraticLoss (blockU L c i) (blockA L c (etaFor B) i)) =
      fun v => L.symm (clippedFlow c (fun i => quadraticLoss (toLp 2 (eightU c i, (0 : Z)))
        (blockOp (eightA c (etaFor B) i) (2 * c))) (L v)) :=
    funext (clippedFlow_conj L c fun i => blockOp_selfAdjoint (eightA_selfAdjoint c _ i) _)
  refine ⟨h1, h2, h3, h4, ?_, h6⟩
  rw [hF]
  exact ⟨_, T, attracting_conj L hatt, hyperbolic_conj L hhyp⟩

end DimHyp

/-- Theorem 1(2) in every dimension at least three with hyperbolicity in the spectrum form. For
every finite-dimensional real inner product space E with dim E ≥ 3, every B > K = 5 + 4√2 and
every cap c > 0 there are eight quadratic losses fᵢ(v) = ⟪uᵢ, v⟫ + ½ ⟪v, Aᵢ v⟫ on E with all the
properties of `sharpness` (self-adjoint Hessians, strong convexity, positive eigenvalues with
condition numbers below B, equilibrium at the strict minimizer of the mean loss), such that the
field of equation (1) with equal weights 1/8 has a periodic orbit γ with period T that is both an
attracting periodic orbit and a hyperbolic attracting periodic orbit in the spectrum form. The
losses are those of `sharpness`. -/
theorem sharpness_hyperbolic {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : 3 ≤ Module.finrank ℝ E) {B c : ℝ} (hB : K < B) (hc : 0 < c) :
    ∃ (u : Fin 8 → E) (A : Fin 8 → E →L[ℝ] E),
      (∀ i, IsSelfAdjoint (A i) ∧
        ∀ x, fderiv ℝ (_root_.gradient (quadraticLoss (u i) (A i))) x = A i) ∧
      (∃ m > 0, ∀ i, StrongConvexOn univ m (quadraticLoss (u i) (A i))) ∧
      (∀ i μ, Module.End.HasEigenvalue (A i : E →ₗ[ℝ] E) μ → 0 < μ) ∧
      (∀ i μ ν, Module.End.HasEigenvalue (A i : E →ₗ[ℝ] E) μ →
        Module.End.HasEigenvalue (A i : E →ₗ[ℝ] E) ν → μ < B * ν) ∧
      (∃ γ T, AttractingPeriodicOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T ∧
        HyperbolicAttractingOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T) ∧
      ∃ x₀, (∀ x, x ≠ x₀ → (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x₀ <
          (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x) ∧
        clippedFlow c (fun i => quadraticLoss (u i) (A i)) x₀ = 0 := by
  obtain ⟨L⟩ := exists_model_isometry hE
  exact ⟨_, _, sharpness_hyperbolic_of_isometry L hB hc⟩

/-- Theorem 1(2) on ℝ^d for every d ≥ 3 with hyperbolicity in the spectrum form
(`sharpness_hyperbolic` for E = `EuclideanSpace ℝ (Fin d)`). -/
theorem sharpness_euclidean_hyperbolic {d : ℕ} (hd : 3 ≤ d) {B c : ℝ} (hB : K < B)
    (hc : 0 < c) :
    ∃ (u : Fin 8 → EuclideanSpace ℝ (Fin d))
      (A : Fin 8 → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
      (∀ i, IsSelfAdjoint (A i) ∧
        ∀ x, fderiv ℝ (_root_.gradient (quadraticLoss (u i) (A i))) x = A i) ∧
      (∃ m > 0, ∀ i, StrongConvexOn univ m (quadraticLoss (u i) (A i))) ∧
      (∀ i μ, Module.End.HasEigenvalue
        (A i : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) μ → 0 < μ) ∧
      (∀ i μ ν, Module.End.HasEigenvalue
          (A i : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) μ →
        Module.End.HasEigenvalue
          (A i : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ν → μ < B * ν) ∧
      (∃ γ T, AttractingPeriodicOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T ∧
        HyperbolicAttractingOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T) ∧
      ∃ x₀, (∀ x, x ≠ x₀ → (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x₀ <
          (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x) ∧
        clippedFlow c (fun i => quadraticLoss (u i) (A i)) x₀ = 0 :=
  sharpness_hyperbolic (by rw [finrank_euclideanSpace_fin]; exact hd) hB hc

end Clipping
