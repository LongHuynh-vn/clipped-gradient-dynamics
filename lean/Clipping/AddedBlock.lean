module

public import Clipping.HyperbolicDimTen

@[expose] public section
noncomputable section
namespace Clipping
open WithLp Set Filter Polynomial
open scoped Topology NNReal RealInnerProductSpace

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  {ι : Type*} [Fintype ι] {c : ℝ} {u : ι → E} {A : ι → E →L[ℝ] E} {κ : ι → ℝ}

/-- Damping rate on the zero slice in the strictly saturated region. -/
def addedRate (c : ℝ) (u : ι → E) (A : ι → E →L[ℝ] E) (κ : ι → ℝ) (x : E) : ℝ :=
  ∑ i, 1 / (Fintype.card ι : ℝ) * (c / ‖u i + A i x‖ * κ i)

/-- The fundamental scalar solution, normalized at zero. -/
def blockFactor (σ : ℝ → ℝ) (t : ℝ) : ℝ := Real.exp (-(∫ s in (0)..t, σ s))

theorem blockFactor_deriv {σ : ℝ → ℝ} (h : Continuous σ) (t : ℝ) :
    HasDerivAt (blockFactor σ) (blockFactor σ t * -σ t) t :=
  (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt).neg.exp

theorem blockFactor_range {σ : ℝ → ℝ} (h : Continuous σ) (hp : ∀ t, 0 < σ t)
    {T : ℝ} (hT : 0 < T) : blockFactor σ T ∈ Ioo (0 : ℝ) 1 :=
  ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr
    (intervalIntegral.integral_pos hT h.continuousOn (fun t _ => (hp t).le)
      ⟨0, left_mem_Icc.mpr hT.le, hp 0⟩))⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ Z]

/-- Every added direction, including each extra basis vector, has the same rate. -/
theorem added_field_deriv (hc : 0 < c) (hA : ∀ i, IsSelfAdjoint (A i))
    (κ : ι → ℝ) {x : E} (hs : ∀ i, c < ‖u i + A i x‖) (z : Z) :
    fderiv ℝ (clippedFlow c fun i => quadraticLoss (toLp 2 (u i, (0 : Z)))
      (blockOp (A i) (κ i))) (toLp 2 (x, 0)) (toLp 2 (0, z)) =
        (-addedRate c u A κ x) • toLp 2 ((0 : E), z) := by
  let g := fun i => _root_.gradient (quadraticLoss (toLp 2 (u i, (0 : Z)))
    (blockOp (A i) (κ i)))
  have hg (i) : g i (toLp 2 (x, 0)) = toLp 2 (u i + A i x, 0) := by
    simp [g, blockLoss_gradient (hA i)]
  have hs' (i) : c < ‖g i (toLp 2 (x, 0))‖ := by
    rw [hg, WithLp.norm_toLp_fst]
    exact hs i
  have hd (i) : HasFDerivAt (g i) (blockOp (A i) (κ i)) (toLp 2 (x, 0)) := by
    unfold g
    rw [quadraticLoss_gradient (blockOp_selfAdjoint (hA i) (κ i))]
    exact (blockOp (Z := Z) (A i) (κ i)).hasFDerivAt.const_add _
  have h := (weightedField_hasFDerivAt (fun _ => 1 / (Fintype.card ι : ℝ))
    hc hd (fun i => (hs' i).ne')).neg
  rw [show (clippedFlow c fun i => quadraticLoss (toLp 2 (u i, (0 : Z)))
      (blockOp (A i) (κ i))) = -weightedField (fun _ => 1 / (Fintype.card ι : ℝ)) c g
      from rfl, h.fderiv, show ∀ L : WithLp 2 (E × Z) →L[ℝ] WithLp 2 (E × Z),
        (-L) (toLp 2 (0, z)) = -(L (toLp 2 (0, z))) from fun _ => rfl,
      sum_apply,
      addedRate, neg_smul, Finset.sum_smul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ite_eq_left (hs' i), smul_apply, ContinuousLinearMap.comp_apply, hg,
    clipDeriv_apply, blockOp_apply]
  have hi : ⟪toLp 2 ((0 : E), κ i • z), toLp 2 (u i + A i x, (0 : Z))⟫ = 0 := by
    simp [WithLp.prod_inner_apply]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, map_zero, Q, real_inner_smul_right,
    hi, mul_zero, zero_smul, sub_zero, WithLp.norm_toLp_fst]
  rw [show toLp 2 ((0 : E), κ i • z) = κ i • toLp 2 ((0 : E), z) by
    rw [← WithLp.toLp_smul, Prod.smul_mk, smul_zero], smul_smul, smul_smul, mul_assoc]

/-- Uniqueness with the initial time fixed at zero. -/
theorem follow_flow {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {F : Y → Y} {K : ℝ≥0} (hF : LipschitzWith K F) {Φ : ℝ → Y → Y}
    (hd : ∀ t x, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t) (h0 : ∀ x, Φ 0 x = x)
    {γ : ℝ → Y} (hg : ∀ t, HasDerivAt γ (F (γ t)) t) (t : ℝ) : Φ t (γ 0) = γ t :=
  congrFun ((ode_lipschitz_existsUnique hF (γ 0)).unique
    ⟨h0 _, fun s => hd s _⟩ ⟨rfl, hg⟩) t

/-- Transverse factors, with n copies of the extra multiplier. -/
def transversePoly (μ ν lam : ℝ) (n : ℕ) : ℝ[X] :=
  (X - C μ) * (X - C ν) * (X - C lam) ^ n

/-- A periodic orbit with the exact real factorization and regularity for a section. -/
structure FactoredCycle (F : E → E) (γ : ℝ → E) (T μ ν lam : ℝ) (n : ℕ) : Prop where
  att : AttractingPeriodicOrbit F γ T
  lip : ∃ K : ℝ≥0, LipschitzWith K F
  bound : ∃ b : ℝ, ∀ x, ‖F x‖ ≤ b
  smooth : ∃ r R : ℝ, r < R ∧ (∀ t, ‖γ t‖ ≤ r) ∧ ContDiffOn ℝ 1 F (Metric.ball 0 R)
  rates : μ ∈ Ioo (0 : ℝ) 1 ∧ ν ∈ Ioo (0 : ℝ) 1 ∧ lam ∈ Ioo (0 : ℝ) 1
  mono : ∃ Φ : ℝ → E → E, (∀ x, Φ 0 x = x) ∧
    (∀ t x, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t) ∧
    ∃ D : E →L[ℝ] E, HasFDerivAt (Φ T) D (γ 0) ∧
      LinearMap.charpoly (D : E →ₗ[ℝ] E) = (X - C 1) * transversePoly μ ν lam n

/-- Factorization in the whole space, including the zero-dimensional extra block. -/
theorem added_cycle [Nonempty ι] (hc : 0 < c) (hA : ∀ i, IsSelfAdjoint (A i))
    (hκ : ∀ i, 0 < κ i) {γ : ℝ → E} {T μ ν r R : ℝ}
    (ha : AttractingPeriodicOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T)
    (hr : r < R) (hb : ∀ t, ‖γ t‖ ≤ r)
    (hs : ∀ x : E, ‖x‖ < R → ∀ i, c < ‖u i + A i x‖)
    (hm : μ ∈ Ioo (0 : ℝ) 1) (hn : ν ∈ Ioo (0 : ℝ) 1)
    {Ψ : ℝ → E → E} (h0 : ∀ x, Ψ 0 x = x)
    (hd : ∀ t x, HasDerivAt (fun s => Ψ s x)
      (clippedFlow c (fun i => quadraticLoss (u i) (A i)) (Ψ t x)) t)
    {D : E →L[ℝ] E} (hD : HasFDerivAt (Ψ T) D (γ 0))
    (hp : LinearMap.charpoly (D : E →ₗ[ℝ] E) = (X - C 1) * ((X - C μ) * (X - C ν))) :
    FactoredCycle (clippedFlow c fun i => quadraticLoss (toLp 2 (u i, (0 : Z)))
      (blockOp (A i) (κ i))) (fun t => toLp 2 (γ t, (0 : Z))) T μ ν
      (Real.exp (-(∫ s in (0)..T, addedRate c u A κ (γ s)))) (Module.finrank ℝ Z) := by
  let F := clippedFlow c fun i => quadraticLoss (toLp 2 (u i, (0 : Z))) (blockOp (A i) (κ i))
  have hl : LipschitzWith _ F := quadratic_flow_lipschitz hc
    fun i => blockOp_selfAdjoint (Z := Z) (hA i) (κ i)
  have he := model_attracting (Z := Z) hc hA hκ ha
  have sm : ContDiffOn ℝ 1 F (Metric.ball 0 R) := fun w hw =>
    (model_flow_contDiffAt hc hA κ (hs _ ((WithLp.norm_fst_le (x := w)).trans_lt
      (mem_ball_zero_iff.mp hw)))).contDiffWithinAt
  have hg : Continuous γ := continuous_iff_continuousAt.mpr fun t => (ha.2.1 t).continuousAt
  let σ := fun t => addedRate c u A κ (γ t)
  have hs' (t : ℝ) (i : ι) := hs _ ((hb t).trans_lt hr) i
  have hσ : Continuous σ := by
    refine continuous_finsetSum _ fun i _ => continuous_const.mul
      ((continuous_const.div (continuous_const.add ((A i).continuous.comp hg)).norm ?_).mul
        continuous_const)
    exact fun t => (hc.trans (hs' t i)).ne'
  have hpos (t : ℝ) : 0 < σ t := by
    refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
    have := hc.trans (hs' t i)
    have := hκ i
    positivity
  obtain ⟨Φ, hΦ0, hΦ⟩ : ∃ Φ : ℝ → WithLp 2 (E × Z) → WithLp 2 (E × Z),
      (∀ w, Φ 0 w = w) ∧ ∀ t w, HasDerivAt (fun s => Φ s w) (F (Φ t w)) t := by
    choose φ hφ using fun w => (ode_lipschitz_existsUnique hl w).exists
    exact ⟨fun t w => φ w t, fun w => (hφ w).1, fun t w => (hφ w).2 t⟩
  have ht (t : ℝ) : Φ t (toLp 2 (γ 0, (0 : Z))) = toLp 2 (γ t, 0) :=
    follow_flow hl hΦ hΦ0 he.2.1 t
  obtain ⟨J, -, hJ, hv⟩ := ball_flow_hasFDerivAt hl hΦ hΦ0 sm hr (x₀ := toLp 2 (γ 0, 0))
    ha.1.le fun t _ => by
      rw [ht, mem_closedBall_zero_iff, WithLp.norm_toLp_fst]
      exact hb t
  refine ⟨he, ⟨_, hl⟩, ⟨c, clippedFlow_norm_le hc _⟩,
    ⟨r, R, hr, fun t => by simpa only [WithLp.norm_toLp_fst] using hb t, sm⟩,
    ⟨hm, hn, blockFactor_range hσ hpos ha.1⟩, Φ, hΦ0, hΦ, J, hJ, ?_⟩
  have hf := block_fderiv_fst hl hΦ hΦ0 hd h0 (model_flow_zero c hA κ) hD hJ
  have hz (z : Z) : J (toLp 2 (0, z)) = toLp 2 (0, blockFactor σ T • z) := by
    have hvz := hv (fun t => blockFactor σ t • toLp 2 (0, z)) fun t _ => by
      rw [ht, map_smul, show fderiv ℝ F (toLp 2 (γ t, (0 : Z))) (toLp 2 (0, z)) =
        (-σ t) • toLp 2 (0, z) from added_field_deriv hc hA κ (hs' t) z, smul_smul]
      exact (blockFactor_deriv hσ t).smul_const _
    rw [show blockFactor σ 0 = 1 by simp [blockFactor], one_smul,
      ← WithLp.toLp_smul, Prod.smul_mk, smul_zero] at hvz
    exact hvz
  have heq : J = blockMap D (blockFactor σ T • ContinuousLinearMap.id ℝ Z) := by
    refine ContinuousLinearMap.ext fun w => ?_
    have split : toLp 2 (w.fst, (0 : Z)) + toLp 2 ((0 : E), w.snd) = w := by
      rw [← WithLp.toLp_add, Prod.mk_add_mk, add_zero, zero_add]
      rfl
    conv_lhs => rw [← split, map_add, hf, hz, ← WithLp.toLp_add, Prod.mk_add_mk,
      add_zero, zero_add]
    rfl
  rw [heq, blockMap_charpoly, scalar_charpoly, hp, mul_assoc]
  rfl

end Clipping
