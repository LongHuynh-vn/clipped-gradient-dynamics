module

public import Clipping.Block

@[expose] public section
noncomputable section
namespace Clipping
open WithLp Set Filter
open scoped Topology NNReal RealInnerProductSpace

section Field

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The field of equation (1) is 1-Lipschitz in the gradients:
‖G(w) - G(w')‖ ≤ ∑ᵢ (1 / card ι) ‖∇fᵢ(w) - ∇fᵢ(w')‖. -/
theorem clippedFlow_norm_sub {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c) (f : ι → E → ℝ)
    (w w' : E) :
    ‖clippedFlow c f w - clippedFlow c f w'‖ ≤ ∑ i, 1 / (Fintype.card ι : ℝ) *
      ‖_root_.gradient (f i) w - _root_.gradient (f i) w'‖ := by
  simp only [clippedFlow, weightedField, neg_sub_neg, ← Finset.sum_sub_distrib, ← smul_sub]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h := (clip_lipschitz hc).dist_le_mul (_root_.gradient (f i) w') (_root_.gradient (f i) w)
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul] at h
  rwa [norm_sub_rev (_root_.gradient (f i) w)]

/-- For self-adjoint Hessians the field of equation (1) of the quadratic losses ⟪uᵢ, v⟫ +
½ ⟪v, Aᵢ v⟫ is globally Lipschitz with constant ∑ᵢ ‖Aᵢ‖. -/
theorem quadratic_flow_lipschitz {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c) {u : ι → E}
    {A : ι → E →L[ℝ] E} (hA : ∀ i, IsSelfAdjoint (A i)) :
    LipschitzWith (Real.toNNReal (∑ i, ‖A i‖))
      (clippedFlow c fun i => quadraticLoss (u i) (A i)) := by
  have hg : ∀ i, _root_.gradient (quadraticLoss (u i) (A i)) = fun v => u i + A i v :=
    fun i => quadraticLoss_gradient (hA i) (u i)
  refine LipschitzWith.of_dist_le' fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm]
  refine (clippedFlow_norm_sub hc _ x y).trans ?_
  simp only [hg]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have e : u i + A i x - (u i + A i y) = A i (x - y) := by rw [map_sub]; abel
  rw [e]
  have hn : 1 / (Fintype.card ι : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩)]
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  calc 1 / (Fintype.card ι : ℝ) * ‖A i (x - y)‖ ≤ 1 * (‖A i‖ * ‖x - y‖) :=
        mul_le_mul hn ((A i).le_opNorm _) (norm_nonneg _) zero_le_one
    _ = ‖A i‖ * ‖x - y‖ := one_mul _

end Field

section Model

variable {X Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

/-- The block operator A ⊕ κ I on X × Z with the 2-norm, (x, z) ↦ (A x, κ z). -/
def blockOp (A : X →L[ℝ] X) (κ : ℝ) : WithLp 2 (X × Z) →L[ℝ] WithLp 2 (X × Z) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ X Z).symm.toContinuousLinearMap ∘L
    (A.prodMap (κ • ContinuousLinearMap.id ℝ Z)) ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℝ X Z).toContinuousLinearMap

omit [CompleteSpace X] [CompleteSpace Z] in
/-- The block operator acts as (x, z) ↦ (A x, κ z). -/
theorem blockOp_apply (A : X →L[ℝ] X) (κ : ℝ) (w : WithLp 2 (X × Z)) :
    blockOp A κ w = toLp 2 (A w.fst, κ • w.snd) := rfl

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Z]
  [InnerProductSpace ℝ Z] [CompleteSpace Z] in
/-- Two points of X × Z with the same components are equal. -/
theorem withLp_prod_ext {v w : WithLp 2 (X × Z)} (h1 : v.fst = w.fst) (h2 : v.snd = w.snd) :
    v = w :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

/-- For self-adjoint A the block operator A ⊕ κ I is self-adjoint. -/
theorem blockOp_selfAdjoint {A : X →L[ℝ] X} (hA : IsSelfAdjoint A) (κ : ℝ) :
    IsSelfAdjoint (blockOp (Z := Z) A κ) := by
  have hs : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫ := fun x y => hA.isSymmetric x y
  refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun v w => ?_
  show ⟪blockOp A κ v, w⟫ = ⟪v, blockOp A κ w⟫
  simp only [blockOp_apply, WithLp.prod_inner_apply, WithLp.ofLp_fst,
    WithLp.ofLp_snd, real_inner_smul_left, real_inner_smul_right, hs]

omit [CompleteSpace X] [CompleteSpace Z] in
/-- If m ‖x‖² ≤ ⟪x, A x⟫ for all x and m ≤ κ, then m ‖w‖² ≤ ⟪w, (A ⊕ κ I) w⟫ for all w. -/
theorem blockOp_inner_lower {A : X →L[ℝ] X} {m κ : ℝ} (hA : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪x, A x⟫)
    (hκ : m ≤ κ) (w : WithLp 2 (X × Z)) : m * ‖w‖ ^ 2 ≤ ⟪w, blockOp A κ w⟫ := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp only [blockOp_apply, WithLp.prod_inner_apply, WithLp.ofLp_fst,
    WithLp.ofLp_snd, real_inner_smul_right, real_inner_self_eq_norm_sq]
  nlinarith [hA w.fst, mul_le_mul_of_nonneg_right hκ (sq_nonneg ‖w.snd‖)]

omit [CompleteSpace X] [CompleteSpace Z] in
/-- Every eigenvalue of A ⊕ κ I is an eigenvalue of A or equals κ. -/
theorem blockOp_eigenvalue {A : X →L[ℝ] X} {κ μ : ℝ}
    (h : Module.End.HasEigenvalue (blockOp (Z := Z) A κ :
      WithLp 2 (X × Z) →ₗ[ℝ] WithLp 2 (X × Z)) μ) :
    Module.End.HasEigenvalue (A : X →ₗ[ℝ] X) μ ∨ μ = κ := by
  obtain ⟨w, hw⟩ := h.exists_hasEigenvector
  have hw0 : w ≠ 0 := (Module.End.hasEigenvector_iff.mp hw).2
  have hav : blockOp A κ w = μ • w := hw.apply_eq_smul
  have h1 : A w.fst = μ • w.fst := by simpa [blockOp_apply] using congrArg WithLp.fst hav
  have h2 : κ • w.snd = μ • w.snd := by simpa [blockOp_apply] using congrArg WithLp.snd hav
  by_cases hx : w.fst = 0
  · right
    have hz : w.snd ≠ 0 := fun hz => hw0 (withLp_prod_ext (by simp [hx]) (by simp [hz]))
    have h3 : (κ - μ) • w.snd = 0 := by rw [sub_smul, h2, sub_self]
    rcases smul_eq_zero.mp h3 with h4 | h4
    · linarith [sub_eq_zero.mp h4]
    · exact absurd h4 hz
  · left
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr h1, hx⟩)

/-- The gradient of the extended loss (x, z) ↦ ⟪u, x⟫ + ½ ⟪x, A x⟫ + ½ κ ‖z‖², written
`quadraticLoss (u, 0) (A ⊕ κ I)`, is (u + A x, κ z). -/
theorem blockLoss_gradient {A : X →L[ℝ] X} (hA : IsSelfAdjoint A) (u : X) (κ : ℝ)
    (w : WithLp 2 (X × Z)) :
    _root_.gradient (quadraticLoss (toLp 2 (u, (0 : Z))) (blockOp A κ)) w =
      toLp 2 (u + A w.fst, κ • w.snd) := by
  rw [quadraticLoss_gradient (blockOp_selfAdjoint hA κ)]
  show toLp 2 (u, 0) + toLp 2 (A w.fst, κ • w.snd) = _
  rw [← WithLp.toLp_add, Prod.mk_add_mk, zero_add]

omit [CompleteSpace X] [CompleteSpace Z] in
/-- Clipping a vector (g, 0) clips g: C_c(g, 0) = (C_c(g), 0). -/
theorem clip_block (c : ℝ) (g : X) : clip c (toLp 2 (g, (0 : Z))) = toLp 2 (clip c g, 0) := by
  rw [clip, clip, WithLp.norm_toLp_fst, ← WithLp.toLp_smul, Prod.smul_mk, smul_zero]

/-- The field of equation (1) for the extended losses `quadraticLoss (uᵢ, 0) (Aᵢ ⊕ κᵢ I)` is
-∑ᵢ (1 / card ι) tᵢ gᵢ with gᵢ = (uᵢ + Aᵢ x, κᵢ z) and tᵢ = c / max c ‖gᵢ‖. -/
theorem model_flow_apply {ι : Type*} [Fintype ι] (c : ℝ) {u : ι → X} {A : ι → X →L[ℝ] X}
    (hA : ∀ i, IsSelfAdjoint (A i)) (κ : ι → ℝ) (w : WithLp 2 (X × Z)) :
    clippedFlow c (fun i => quadraticLoss (toLp 2 (u i, (0 : Z))) (blockOp (A i) (κ i))) w =
      -∑ i, (1 / (Fintype.card ι : ℝ)) •
        ((c / max c ‖toLp 2 (u i + A i w.fst, κ i • w.snd)‖) •
          toLp 2 (u i + A i w.fst, κ i • w.snd)) := by
  have hg : ∀ i, _root_.gradient (quadraticLoss (toLp 2 (u i, (0 : Z))) (blockOp (A i) (κ i))) w =
      toLp 2 (u i + A i w.fst, κ i • w.snd) := fun i => blockLoss_gradient (hA i) (u i) (κ i) w
  simp only [clippedFlow, weightedField, hg, clip]

/-- First component of the extended field: -∑ᵢ (1 / card ι) tᵢ (uᵢ + Aᵢ x). -/
theorem model_flow_fst {ι : Type*} [Fintype ι] (c : ℝ) {u : ι → X} {A : ι → X →L[ℝ] X}
    (hA : ∀ i, IsSelfAdjoint (A i)) (κ : ι → ℝ) (w : WithLp 2 (X × Z)) :
    (clippedFlow c (fun i => quadraticLoss (toLp 2 (u i, (0 : Z))) (blockOp (A i) (κ i))) w).fst =
      -∑ i, (1 / (Fintype.card ι : ℝ)) •
        ((c / max c ‖toLp 2 (u i + A i w.fst, κ i • w.snd)‖) • (u i + A i w.fst)) := by
  have h := congrArg (WithLp.fstL 2 ℝ X Z) (model_flow_apply c (u := u) hA κ w)
  simp only [map_neg, map_sum, map_smul, WithLp.fstL_apply, WithLp.toLp_fst] at h
  exact h

/-- Second component of the extended field: -σ(w) z with
σ(w) = ∑ᵢ (1 / card ι) (c / max c ‖gᵢ‖) κᵢ, where gᵢ = (uᵢ + Aᵢ x, κᵢ z) is the gradient of
the i-th extended loss at w = (x, z). This is the exact equation of the extra coordinates,
at every point and not only along the orbit. -/
theorem model_flow_snd {ι : Type*} [Fintype ι] (c : ℝ) {u : ι → X} {A : ι → X →L[ℝ] X}
    (hA : ∀ i, IsSelfAdjoint (A i)) (κ : ι → ℝ) (w : WithLp 2 (X × Z)) :
    (clippedFlow c (fun i => quadraticLoss (toLp 2 (u i, (0 : Z))) (blockOp (A i) (κ i))) w).snd =
      -(∑ i, 1 / (Fintype.card ι : ℝ) *
        (c / max c ‖toLp 2 (u i + A i w.fst, κ i • w.snd)‖ * κ i)) • w.snd := by
  have h := congrArg (WithLp.sndL 2 ℝ X Z) (model_flow_apply c (u := u) hA κ w)
  simp only [map_neg, map_sum, map_smul, WithLp.sndL_apply, WithLp.toLp_snd, smul_smul] at h
  rw [h, neg_smul, Finset.sum_smul]
  simp only [mul_assoc]

/-- On X × {0} the extended field is the field of the original losses:
G̃(x, 0) = (G(x), 0). -/
theorem model_flow_zero {ι : Type*} [Fintype ι] (c : ℝ) {u : ι → X} {A : ι → X →L[ℝ] X}
    (hA : ∀ i, IsSelfAdjoint (A i)) (κ : ι → ℝ) (x : X) :
    clippedFlow c (fun i => quadraticLoss (toLp 2 (u i, (0 : Z))) (blockOp (A i) (κ i)))
      (toLp 2 (x, 0)) = toLp 2 (clippedFlow c (fun i => quadraticLoss (u i) (A i)) x, 0) := by
  have hg : ∀ i, _root_.gradient (quadraticLoss (u i) (A i)) = fun v => u i + A i v :=
    fun i => quadraticLoss_gradient (hA i) (u i)
  refine withLp_prod_ext ?_ ?_
  · rw [model_flow_fst c hA κ]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, smul_zero, WithLp.norm_toLp_fst, clippedFlow,
      weightedField, hg, clip]
  · rw [model_flow_snd c hA κ]
    simp

/-- Away from X × {0} the first component of the extended field differs from the original
field by at most (∑ᵢ |κᵢ|) ‖z‖. -/
theorem model_flow_fst_sub {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c) {u : ι → X}
    {A : ι → X →L[ℝ] X} (hA : ∀ i, IsSelfAdjoint (A i)) (κ : ι → ℝ) (w : WithLp 2 (X × Z)) :
    ‖(clippedFlow c (fun i => quadraticLoss (toLp 2 (u i, (0 : Z))) (blockOp (A i) (κ i))) w).fst -
      clippedFlow c (fun i => quadraticLoss (u i) (A i)) w.fst‖ ≤ (∑ i, |κ i|) * ‖w.snd‖ := by
  have hg : ∀ i v, _root_.gradient (quadraticLoss (toLp 2 (u i, (0 : Z))) (blockOp (A i) (κ i)))
      v = toLp 2 (u i + A i v.fst, κ i • v.snd) :=
    fun i v => blockLoss_gradient (hA i) (u i) (κ i) v
  have e : clippedFlow c (fun i => quadraticLoss (u i) (A i)) w.fst =
      (clippedFlow c (fun i => quadraticLoss (toLp 2 (u i, (0 : Z))) (blockOp (A i) (κ i)))
        (toLp 2 (w.fst, 0))).fst := by
    rw [model_flow_zero c hA κ]
    rfl
  rw [e, ← WithLp.sub_fst]
  refine (WithLp.norm_fst_le (x := _)).trans ((clippedFlow_norm_sub hc _ _ _).trans ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have e2 : _root_.gradient (quadraticLoss (toLp 2 (u i, (0 : Z))) (blockOp (A i) (κ i))) w -
      _root_.gradient (quadraticLoss (toLp 2 (u i, (0 : Z))) (blockOp (A i) (κ i)))
        (toLp 2 (w.fst, 0)) = toLp 2 (0, κ i • w.snd) := by
    rw [hg, hg]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, smul_zero]
    rw [← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self, sub_zero]
  rw [e2, WithLp.norm_toLp_snd, norm_smul, Real.norm_eq_abs]
  have hn : 1 / (Fintype.card ι : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩)]
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  calc 1 / (Fintype.card ι : ℝ) * (|κ i| * ‖w.snd‖) ≤ 1 * (|κ i| * ‖w.snd‖) :=
        mul_le_mul_of_nonneg_right hn (by positivity)
    _ = |κ i| * ‖w.snd‖ := one_mul _

omit [CompleteSpace X] [CompleteSpace Z] in
/-- The rate σ(w) = ∑ᵢ (1 / card ι) (c / max c ‖gᵢ‖) κᵢ of the second component is at least a
positive constant on every ball when all κᵢ are positive. -/
theorem model_rate_lower {ι : Type*} [Fintype ι] [Nonempty ι] {c : ℝ} (hc : 0 < c)
    (u : ι → X) (A : ι → X →L[ℝ] X) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) (R : ℝ) :
    ∃ s₀ > 0, ∀ w : WithLp 2 (X × Z), ‖w‖ ≤ R → s₀ ≤ ∑ i, 1 / (Fintype.card ι : ℝ) *
      (c / max c ‖toLp 2 (u i + A i w.fst, κ i • w.snd)‖ * κ i) := by
  refine ⟨∑ i, 1 / (Fintype.card ι : ℝ) *
      (c / max c (‖u i‖ + (‖A i‖ + |κ i|) * R) * κ i),
    Finset.sum_pos (fun i _ => by
      have : 0 < max c (‖u i‖ + (‖A i‖ + |κ i|) * R) := lt_max_of_lt_left hc
      have := hκ i
      positivity) Finset.univ_nonempty, fun w hw => Finset.sum_le_sum fun i _ => ?_⟩
  have hx : ‖w.fst‖ ≤ R := (WithLp.norm_fst_le (x := w)).trans hw
  have hz : ‖w.snd‖ ≤ R := (WithLp.norm_snd_le (x := w)).trans hw
  have hg : ‖toLp 2 (u i + A i w.fst, κ i • w.snd)‖ ≤ ‖u i‖ + (‖A i‖ + |κ i|) * R := by
    have h1 := block_norm_le (toLp 2 (u i + A i w.fst, κ i • w.snd))
    simp only [WithLp.toLp_fst, WithLp.toLp_snd] at h1
    have h2 := norm_add_le (u i) (A i w.fst)
    have h3 := (A i).le_opNorm w.fst
    rw [norm_smul, Real.norm_eq_abs] at h1
    nlinarith [norm_nonneg (A i), abs_nonneg (κ i), norm_nonneg w.snd]
  have hm : c / max c (‖u i‖ + (‖A i‖ + |κ i|) * R) ≤
      c / max c ‖toLp 2 (u i + A i w.fst, κ i • w.snd)‖ :=
    div_le_div_of_nonneg_left hc.le (lt_max_of_lt_left hc) (max_le_max le_rfl hg)
  have := hκ i
  gcongr

/-- Contracting block for clipped quadratic losses. If the field of equation (1) for the
quadratic losses ⟪uᵢ, x⟫ + ½ ⟪x, Aᵢ x⟫ on X (self-adjoint Aᵢ) has an attracting periodic
orbit γ with period T, then for any κᵢ > 0 the field of equation (1) for the extended losses
(x, z) ↦ ⟪uᵢ, x⟫ + ½ ⟪x, Aᵢ x⟫ + ½ κᵢ ‖z‖² on X × Z has the attracting periodic orbit
t ↦ (γ(t), 0) with the same period. -/
theorem model_attracting {ι : Type*} [Fintype ι] [Nonempty ι] {c : ℝ} (hc : 0 < c)
    {u : ι → X} {A : ι → X →L[ℝ] X} (hA : ∀ i, IsSelfAdjoint (A i)) {κ : ι → ℝ}
    (hκ : ∀ i, 0 < κ i) {γ : ℝ → X} {T : ℝ}
    (horb : AttractingPeriodicOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T) :
    AttractingPeriodicOrbit
      (clippedFlow c fun i => quadraticLoss (toLp 2 (u i, (0 : Z))) (blockOp (A i) (κ i)))
      (fun t => toLp 2 (γ t, (0 : Z))) T :=
  block_attracting (quadratic_flow_lipschitz hc hA) horb
    (Finset.sum_nonneg fun i _ => abs_nonneg (κ i)) (model_flow_zero c hA κ)
    (model_flow_fst_sub hc hA κ) (model_flow_snd c hA κ)
    (fun w => Finset.sum_nonneg fun i _ => by
      have : 0 < max c ‖toLp 2 (u i + A i w.fst, κ i • w.snd)‖ := lt_max_of_lt_left hc
      have := hκ i
      positivity)
    (model_rate_lower hc u A hκ)

omit [CompleteSpace X] [CompleteSpace Z] in
/-- The mean of eight block operators with the same κ is the block operator of the mean:
(1/8) ∑ᵢ (Aᵢ ⊕ κ I) = ((1/8) ∑ᵢ Aᵢ) ⊕ κ I. -/
theorem blockOp_mean (A : Fin 8 → X →L[ℝ] X) (κ : ℝ) :
    (1 / 8 : ℝ) • ∑ i, blockOp (Z := Z) (A i) κ = blockOp ((1 / 8 : ℝ) • ∑ i, A i) κ := by
  refine ContinuousLinearMap.ext fun w => ?_
  simp only [smul_apply, sum_apply, blockOp_apply]
  rw [← WithLp.toLp_sum, ← WithLp.toLp_smul]
  congr 1
  refine Prod.ext ?_ ?_
  · simp [Prod.fst_sum]
  · simp only [Prod.smul_snd, Prod.snd_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
    norm_num

omit [CompleteSpace X] [CompleteSpace Z] in
/-- Balancing a block operator: 5λ I - 4 (H ⊕ κ I) = (5λ I - 4 H) ⊕ (5λ - 4κ) I. -/
theorem blockOp_balance (H : X →L[ℝ] X) (κ l : ℝ) :
    balanceOp (blockOp (Z := Z) H κ) l = blockOp (balanceOp H l) (5 * l - 4 * κ) := by
  refine ContinuousLinearMap.ext fun w => withLp_prod_ext ?_ ?_ <;>
    simp only [balanceOp, sub_apply, smul_apply, ContinuousLinearMap.id_apply, blockOp_apply,
      WithLp.sub_fst, WithLp.smul_fst, WithLp.toLp_fst, WithLp.sub_snd, WithLp.smul_snd,
      WithLp.toLp_snd, sub_smul, smul_smul]

end Model

section Transport

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup M] [InnerProductSpace ℝ M]

/-- The operator L⁻¹ A L on E for a linear isometry L : E → M onto M. -/
def conjOp (L : E ≃ₗᵢ[ℝ] M) (A : M →L[ℝ] M) : E →L[ℝ] E :=
  (L.symm.toContinuousLinearEquiv : M →L[ℝ] E) ∘L A ∘L (L.toContinuousLinearEquiv : E →L[ℝ] M)

/-- `conjOp L A` acts as v ↦ L⁻¹ (A (L v)). -/
theorem conjOp_apply (L : E ≃ₗᵢ[ℝ] M) (A : M →L[ℝ] M) (v : E) :
    conjOp L A v = L.symm (A (L v)) := rfl

/-- Pulling a quadratic loss back by a linear isometry: the loss with linear term L⁻¹ u and
Hessian L⁻¹ A L at v is the original loss at L v. -/
theorem quadraticLoss_conj (L : E ≃ₗᵢ[ℝ] M) (u : M) (A : M →L[ℝ] M) (v : E) :
    quadraticLoss (L.symm u) (conjOp L A) v = quadraticLoss u A (L v) := by
  rw [quadraticLoss, quadraticLoss, conjOp_apply, ← L.inner_map_map (L.symm u) v,
    ← L.inner_map_map v, L.apply_symm_apply, L.apply_symm_apply]

/-- ⟪v, L⁻¹ A L v⟫ = ⟪L v, A (L v)⟫. -/
theorem conjOp_inner (L : E ≃ₗᵢ[ℝ] M) (A : M →L[ℝ] M) (v : E) :
    ⟪v, conjOp L A v⟫ = ⟪L v, A (L v)⟫ := by
  rw [conjOp_apply, ← L.inner_map_map v, L.apply_symm_apply]

/-- L⁻¹ A L is self-adjoint when A is. -/
theorem conjOp_selfAdjoint [CompleteSpace E] [CompleteSpace M] (L : E ≃ₗᵢ[ℝ] M)
    {A : M →L[ℝ] M} (hA : IsSelfAdjoint A) : IsSelfAdjoint (conjOp L A) := by
  have hs : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫ := fun x y => hA.isSymmetric x y
  refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun v w => ?_
  show ⟪conjOp L A v, w⟫ = ⟪v, conjOp L A w⟫
  rw [conjOp_apply, conjOp_apply, ← L.inner_map_map (L.symm _) w, L.apply_symm_apply, hs,
    ← L.inner_map_map v (L.symm _), L.apply_symm_apply]

/-- Every eigenvalue of L⁻¹ A L is an eigenvalue of A. -/
theorem conjOp_eigenvalue (L : E ≃ₗᵢ[ℝ] M) {A : M →L[ℝ] M} {μ : ℝ}
    (h : Module.End.HasEigenvalue (conjOp L A : E →ₗ[ℝ] E) μ) :
    Module.End.HasEigenvalue (A : M →ₗ[ℝ] M) μ := by
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  have hv0 : v ≠ 0 := (Module.End.hasEigenvector_iff.mp hv).2
  have hav : conjOp L A v = μ • v := hv.apply_eq_smul
  have h1 : A (L v) = μ • L v := by
    have h2 := congrArg L hav
    rwa [conjOp_apply, L.apply_symm_apply, map_smul] at h2
  have h3 : L v ≠ 0 := fun h4 => hv0 (L.map_eq_zero_iff.mp h4)
  exact Module.End.hasEigenvalue_of_hasEigenvector
    (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr h1, h3⟩)

/-- Clipping commutes with linear isometries. -/
theorem clip_isometry (L : M ≃ₗᵢ[ℝ] E) (c : ℝ) (g : M) : clip c (L g) = L (clip c g) := by
  rw [clip, clip, L.norm_map, map_smul]

/-- The field of equation (1) for the pulled-back quadratic losses is the pulled-back field. -/
theorem clippedFlow_conj [CompleteSpace E] [CompleteSpace M] (L : E ≃ₗᵢ[ℝ] M) {ι : Type*}
    [Fintype ι] (c : ℝ) {u : ι → M} {A : ι → M →L[ℝ] M} (hA : ∀ i, IsSelfAdjoint (A i))
    (v : E) :
    clippedFlow c (fun i => quadraticLoss (L.symm (u i)) (conjOp L (A i))) v =
      L.symm (clippedFlow c (fun i => quadraticLoss (u i) (A i)) (L v)) := by
  have hg1 : ∀ i, _root_.gradient (quadraticLoss (L.symm (u i)) (conjOp L (A i))) =
      fun w => L.symm (u i) + conjOp L (A i) w :=
    fun i => quadraticLoss_gradient (conjOp_selfAdjoint L (hA i)) _
  have hg2 : ∀ i, _root_.gradient (quadraticLoss (u i) (A i)) = fun w => u i + A i w :=
    fun i => quadraticLoss_gradient (hA i) _
  simp only [clippedFlow, weightedField, hg1, hg2, conjOp_apply, ← map_add, clip_isometry,
    map_neg, map_sum, map_smul]

/-- Pulling an attracting periodic orbit back by a linear isometry L : E → M onto M. -/
theorem attracting_conj (L : E ≃ₗᵢ[ℝ] M) {F : M → M} {γ : ℝ → M} {T : ℝ}
    (h : AttractingPeriodicOrbit F γ T) :
    AttractingPeriodicOrbit (fun v => L.symm (F (L v))) (fun t => L.symm (γ t)) T := by
  obtain ⟨hT, hd, hp, hmin, ρ, hρ, C, r, hr, hatt⟩ := h
  have hn : ∀ x y, ‖L x - y‖ = ‖x - L.symm y‖ := fun x y => by
    rw [← L.norm_map (x - L.symm y), map_sub, L.apply_symm_apply]
  refine ⟨hT, fun t => ?_, fun t => ?_, fun t ht h => hmin t ht (L.symm.injective h), ρ, hρ, C,
    r, hr, fun δ hδ h0 t ht => ?_⟩
  · have h1 := (L.symm.toContinuousLinearEquiv : M →L[ℝ] E).hasFDerivAt.comp_hasDerivAt t (hd t)
    show HasDerivAt (fun t => L.symm (γ t)) (L.symm (F (L (L.symm (γ t))))) t
    rw [L.apply_symm_apply]
    exact h1
  · show L.symm (γ (t + T)) = L.symm (γ t)
    rw [hp t]
  · have hδ' : ∀ t, HasDerivAt (fun s => L (δ s)) (F (L (δ t))) t := fun t => by
      have h1 := (L.toContinuousLinearEquiv : E →L[ℝ] M).hasFDerivAt.comp_hasDerivAt t (hδ t)
      have e : F (L (δ t)) =
          (L.toContinuousLinearEquiv : E →L[ℝ] M) (L.symm (F (L (δ t)))) :=
        (L.apply_symm_apply _).symm
      rw [e]
      exact h1
    obtain ⟨s, hs⟩ := h0
    obtain ⟨s', hs'⟩ := hatt _ hδ' ⟨s, by rw [hn]; exact hs⟩ t ht
    exact ⟨s', by rw [← hn]; exact hs'⟩

/-- The conjugate of a sum is the sum of the conjugates, and balancing commutes with
conjugation: 5λ I - 4 (1/8) ∑ᵢ L⁻¹ Aᵢ L = L⁻¹ (5λ I - 4 (1/8) ∑ᵢ Aᵢ) L. -/
theorem conjOp_balance (L : E ≃ₗᵢ[ℝ] M) {ι : Type*} [Fintype ι] (A : ι → M →L[ℝ] M) (l : ℝ) :
    balanceOp ((1 / 8 : ℝ) • ∑ i, conjOp L (A i)) l =
      conjOp L (balanceOp ((1 / 8 : ℝ) • ∑ i, A i) l) := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp [balanceOp, conjOp_apply, map_sum]

/-- A finite-dimensional real inner product space of dimension at least three is isometric to
ℝ³ × ℝ^(dim - 3) with the 2-norm. -/
theorem exists_model_isometry [FiniteDimensional ℝ E] (h : 3 ≤ Module.finrank ℝ E) :
    Nonempty (E ≃ₗᵢ[ℝ] WithLp 2 (V ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 3)))) :=
  ⟨(stdOrthonormalBasis ℝ E).equiv ((EuclideanSpace.basisFun (Fin 3) ℝ).prod
    (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E - 3)) ℝ))
    ((finCongr (by omega : Module.finrank ℝ E = 3 + (Module.finrank ℝ E - 3))).trans
      finSumFinEquiv.symm)⟩

end Transport

end Clipping
