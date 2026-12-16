module

public import Clipping.TenLossMain

@[expose] public section
noncomputable section
namespace Clipping
open Matrix WithLp Set Filter
open scoped Topology NNReal RealInnerProductSpace

/-- The quadratic loss v ↦ ⟪u, v⟫ + ½ ⟪v, A v⟫ on the Euclidean space. -/
def quadLoss (u : V ℝ) (A : V ℝ →L[ℝ] V ℝ) (v : V ℝ) : ℝ := ⟪u, v⟫ + 1 / 2 * ⟪v, A v⟫

/-- A quadratic loss is smooth. -/
theorem quadLoss_contDiff (u : V ℝ) (A : V ℝ →L[ℝ] V ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (quadLoss u A) :=
  (contDiff_const.inner ℝ contDiff_id).add
    (contDiff_const.mul (contDiff_id.inner ℝ A.contDiff))

/-- For a self-adjoint A the quadratic loss v ↦ ⟪u, v⟫ + ½ ⟪v, A v⟫ has gradient u + A v. -/
theorem quadLoss_gradient {A : V ℝ →L[ℝ] V ℝ} (hA : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) (u : V ℝ) :
    _root_.gradient (quadLoss u A) = fun v => u + A v := by
  refine gradient_eq fun v => ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun w : V ℝ => ⟪u, w⟫) (innerSL ℝ u) v := (innerSL ℝ u).hasFDerivAt
  have h2 := ((hasFDerivAt_id v).inner ℝ A.hasFDerivAt).const_mul (1 / 2 : ℝ)
  refine HasFDerivAt.congr_fderiv (f := quadLoss u A) (h1.add h2) ?_
  ext w
  simp [InnerProductSpace.toDual_apply_apply]
  linarith [hA v w, real_inner_comm (A v) w]

/-- The mean Hessian 2c H̄ of the eight losses after cap scaling is symmetric. -/
theorem tenMean_hermitian (c η : ℝ) : ((2 * c) • meanConj (H η)).IsHermitian := by
  rw [mean_hessian]
  refine Matrix.IsHermitian.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]

/-- B_bal is self-adjoint. -/
theorem tenB_symm (c η l : ℝ) (v w : V ℝ) : ⟪tenB c η l v, w⟫ = ⟪v, tenB c η l w⟫ := by
  have h : (toEuclideanLin (tenBal c η l)).IsSymmetric :=
    isSymmetric_toEuclideanLin_iff.mpr (balance_hermitian (tenMean_hermitian c η) l)
  exact h v w

/-- The Hessian U_p H_η U_pᵀ of a seed loss as a continuous linear map, multiplied by 2c. -/
def seedB (c η : ℝ) (p : Frame) : V ℝ →L[ℝ] V ℝ :=
  (2 * c) • toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (frame p * H η * (frame p)ᵀ)

/-- The Hessian of a seed loss is self-adjoint. -/
theorem seedB_symm (c η : ℝ) (p : Frame) (v w : V ℝ) :
    ⟪seedB c η p v, w⟫ = ⟪v, seedB c η p w⟫ := by
  have hH : (frame p * H η * (frame p)ᵀ).IsHermitian := by
    have h := isHermitian_mul_mul_conjTranspose (frame p) (hermitian_H η)
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  have h : (toEuclideanLin (frame p * H η * (frame p)ᵀ)).IsSymmetric :=
    isSymmetric_toEuclideanLin_iff.mpr hH
  have e : ∀ u, seedB c η p u =
      (2 * c) • toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (frame p * H η * (frame p)ᵀ) u := fun u =>
    rfl
  rw [e, e, real_inner_smul_left, real_inner_smul_right]
  exact congrArg _ (h v w)

/-- The ten losses of Theorem 1(3) after cap scaling, all with weight 1/10: for a frame p the seed
loss multiplied by 2c, v ↦ 2c (⟪U_p u, v⟫ + ½ ⟪v, U_p H_η U_pᵀ v⟫), and the pair
v ↦ ½ vᵀ B_bal v ± M v₃. -/
def tenLoss (c η l M : ℝ) : Frame ⊕ Fin 2 → V ℝ → ℝ
  | Sum.inl p => quadLoss ((2 * c) • toLp 2 (frame p *ᵥ seed.ofLp)) (seedB c η p)
  | Sum.inr i => quadLoss (![M, -M] i • tenAxis) (tenB c η l)

/-- The two added losses are ½ vᵀ B_bal v + M v₃ and ½ vᵀ B_bal v - M v₃. -/
theorem tenLoss_pair (c η l M : ℝ) (v : V ℝ) :
    tenLoss c η l M (Sum.inr 0) v = 1 / 2 * ⟪v, tenB c η l v⟫ + M * v 2 ∧
    tenLoss c η l M (Sum.inr 1) v = 1 / 2 * ⟪v, tenB c η l v⟫ - M * v 2 := by
  simp only [tenLoss, quadLoss, tenAxis, real_inner_smul_left, EuclideanSpace.inner_single_left,
    Matrix.cons_val_zero, Matrix.cons_val_one, map_one, one_mul]
  constructor <;> ring

/-- Gradients of the ten losses: 2c g_p(v) for the seed losses, where g_p is the sample gradient,
and B_bal v ± M e₃ for the pair. -/
theorem tenLoss_gradient (c η l M : ℝ) :
    (∀ p (v : V ℝ), _root_.gradient (tenLoss c η l M (Sum.inl p)) v =
      (2 * c) • toLp 2 (sampleGrad η p v.ofLp)) ∧
    (∀ v : V ℝ, _root_.gradient (tenLoss c η l M (Sum.inr 0)) v = tenB c η l v + M • tenAxis) ∧
    (∀ v : V ℝ, _root_.gradient (tenLoss c η l M (Sum.inr 1)) v = tenB c η l v - M • tenAxis) := by
  refine ⟨fun p v => ?_, fun v => ?_, fun v => ?_⟩
  · show _root_.gradient (quadLoss _ (seedB c η p)) v = _
    rw [quadLoss_gradient (seedB_symm c η p)]
    ext i
    simp [seedB, sampleGrad, mulVec_add, mulVec_mulVec, Matrix.mul_assoc]
  · show _root_.gradient (quadLoss _ (tenB c η l)) v = _
    rw [quadLoss_gradient (tenB_symm c η l)]
    simp [add_comm]
  · show _root_.gradient (quadLoss _ (tenB c η l)) v = _
    rw [quadLoss_gradient (tenB_symm c η l)]
    simp [neg_smul, sub_eq_add_neg, add_comm]

/-- Theorem 1(3), identification with equation (1): the ten losses are smooth, and the ten-loss
field is the right side -∑ᵢ (1/10) C_c(∇fᵢ) of equation (1) for them, with cap c and equal
weights 1/10 summing to one. -/
theorem tenloss_equation (c η l M : ℝ) :
    (∀ i, ContDiff ℝ 2 (tenLoss c η l M i)) ∧ (∀ _ : Frame ⊕ Fin 2, (0 : ℝ) ≤ 1 / 10) ∧
    ∑ _ : Frame ⊕ Fin 2, (1 / 10 : ℝ) = 1 ∧
    ∀ x : Coord, tenFlow c η l M x = (-weightedField (fun _ : Frame ⊕ Fin 2 => (1 / 10 : ℝ)) c
      (fun i => _root_.gradient (tenLoss c η l M i)) (toLp 2 x)).ofLp := by
  obtain ⟨hp, h0, h1⟩ := tenLoss_gradient c η l M
  refine ⟨fun i => ?_, fun _ => by norm_num, by simp, fun x => ?_⟩
  · rcases i with p | i
    · exact quadLoss_contDiff _ _
    · exact quadLoss_contDiff _ _
  · simp only [weightedField, Fintype.sum_sum_type, Fin.sum_univ_two, hp, h0, h1, tenFlow,
      tenField, ofLp_neg, ofLp_add, ofLp_sum, ofLp_smul, ← Finset.smul_sum]
    module

/-- Theorem 1(3), the flow: a curve δ in coordinates solves x' = G(x) for the ten-loss field
exactly when its image in the Euclidean space solves equation (1) for the ten losses; through
every point there is exactly one solution on all of ℝ (from `flow_losses`). -/
theorem tenloss_solutions {c : ℝ} (hc : 0 < c) (η l M : ℝ) :
    (∀ δ : ℝ → Coord, (∀ t, HasDerivAt δ (tenFlow c η l M (δ t)) t) ↔
      ∀ t, HasDerivAt (fun s => toLp 2 (δ s))
        (-weightedField (fun _ : Frame ⊕ Fin 2 => (1 / 10 : ℝ)) c
          (fun i => _root_.gradient (tenLoss c η l M i)) (toLp 2 (δ t))) t) ∧
    ∀ x₀ : V ℝ, ∃! γ : ℝ → V ℝ, γ 0 = x₀ ∧
      ∀ t, HasDerivAt γ (-weightedField (fun _ : Frame ⊕ Fin 2 => (1 / 10 : ℝ)) c
        (fun i => _root_.gradient (tenLoss c η l M i)) (γ t)) t := by
  obtain ⟨hf, hp, hp1, he⟩ := tenloss_equation c η l M
  obtain ⟨L, hL1, hL2⟩ : ∃ L : V ℝ ≃L[ℝ] Coord, ⇑L = ofLp ∧ ⇑L.symm = toLp 2 :=
    ⟨PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ), rfl, rfl⟩
  refine ⟨fun δ => ⟨fun h t => ?_, fun h t => ?_⟩, flow_losses hc hp hp1 hf⟩
  · have h1 := (L.symm : Coord →L[ℝ] V ℝ).hasFDerivAt.comp_hasDerivAt t (h t)
    rw [he] at h1
    convert h1 using 1
    · funext s
      simp [hL2]
    · simp [hL2]
  · have h1 := (L : V ℝ →L[ℝ] Coord).hasFDerivAt.comp_hasDerivAt t (h t)
    rw [he]
    convert h1 using 1
    · funext s
      simp [hL1]
    · simp [hL1]

/-- Theorem 1(3), the instance: the extreme eigenvalues of the mean Hessian 2c H̄ of the eight
losses after cap scaling are m₀ = c (a² - η²) and M₀ = 2c (a² + 3). For a bound B > 1 (here `Bc`)
and λ > 4 (B M₀ - m₀) / (5 (B - 1)) (condition (balance) of the paper, λ is `l`),
B_bal = 5λI - 4·2c H̄ is positive definite with condition number below B, and the mean Hessian of
the ten losses, (8·2c H̄ + 2 B_bal) / 10, is λ I. -/
theorem tenloss_instance {c η Bc l : ℝ} (hc0 : 0 < c) (hBc : 1 < Bc)
    (hl : 4 * (Bc * (2 * c * (a ^ 2 + 3)) - c * (a ^ 2 - η ^ 2)) / (5 * (Bc - 1)) < l) :
    (tenBal c η l).PosDef ∧ spectralRatio (balance_hermitian (tenMean_hermitian c η) l) < Bc ∧
    (1 / 10 : ℝ) • ((8 : ℝ) • ((2 * c) • meanConj (H η)) + (2 : ℝ) • tenBal c η l) =
      l • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have hs : spectrum ℝ ((2 * c) • meanConj (H η)) =
      range ((2 * c) • ![(a ^ 2 - η ^ 2) / 2, (a ^ 2 - η ^ 2) / 2, a ^ 2 + 3]) := by
    rw [mean_hessian, ← diagonal_smul, spectrum_diagonal]
  refine balancing (tenMean_hermitian c η) (m := c * (a ^ 2 - η ^ 2))
    (M := 2 * c * (a ^ 2 + 3)) ?_ (fun i => ?_) hBc hl
  · nlinarith [sq_nonneg η, sq_nonneg a]
  · have hz := (tenMean_hermitian c η).eigenvalues_mem_spectrum_real i
    rw [hs] at hz
    obtain ⟨j, hj⟩ := hz
    rw [← hj]
    fin_cases j <;> simp <;> (try constructor) <;>
      nlinarith [mul_nonneg hc0.le (sq_nonneg η), mul_nonneg hc0.le (sq_nonneg a)]

end Clipping
