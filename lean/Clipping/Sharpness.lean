module

public import Clipping.TenLossEquation
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.InnerProductSpace.Rayleigh

@[expose] public section
noncomputable section
namespace Clipping
open Matrix WithLp Set Filter
open scoped Topology RealInnerProductSpace

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The quadratic loss v ↦ ⟪u, v⟫ + ½ ⟪v, A v⟫ with linear term u; for self-adjoint A its
Hessian is A at every point (`quadraticLoss_hessian`). -/
def quadraticLoss (u : E) (A : E →L[ℝ] E) (v : E) : ℝ := ⟪u, v⟫ + 1 / 2 * ⟪v, A v⟫

/-- The right side of equation (1) for the losses fᵢ, i ∈ ι, with cap c and equal weights
1 / card ι: x ↦ -∑ᵢ (1 / card ι) C_c(∇fᵢ(x)). It is the field `-weightedField p c (∇f)` of
Theorem 1(1) for the weights p i = 1 / card ι. -/
def clippedFlow [CompleteSpace E] {ι : Type*} [Fintype ι] (c : ℝ) (f : ι → E → ℝ) (x : E) : E :=
  -weightedField (fun _ : ι => 1 / (Fintype.card ι : ℝ)) c (fun i => _root_.gradient (f i)) x

/-- γ is an attracting periodic orbit of x' = F(x) with period T: T > 0, γ solves the equation
on all of ℝ, γ is T-periodic, γ(t) ≠ γ(0) for 0 < t < T (so γ is nonconstant and T is its
minimal period), and a neighbourhood of the orbit is attracted exponentially: for some ρ > 0,
C and r > 0, every solution δ on ℝ with δ(0) within distance ρ of a point of the orbit has, at
every time t ≥ 0, a point γ(s) of the orbit within distance C exp(-r t) of δ(t). -/
def AttractingPeriodicOrbit (F : E → E) (γ : ℝ → E) (T : ℝ) : Prop :=
  0 < T ∧ (∀ t, HasDerivAt γ (F (γ t)) t) ∧ Function.Periodic γ T ∧
    (∀ t ∈ Ioo 0 T, γ t ≠ γ 0) ∧
    ∃ ρ > 0, ∃ C r : ℝ, 0 < r ∧ ∀ δ : ℝ → E, (∀ t, HasDerivAt δ (F (δ t)) t) →
      (∃ s, ‖δ 0 - γ s‖ ≤ ρ) → ∀ t, 0 ≤ t → ∃ s, ‖δ t - γ s‖ ≤ C * Real.exp (-(r * t))

/-- The balancing operator B_bal = 5λ I - 4 H̄ of Theorem 1(3), for a mean Hessian H̄ and λ = l. -/
def balanceOp (Hbar : E →L[ℝ] E) (l : ℝ) : E →L[ℝ] E :=
  (5 * l) • ContinuousLinearMap.id ℝ E - (4 : ℝ) • Hbar

/-- For a self-adjoint A the quadratic loss v ↦ ⟪u, v⟫ + ½ ⟪v, A v⟫ has gradient u + A v. -/
theorem quadraticLoss_gradient [CompleteSpace E] {A : E →L[ℝ] E} (hA : IsSelfAdjoint A)
    (u : E) : _root_.gradient (quadraticLoss u A) = fun v => u + A v := by
  have hs : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫ := fun v w => hA.isSymmetric v w
  refine gradient_eq fun v => ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun w : E => ⟪u, w⟫) (innerSL ℝ u) v := (innerSL ℝ u).hasFDerivAt
  have h2 := ((hasFDerivAt_id v).inner ℝ A.hasFDerivAt).const_mul (1 / 2 : ℝ)
  refine HasFDerivAt.congr_fderiv (f := quadraticLoss u A) (h1.add h2) ?_
  ext w
  simp [InnerProductSpace.toDual_apply_apply]
  linarith [hs v w, real_inner_comm (A v) w]

/-- For a self-adjoint A the Hessian of the quadratic loss, the derivative of its gradient, is A
at every point; this is the operator whose eigenvalues enter Theorem 1(1). -/
theorem quadraticLoss_hessian [CompleteSpace E] {A : E →L[ℝ] E} (hA : IsSelfAdjoint A)
    (u x : E) : fderiv ℝ (_root_.gradient (quadraticLoss u A)) x = A := by
  rw [quadraticLoss_gradient hA]
  exact (A.hasFDerivAt.const_add u).fderiv

/-- A quadratic loss is smooth. -/
theorem quadraticLoss_contDiff (u : E) (A : E →L[ℝ] E) {n : WithTop ℕ∞} :
    ContDiff ℝ n (quadraticLoss u A) :=
  (contDiff_const.inner ℝ contDiff_id).add
    (contDiff_const.mul (contDiff_id.inner ℝ A.contDiff))

/-- If A is self-adjoint and m ‖v‖² ≤ ⟪v, A v⟫ for all v, then the quadratic loss is
m-strongly convex on the whole space. -/
theorem quadraticLoss_strongConvexOn [CompleteSpace E] {A : E →L[ℝ] E} (hA : IsSelfAdjoint A)
    {m : ℝ} (hm : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v, A v⟫) (u : E) :
    StrongConvexOn univ m (quadraticLoss u A) := by
  have hs : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫ := fun v w => hA.isSymmetric v w
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hq := hm (x - y)
  have hxy : ⟪y, A x⟫ = ⟪x, A y⟫ := (real_inner_comm (A x) y).trans (hs x y)
  obtain rfl : b = 1 - a := by linarith
  simp only [quadraticLoss, map_add, map_smul, map_sub, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    smul_eq_mul, hxy] at hq ⊢
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr hq)]

/-- On a nontrivial finite-dimensional space a self-adjoint A has an eigenvalue μ with
μ ‖v‖² ≤ ⟪v, A v⟫ for every v (the minimum of the Rayleigh quotient). -/
theorem exists_eigenvalue_le_inner [CompleteSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {A : E →L[ℝ] E} (hA : IsSelfAdjoint A) :
    ∃ μ, Module.End.HasEigenvalue (A : E →ₗ[ℝ] E) μ ∧ ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪v, A v⟫ := by
  have hT : (A : E →ₗ[ℝ] E).IsSymmetric := hA.isSymmetric
  refine ⟨_, hT.hasEigenvalue_iInf_of_finiteDimensional, fun v => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hb : BddBelow (Set.range fun x : {x : E // x ≠ 0} =>
      RCLike.re ⟪(A : E →ₗ[ℝ] E) x, x⟫ / ‖(x : E)‖ ^ 2) := by
    refine ⟨-‖A‖, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact neg_le_of_abs_le (A.rayleighQuotient_le_norm x)
  have h := ciInf_le hb ⟨v, hv⟩
  have hn : 0 < ‖v‖ ^ 2 := by positivity
  rw [le_div_iff₀ hn] at h
  simpa [real_inner_comm] using h

/-- Relabelling the losses by a bijection does not change the field of equation (1). -/
theorem clippedFlow_equiv [CompleteSpace E] {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (c : ℝ) (f : κ → E → ℝ) : clippedFlow c (fun i => f (e i)) = clippedFlow c f := by
  funext x
  simp only [clippedFlow, weightedField, Fintype.card_congr e]
  exact congrArg Neg.neg
    (e.sum_comp fun k => (1 / (Fintype.card κ : ℝ)) • clip c (_root_.gradient (f k) x))

/-- If the linear terms sum to zero and every Hessian satisfies m ‖v‖² ≤ ⟪v, Aᵢ v⟫ with m > 0,
then 0 is the strict global minimizer of every positive multiple of the summed loss. -/
theorem quadratic_mean_min {ι : Type*} [Fintype ι] [Nonempty ι] {u : ι → E}
    {A : ι → E →L[ℝ] E} {m w : ℝ} (hm : 0 < m) (hA : ∀ i v, m * ‖v‖ ^ 2 ≤ ⟪v, A i v⟫)
    (hu : ∑ i, u i = 0) (hw : 0 < w) (x : E) (hx : x ≠ 0) :
    w * ∑ i, quadraticLoss (u i) (A i) 0 < w * ∑ i, quadraticLoss (u i) (A i) x := by
  have h0 : ∑ i, quadraticLoss (u i) (A i) 0 = 0 := by simp [quadraticLoss]
  have h1 : ∑ i, quadraticLoss (u i) (A i) x = ∑ i, 1 / 2 * ⟪x, A i x⟫ := by
    simp only [quadraticLoss, Finset.sum_add_distrib, ← sum_inner, hu, inner_zero_left,
      zero_add]
  rw [h0, mul_zero, h1]
  refine mul_pos hw (Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty)
  have hx2 : 0 < m * ‖x‖ ^ 2 := mul_pos hm (by positivity)
  linarith [hA i x]

/-- The mean Hessian of eight losses with Hessian sum S and two losses with Hessian
B_bal = 5λ I - 4 H̄, H̄ = S / 8, is λ I: (1/10) (S + 2 B_bal) = λ I. -/
theorem balanceOp_mean (S : E →L[ℝ] E) (l : ℝ) :
    (1 / 10 : ℝ) • (S + (2 : ℝ) • balanceOp ((1 / 8 : ℝ) • S) l) =
      l • ContinuousLinearMap.id ℝ E := by
  unfold balanceOp
  module

end General

/-- Every eigenvalue of a symmetric real matrix M, in the sense M w = z w with w ≠ 0, is one of
its ordered eigenvalues. -/
theorem hermitian_eigen {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    (hM : M.IsHermitian) {w : n → ℝ} {z : ℝ} (hw : w ≠ 0) (h : M *ᵥ w = z • w) :
    ∃ j, z = hM.eigenvalues j := by
  have h0 : (Matrix.scalar n z - M) *ᵥ w = 0 := by
    ext i
    simp [Matrix.sub_mulVec, h, Matrix.scalar_apply]
  have hc : M.charpoly.eval z = 0 := by
    rw [Matrix.eval_charpoly]
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw, h0⟩
  rw [hM.charpoly_eq, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hc
  obtain ⟨j, -, hj⟩ := hc
  exact ⟨j, by simpa [sub_eq_zero, RCLike.ofReal_real_eq_id] using hj⟩

/-- Transfer to the Euclidean space: a periodic solution γ of x' = G(x) in coordinates with
minimal period T, a tube of radius ρ around it inside a set N, and a rate C exp(-r t) at which
every solution starting in N approaches the orbit, give an attracting periodic orbit of every
field F on the Euclidean space with F(x) = G(x) in coordinates. -/
theorem attracting_of_coord {F : V ℝ → V ℝ} {G : Coord → Coord}
    (hFG : ∀ x, F (toLp 2 x) = toLp 2 (G x)) {γ : ℝ → Coord} {T : ℝ} (hT : 0 < T)
    (hd : ∀ t, HasDerivAt γ (G (γ t)) t) (hp : Function.Periodic γ T)
    (hmin : ∀ t ∈ Ioo 0 T, γ t ≠ γ 0) {N : Set Coord} {ρ C r : ℝ} (hρ : 0 < ρ)
    (htube : ∀ x : Coord, (∃ s, length3 (x - γ s) ≤ ρ) → x ∈ N) (hr : 0 < r)
    (hatt : ∀ δ : ℝ → Coord, (∀ t, HasDerivAt δ (G (δ t)) t) → δ 0 ∈ N → ∀ t, 0 ≤ t →
      ∃ s, length3 (δ t - γ s) ≤ C * Real.exp (-(r * t))) :
    AttractingPeriodicOrbit F (fun t => toLp 2 (γ t)) T := by
  obtain ⟨L, hL1, hL2⟩ : ∃ L : V ℝ ≃L[ℝ] Coord, ⇑L = ofLp ∧ ⇑L.symm = toLp 2 :=
    ⟨PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ), rfl, rfl⟩
  have hl (v : V ℝ) (y : Coord) : length3 (ofLp v - y) = ‖v - toLp 2 y‖ := by
    simp [length3]
  refine ⟨hT, fun t => ?_, fun t => by simp only [hp t], fun t ht h => hmin t ht
    (WithLp.toLp_injective 2 h), ρ, hρ, C, r, hr, fun δ hδ h0 t ht => ?_⟩
  · have h1 := (L.symm : Coord →L[ℝ] V ℝ).hasFDerivAt.comp_hasDerivAt t (hd t)
    rw [hFG]
    convert h1 using 1
    · funext s
      simp [hL2]
    · simp [hL2]
  · have hδc : ∀ t, HasDerivAt (fun s => ofLp (δ s)) (G (ofLp (δ t))) t := by
      intro t
      have h1 := (L : V ℝ →L[ℝ] Coord).hasFDerivAt.comp_hasDerivAt t (hδ t)
      have h2 : F (δ t) = toLp 2 (G (ofLp (δ t))) := by rw [← hFG, toLp_ofLp]
      rw [h2] at h1
      convert h1 using 1
      · funext s
        simp [hL1]
      · simp [hL1]
    obtain ⟨s, hs⟩ := h0
    obtain ⟨s', hs'⟩ := hatt _ hδc (htube _ ⟨s, by rwa [hl]⟩) t ht
    exact ⟨s', by rwa [← hl]⟩

section Eight

/-- The labelling of the eight frames p = (j, k) ∈ Fin 4 × Fin 2 by Fin 8. -/
def frameIndex : Fin 8 ≃ Frame := (finProdFinEquiv (m := 4) (n := 2)).symm

/-- The linear terms of the eight losses of Theorem 1(2) after cap scaling, indexed by Fin 8:
2c U_p u for the frame p labelled by i, where u is the seed vector. -/
def eightU (c : ℝ) (i : Fin 8) : V ℝ := (2 * c) • toLp 2 (frame (frameIndex i) *ᵥ seed.ofLp)

/-- The Hessians of the eight losses of Theorem 1(2) after cap scaling, indexed by Fin 8:
2c U_p H_η U_pᵀ for the frame p labelled by i. -/
def eightA (c η : ℝ) (i : Fin 8) : V ℝ →L[ℝ] V ℝ := seedB c η (frameIndex i)

/-- On the Euclidean space `quadLoss` is `quadraticLoss`. -/
theorem quadLoss_eq_quadraticLoss (u : V ℝ) (A : V ℝ →L[ℝ] V ℝ) :
    quadLoss u A = quadraticLoss u A := rfl

/-- The eight linear terms sum to zero (the cancellation of Section 3.4). -/
theorem eightU_sum (c : ℝ) : ∑ i, eightU c i = 0 := by
  have h : ∑ i, eightU c i = ∑ p : Frame, (2 * c) • toLp 2 (frame p *ᵥ seed.ofLp) :=
    frameIndex.sum_comp fun p => (2 * c) • toLp 2 (frame p *ᵥ seed.ofLp)
  rw [h, ← Finset.smul_sum, ← WithLp.toLp_sum, Fintype.sum_prod_type]
  simp only [frame]
  rw [cancellation]
  simp

/-- The eight Hessians are self-adjoint. -/
theorem eightA_selfAdjoint (c η : ℝ) (i : Fin 8) : IsSelfAdjoint (eightA c η i) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun v w =>
    seedB_symm c η (frameIndex i) v w

/-- Every eigenvalue of the Hessian 2c U_p H_η U_pᵀ of a seed loss is 2c times an eigenvalue of
H_η. -/
theorem seedB_eigenvalue {c η μ : ℝ} (hc : 0 < c) (p : Frame)
    (h : Module.End.HasEigenvalue (seedB c η p : V ℝ →ₗ[ℝ] V ℝ) μ) :
    ∃ j, μ = 2 * c * eig η j := by
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  have hv0 : v ≠ 0 := (Module.End.hasEigenvector_iff.mp hv).2
  have hav : seedB c η p v = μ • v := hv.apply_eq_smul
  have hx : ofLp v ≠ 0 := fun h0 => hv0 (by simpa using congrArg (toLp 2) h0)
  have hcoord : (2 * c) • ((frame p * H η * (frame p)ᵀ) *ᵥ ofLp v) = μ • ofLp v :=
    congrArg ofLp hav
  have hUt : (frame p)ᵀ * frame p = 1 := frame_orthogonal p.1 p.2
  have hUt' : frame p * (frame p)ᵀ = 1 := mul_eq_one_comm.mp hUt
  have hw : (frame p)ᵀ *ᵥ ofLp v ≠ 0 := by
    intro h0
    apply hx
    rw [← Matrix.one_mulVec (ofLp v), ← hUt', ← mulVec_mulVec, h0, mulVec_zero]
  have hc2 : (2 * c) ≠ 0 := by positivity
  have h2 : (2 * c) • (H η *ᵥ ((frame p)ᵀ *ᵥ ofLp v)) = μ • ((frame p)ᵀ *ᵥ ofLp v) := by
    have h3 := congrArg (fun y => (frame p)ᵀ *ᵥ y) hcoord
    simp only [mulVec_smul, mulVec_mulVec] at h3
    rw [mulVec_mulVec]
    convert h3 using 3
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUt, Matrix.one_mul]
  have hHw : H η *ᵥ ((frame p)ᵀ *ᵥ ofLp v) = (μ / (2 * c)) • ((frame p)ᵀ *ᵥ ofLp v) := by
    calc H η *ᵥ ((frame p)ᵀ *ᵥ ofLp v)
        = (2 * c)⁻¹ • ((2 * c) • (H η *ᵥ ((frame p)ᵀ *ᵥ ofLp v))) := by
          rw [smul_smul, inv_mul_cancel₀ hc2, one_smul]
      _ = (μ / (2 * c)) • ((frame p)ᵀ *ᵥ ofLp v) := by rw [h2, smul_smul, div_eq_inv_mul]
  obtain ⟨j, hj⟩ := hermitian_eigen (hermitian_H η) hw hHw
  refine ⟨j, ?_⟩
  have hj' : μ / (2 * c) = eig η j := hj
  field_simp at hj'
  linarith

/-- The field of equation (1) for the eight losses is, in coordinates, the flow field
`flowCapField` of Proposition 3 at cap c. -/
theorem eight_flow (c η : ℝ) (x : Coord) :
    clippedFlow c (fun i => quadraticLoss (eightU c i) (eightA c η i)) (toLp 2 x) =
      toLp 2 (flowCapField c η x) := by
  have h1 : (fun i => quadraticLoss (eightU c i) (eightA c η i)) =
      fun i => tenLoss c η 0 0 (Sum.inl (frameIndex i)) := rfl
  rw [h1, clippedFlow_equiv frameIndex c fun p => tenLoss c η 0 0 (Sum.inl p)]
  have hg := (tenLoss_gradient c η 0 0).1
  simp [clippedFlow, weightedField, hg, flowCapField]

/-- For 0 < η ≤ cap every eigenvalue of H_η lies between the smallest and the largest one, and
the smallest is positive. -/
theorem eig_range {η : ℝ} (hη : 0 < η) (hcap : η ≤ cap) (j : Fin 3) :
    0 < botEig η ∧ botEig η ≤ eig η j ∧ eig η j ≤ topEig η := by
  have hd := (budget_margin hη hcap).1
  exact ⟨(Finset.lt_inf'_iff _).mpr fun i _ => hd.trans_le (eigenvalue_bounds hη.le i).1,
    Finset.inf'_le _ (Finset.mem_univ j), Finset.le_sup' _ (Finset.mem_univ j)⟩

/-- Each of the eight Hessians satisfies 2c λ_min(H_η) ‖v‖² ≤ ⟪v, Aᵢ v⟫. -/
theorem eight_inner_lower {c η : ℝ} (hc : 0 < c) (hη : 0 < η) (hcap : η ≤ cap) (i : Fin 8)
    (v : V ℝ) : 2 * c * botEig η * ‖v‖ ^ 2 ≤ ⟪v, eightA c η i v⟫ := by
  obtain ⟨μ, hμ, hle⟩ := exists_eigenvalue_le_inner (eightA_selfAdjoint c η i)
  obtain ⟨j, rfl⟩ := seedB_eigenvalue hc (frameIndex i) hμ
  have h2 : 2 * c * botEig η ≤ 2 * c * eig η j :=
    mul_le_mul_of_nonneg_left (eig_range hη hcap j).2.1 (by positivity)
  exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans (hle v)

/-- For κ(H_η) < B the eigenvalues of each of the eight Hessians are positive and any two of them
satisfy μ < B ν. -/
theorem eight_eigenvalues {B c η : ℝ} (hc : 0 < c) (hη : 0 < η) (hcap : η ≤ cap)
    (hκ : kappa η < B) (i : Fin 8) :
    (∀ μ, Module.End.HasEigenvalue (eightA c η i : V ℝ →ₗ[ℝ] V ℝ) μ → 0 < μ) ∧
    ∀ μ ν, Module.End.HasEigenvalue (eightA c η i : V ℝ →ₗ[ℝ] V ℝ) μ →
      Module.End.HasEigenvalue (eightA c η i : V ℝ →ₗ[ℝ] V ℝ) ν → μ < B * ν := by
  constructor
  · intro μ hμ
    obtain ⟨j, rfl⟩ := seedB_eigenvalue hc (frameIndex i) hμ
    obtain ⟨hb, hj, -⟩ := eig_range hη hcap j
    have : 0 < eig η j := hb.trans_le hj
    positivity
  · intro μ ν hμ hν
    obtain ⟨j, rfl⟩ := seedB_eigenvalue hc (frameIndex i) hμ
    obtain ⟨k, rfl⟩ := seedB_eigenvalue hc (frameIndex i) hν
    obtain ⟨hb, hj', hj⟩ := eig_range hη hcap j
    obtain ⟨-, hk, -⟩ := eig_range hη hcap k
    have hκ' : topEig η / botEig η < B := hκ
    have ht : topEig η < B * botEig η := (div_lt_iff₀ hb).mp hκ'
    have hB0 : 0 < B := by nlinarith
    have hc2 : (0 : ℝ) < 2 * c := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hj hc2.le, mul_lt_mul_of_pos_left ht hc2,
      mul_le_mul_of_nonneg_left hk (mul_pos hc2 hB0).le]

/-- The eight losses have an attracting periodic orbit for the field of equation (1): the orbit
of Proposition 3 at cap c (`orbit_near`), with the tube of radius ρ around it inside the
neighbourhood `nearAnnulus η` and the rate (η log 5 + 2 η³/1000) exp(-η² c t / 600). -/
theorem eight_orbit {c η : ℝ} (hc : 0 < c) (hη : 0 < η) (hcap : η ≤ cap) :
    ∃ γ T, AttractingPeriodicOrbit
      (clippedFlow c fun i => quadraticLoss (eightU c i) (eightA c η i)) γ T := by
  obtain ⟨γ, T, hT, hd, -, hp, -, hmin, -, -, -, -, hatt, ρ, hρ, htube⟩ := orbit_near hη hcap hc
  refine ⟨_, T, attracting_of_coord (eight_flow c η) hT hd hp hmin hρ htube
    (C := η * Real.log 5 + 2 * (η ^ 3 / 1000)) (r := η ^ 2 * c / 600) (by positivity)
    fun δ hδ hN t ht => ?_⟩
  obtain ⟨-, -, s, hs⟩ := hatt δ (Or.inl hδ) hN t ht
  refine ⟨s, hs.trans ?_⟩
  have h3 : |δ 0 2| ≤ η ^ 3 / 1000 := hN.2.2
  rw [show η ^ 2 * c / 600 * t = η ^ 2 * c * t / 600 by ring]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-- The minimizer of the mean of the eight losses is 0, and 0 is an equilibrium of
equation (1). -/
theorem eight_equilibrium {c η : ℝ} (hc : 0 < c) (hη : 0 < η) (hcap : η ≤ cap) :
    ∃ x₀, (∀ x, x ≠ x₀ → (1 / 8 : ℝ) * ∑ i, quadraticLoss (eightU c i) (eightA c η i) x₀ <
        (1 / 8 : ℝ) * ∑ i, quadraticLoss (eightU c i) (eightA c η i) x) ∧
      clippedFlow c (fun i => quadraticLoss (eightU c i) (eightA c η i)) x₀ = 0 := by
  have hb := (eig_range hη hcap 0).1
  refine ⟨0, fun x hx => quadratic_mean_min (m := 2 * c * botEig η) (by positivity)
    (eight_inner_lower hc hη hcap) (eightU_sum c) (by norm_num) x hx, ?_⟩
  have h := eight_flow c η 0
  rw [flow_cap_scale hc, show clippedField (1 / 2) η 0 = 0 from field_zero _ _, smul_zero] at h
  simpa using h

/-- Theorem 1(2) in dimension three for the eight losses `eightU`, `eightA` with η = `etaFor B`:
the Hessians are self-adjoint and are the Hessians of the losses, the losses are strongly
convex, the eigenvalues of each Hessian are positive with ratio below B, the field of
equation (1) has an attracting periodic orbit, and the minimizer of the mean loss is an
equilibrium. -/
theorem eight_losses {B c : ℝ} (hB : K < B) (hc : 0 < c) :
    (∀ i, IsSelfAdjoint (eightA c (etaFor B) i) ∧ ∀ x, fderiv ℝ (_root_.gradient
      (quadraticLoss (eightU c i) (eightA c (etaFor B) i))) x = eightA c (etaFor B) i) ∧
    (∃ m > 0, ∀ i, StrongConvexOn univ m (quadraticLoss (eightU c i) (eightA c (etaFor B) i))) ∧
    (∀ i μ, Module.End.HasEigenvalue (eightA c (etaFor B) i : V ℝ →ₗ[ℝ] V ℝ) μ → 0 < μ) ∧
    (∀ i μ ν, Module.End.HasEigenvalue (eightA c (etaFor B) i : V ℝ →ₗ[ℝ] V ℝ) μ →
      Module.End.HasEigenvalue (eightA c (etaFor B) i : V ℝ →ₗ[ℝ] V ℝ) ν → μ < B * ν) ∧
    (∃ γ T, AttractingPeriodicOrbit
      (clippedFlow c fun i => quadraticLoss (eightU c i) (eightA c (etaFor B) i)) γ T) ∧
    ∃ x₀, (∀ x, x ≠ x₀ →
        (1 / 8 : ℝ) * ∑ i, quadraticLoss (eightU c i) (eightA c (etaFor B) i) x₀ <
        (1 / 8 : ℝ) * ∑ i, quadraticLoss (eightU c i) (eightA c (etaFor B) i) x) ∧
      clippedFlow c (fun i => quadraticLoss (eightU c i) (eightA c (etaFor B) i)) x₀ = 0 := by
  obtain ⟨hη, hcap, -, -, hκ⟩ := condition_budget hB
  have hb := (eig_range hη hcap 0).1
  refine ⟨fun i => ⟨eightA_selfAdjoint c _ i, quadraticLoss_hessian (eightA_selfAdjoint c _ i) _⟩,
    ⟨2 * c * botEig (etaFor B), by positivity, fun i => quadraticLoss_strongConvexOn
      (eightA_selfAdjoint c _ i) (eight_inner_lower hc hη hcap i) _⟩,
    fun i => (eight_eigenvalues hc hη hcap hκ i).1, fun i => (eight_eigenvalues hc hη hcap hκ i).2,
    eight_orbit hc hη hcap, eight_equilibrium hc hη hcap⟩

end Eight

section Ten

/-- The relabelling Fin 8 ⊕ Fin 2 ≃ Frame ⊕ Fin 2 of the ten losses. -/
def tenIndex : Fin 8 ⊕ Fin 2 ≃ Frame ⊕ Fin 2 := Equiv.sumCongr frameIndex (Equiv.refl _)

/-- B_bal after cap scaling is diagonal with entries 5λ - 4 m₀, 5λ - 4 m₀, 5λ - 4 M₀, where
m₀ = c (a² - η²) and M₀ = 2c (a² + 3) are the extreme eigenvalues of 2c H̄. -/
theorem tenBal_diagonal (c η l : ℝ) :
    tenBal c η l = Matrix.diagonal ![5 * l - 4 * (c * (a ^ 2 - η ^ 2)),
      5 * l - 4 * (c * (a ^ 2 - η ^ 2)), 5 * l - 4 * (2 * c * (a ^ 2 + 3))] := by
  unfold tenBal balance
  rw [mean_hessian]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal] <;> ring

/-- Every eigenvalue of B_bal after cap scaling is 5λ - 4 m₀ or 5λ - 4 M₀. -/
theorem tenB_eigenvalue {c η l μ : ℝ}
    (h : Module.End.HasEigenvalue (tenB c η l : V ℝ →ₗ[ℝ] V ℝ) μ) :
    μ = 5 * l - 4 * (c * (a ^ 2 - η ^ 2)) ∨ μ = 5 * l - 4 * (2 * c * (a ^ 2 + 3)) := by
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  have hv0 : v ≠ 0 := (Module.End.hasEigenvector_iff.mp hv).2
  have hcoord : tenBal c η l *ᵥ ofLp v = μ • ofLp v := congrArg ofLp hv.apply_eq_smul
  have hx : ofLp v ≠ 0 := fun h0 => hv0 (by simpa using congrArg (toLp 2) h0)
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
  have h1 := congrFun hcoord k
  rw [tenBal_diagonal, mulVec_diagonal] at h1
  have h2 := mul_right_cancel₀ (b := ofLp v k) (by simpa using hk) (by simpa using h1)
  fin_cases k <;> simp at h2
  · exact Or.inl h2.symm
  · exact Or.inl h2.symm
  · exact Or.inr h2.symm

/-- B_bal is the balancing operator 5λ I - 4 H̄ of the mean H̄ = (1/8) ∑ᵢ Aᵢ of the eight
Hessians. -/
theorem eightA_balance (c η l : ℝ) :
    balanceOp ((1 / 8 : ℝ) • ∑ i, eightA c η i) l = tenB c η l := by
  have h : ∑ i, eightA c η i = ∑ p : Frame, seedB c η p := frameIndex.sum_comp (seedB c η)
  rw [h]
  simp only [balanceOp, tenB, tenBal, balance, meanConj, seedB, map_sub, map_smul, map_one,
    map_sum, Fintype.sum_prod_type, frame, ← Finset.smul_sum]
  rw [ContinuousLinearMap.one_def, smul_comm (1 / 8 : ℝ) (2 * c)]

/-- The field of equation (1) for the ten losses is, in coordinates, the ten-loss field
`tenFlow`. -/
theorem ten_flow (c η l M : ℝ) (x : Coord) :
    clippedFlow c (Sum.elim (fun i => quadraticLoss (eightU c i) (eightA c η i))
      (fun j => quadraticLoss (![M, -M] j • EuclideanSpace.single 2 1) (tenB c η l)))
      (toLp 2 x) = toLp 2 (tenFlow c η l M x) := by
  have h1 : Sum.elim (fun i => quadraticLoss (eightU c i) (eightA c η i))
      (fun j => quadraticLoss (![M, -M] j • EuclideanSpace.single 2 1) (tenB c η l)) =
      fun k => tenLoss c η l M (tenIndex k) := by
    funext k
    rcases k with i | j <;> rfl
  rw [h1, clippedFlow_equiv tenIndex c (tenLoss c η l M), (tenloss_equation c η l M).2.2.2 x]
  simp [clippedFlow]

/-- B_bal is self-adjoint. -/
theorem tenB_selfAdjoint (c η l : ℝ) : IsSelfAdjoint (tenB c η l) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun v w => tenB_symm c η l v w

/-- For c > 0, B_bal after cap scaling satisfies (5λ - 4 M₀) ‖v‖² ≤ ⟪v, B_bal v⟫, where
M₀ = 2c (a² + 3). -/
theorem tenB_inner_lower {c η l : ℝ} (hc : 0 < c) (v : V ℝ) :
    (5 * l - 4 * (2 * c * (a ^ 2 + 3))) * ‖v‖ ^ 2 ≤ ⟪v, tenB c η l v⟫ := by
  obtain ⟨μ, hμ, hle⟩ := exists_eigenvalue_le_inner (tenB_selfAdjoint c η l)
  have hm : c * (a ^ 2 - η ^ 2) ≤ 2 * c * (a ^ 2 + 3) := by
    nlinarith [mul_nonneg hc.le (sq_nonneg a), mul_nonneg hc.le (sq_nonneg η)]
  have h2 : 5 * l - 4 * (2 * c * (a ^ 2 + 3)) ≤ μ := by
    rcases tenB_eigenvalue hμ with rfl | rfl <;> linarith
  exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans (hle v)

/-- For B > 1 and λ > 4 (B M₀ - m₀) / (5 (B - 1)) (condition (balance) of the paper), the
eigenvalues of B_bal after cap scaling are positive and any two of them satisfy μ < B ν. -/
theorem tenB_eigenvalues {B c η l : ℝ} (hc : 0 < c) (hB : 1 < B)
    (hl : 4 * (B * (2 * c * (a ^ 2 + 3)) - c * (a ^ 2 - η ^ 2)) / (5 * (B - 1)) < l) :
    (∀ μ, Module.End.HasEigenvalue (tenB c η l : V ℝ →ₗ[ℝ] V ℝ) μ → 0 < μ) ∧
    ∀ μ ν, Module.End.HasEigenvalue (tenB c η l : V ℝ →ₗ[ℝ] V ℝ) μ →
      Module.End.HasEigenvalue (tenB c η l : V ℝ →ₗ[ℝ] V ℝ) ν → μ < B * ν := by
  have hm : c * (a ^ 2 - η ^ 2) ≤ 2 * c * (a ^ 2 + 3) := by
    nlinarith [mul_nonneg hc.le (sq_nonneg a), mul_nonneg hc.le (sq_nonneg η)]
  obtain ⟨hp, hr⟩ := balance_margin hm hB hl
  have hr' : 5 * l - 4 * (c * (a ^ 2 - η ^ 2)) < B * (5 * l - 4 * (2 * c * (a ^ 2 + 3))) := by
    rw [div_lt_iff₀ hp] at hr
    linarith
  constructor
  · intro μ hμ
    rcases tenB_eigenvalue hμ with rfl | rfl <;> linarith
  · intro μ ν hμ hν
    have hμ' : μ ≤ 5 * l - 4 * (c * (a ^ 2 - η ^ 2)) := by
      rcases tenB_eigenvalue hμ with rfl | rfl <;> linarith
    have hν' : 5 * l - 4 * (2 * c * (a ^ 2 + 3)) ≤ ν := by
      rcases tenB_eigenvalue hν with rfl | rfl <;> linarith
    nlinarith [mul_le_mul_of_nonneg_left hν' (by linarith : (0 : ℝ) ≤ B)]

/-- For M above `tenThreshold` the ten losses have an attracting periodic orbit for the field of
equation (1): the orbit of `tenloss_orbit`, with the tube of radius ρ around it inside the
neighbourhood `nearAnnulus η` and the rate (η log 5 + 2 η³/1000) exp(-η² (8/10) c t / 600). -/
theorem ten_orbit {c η l M : ℝ} (hc : 0 < c) (hη : 0 < η) (hcap : η ≤ cap)
    (hM : tenThreshold c η l ≤ M) :
    ∃ γ T, AttractingPeriodicOrbit (clippedFlow c
      (Sum.elim (fun i => quadraticLoss (eightU c i) (eightA c η i))
        (fun j => quadraticLoss (![M, -M] j • EuclideanSpace.single 2 1) (tenB c η l)))) γ T := by
  obtain ⟨γ, T, hT, hd, hp, -, hmin, -, -, -, -, -, -, hatt, ρ, hρ, htube⟩ :=
    tenloss_orbit hc hη hcap hM
  refine ⟨_, T, attracting_of_coord (ten_flow c η l M) hT hd hp hmin hρ htube
    (C := η * Real.log 5 + 2 * (η ^ 3 / 1000)) (r := η ^ 2 * (8 / 10 * c) / 600)
    (by positivity) fun δ hδ hN t ht => ?_⟩
  obtain ⟨-, -, s, hs⟩ := hatt δ hδ hN t ht
  refine ⟨s, hs.trans ?_⟩
  have h3 : |δ 0 2| ≤ η ^ 3 / 1000 := hN.2.2
  rw [show η ^ 2 * (8 / 10 * c) / 600 * t = η ^ 2 * (8 / 10 * c) * t / 600 by ring]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-- The minimizer of the mean of the ten losses is 0, and 0 is an equilibrium of equation (1). -/
theorem ten_equilibrium {c η l M m : ℝ} (hc : 0 < c) (hm : 0 < m)
    (h8 : ∀ i v, m * ‖v‖ ^ 2 ≤ ⟪v, eightA c η i v⟫)
    (h2 : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v, tenB c η l v⟫) :
    ∃ x₀, (∀ x, x ≠ x₀ → (1 / 10 : ℝ) * ∑ k, Sum.elim
          (fun i => quadraticLoss (eightU c i) (eightA c η i))
          (fun j => quadraticLoss (![M, -M] j • EuclideanSpace.single 2 1) (tenB c η l)) k x₀ <
        (1 / 10 : ℝ) * ∑ k, Sum.elim (fun i => quadraticLoss (eightU c i) (eightA c η i))
          (fun j => quadraticLoss (![M, -M] j • EuclideanSpace.single 2 1) (tenB c η l)) k x) ∧
      clippedFlow c (Sum.elim (fun i => quadraticLoss (eightU c i) (eightA c η i))
        (fun j => quadraticLoss (![M, -M] j • EuclideanSpace.single 2 1) (tenB c η l))) x₀ = 0 := by
  have hf : Sum.elim (fun i => quadraticLoss (eightU c i) (eightA c η i))
      (fun j => quadraticLoss (![M, -M] j • EuclideanSpace.single 2 1) (tenB c η l)) =
      fun k => quadraticLoss
        (Sum.elim (eightU c) (fun j => ![M, -M] j • EuclideanSpace.single 2 1) k)
        (Sum.elim (eightA c η) (fun _ => tenB c η l) k) := by
    funext k
    rcases k with i | j <;> rfl
  refine ⟨0, fun x hx => ?_, ?_⟩
  · rw [hf]
    refine quadratic_mean_min hm (fun k v => ?_) ?_ (by norm_num) x hx
    · rcases k with i | j
      · exact h8 i v
      · exact h2 v
    · simp [Fintype.sum_sum_type, eightU_sum, Fin.sum_univ_two, neg_smul]
  · have h := ten_flow c η l M 0
    simp only [tenFlow, tenloss_mean hc, show clippedField (1 / 2) η 0 = 0 from field_zero _ _,
      WithLp.toLp_zero, (pair_cancel c (tenB c η l) tenAxis M (0 : V ℝ)).2] at h
    simpa using h

end Ten

/-- Theorem 1(2) in dimension three. For every B > K = 5 + 4√2 and every cap c > 0 there are
eight quadratic losses fᵢ(v) = ⟪uᵢ, v⟫ + ½ ⟪v, Aᵢ v⟫ on ℝ³, i ∈ Fin 8, such that: each Aᵢ is
self-adjoint and is the Hessian of fᵢ at every point; the fᵢ are m-strongly convex for one
m > 0; every eigenvalue of each Aᵢ is positive and any two eigenvalues μ, ν of the same Aᵢ
satisfy μ < B ν (condition numbers strictly below B); the field of equation (1) with equal
weights 1/8 has an attracting periodic orbit (exponential attraction of a neighbourhood; the
two multipliers are in `orbit_near`); and the strict global minimizer of the mean loss
(1/8) ∑ᵢ fᵢ is an equilibrium of equation (1). -/
theorem sharpness_three {B c : ℝ} (hB : K < B) (hc : 0 < c) :
    ∃ (u : Fin 8 → V ℝ) (A : Fin 8 → V ℝ →L[ℝ] V ℝ),
      (∀ i, IsSelfAdjoint (A i) ∧
        ∀ x, fderiv ℝ (_root_.gradient (quadraticLoss (u i) (A i))) x = A i) ∧
      (∃ m > 0, ∀ i, StrongConvexOn univ m (quadraticLoss (u i) (A i))) ∧
      (∀ i μ, Module.End.HasEigenvalue (A i : V ℝ →ₗ[ℝ] V ℝ) μ → 0 < μ) ∧
      (∀ i μ ν, Module.End.HasEigenvalue (A i : V ℝ →ₗ[ℝ] V ℝ) μ →
        Module.End.HasEigenvalue (A i : V ℝ →ₗ[ℝ] V ℝ) ν → μ < B * ν) ∧
      (∃ γ T, AttractingPeriodicOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T) ∧
      ∃ x₀, (∀ x, x ≠ x₀ → (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x₀ <
          (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x) ∧
        clippedFlow c (fun i => quadraticLoss (u i) (A i)) x₀ = 0 :=
  ⟨eightU c, eightA c (etaFor B), eight_losses hB hc⟩

/-- Theorem 1(3) in dimension three. For every B > K = 5 + 4√2 and every cap c > 0 take the
eight losses fᵢ(v) = ⟪uᵢ, v⟫ + ½ ⟪v, Aᵢ v⟫ of Theorem 1(2) with all their properties. There is
λ₀ such that for every λ > λ₀, with H̄ = (1/8) ∑ᵢ Aᵢ and B_bal = 5λ I - 4 H̄, there is M such that
the ten losses (the eight fᵢ and the two losses v ↦ ±M v₃ + ½ ⟪v, B_bal v⟫), indexed by
Fin 8 ⊕ Fin 2, satisfy: B_bal is self-adjoint; each loss has constant Hessian Aᵢ or B_bal; all
ten are m-strongly convex for one m > 0; the eigenvalues of B_bal are positive and any two of
them satisfy μ < B ν; the mean Hessian (1/10)(∑ᵢ Aᵢ + 2 B_bal) is λ I; the field of
equation (1) with equal weights 1/10 has an attracting periodic orbit (exponential attraction
of a neighbourhood; the two multipliers are in `tenloss_orbit`); and the strict global
minimizer of the mean loss is an equilibrium of equation (1). -/
theorem mean_isotropy_three {B c : ℝ} (hB : K < B) (hc : 0 < c) :
    ∃ (u : Fin 8 → V ℝ) (A : Fin 8 → V ℝ →L[ℝ] V ℝ),
      (∀ i, IsSelfAdjoint (A i) ∧
        ∀ x, fderiv ℝ (_root_.gradient (quadraticLoss (u i) (A i))) x = A i) ∧
      (∃ m > 0, ∀ i, StrongConvexOn univ m (quadraticLoss (u i) (A i))) ∧
      (∀ i μ, Module.End.HasEigenvalue (A i : V ℝ →ₗ[ℝ] V ℝ) μ → 0 < μ) ∧
      (∀ i μ ν, Module.End.HasEigenvalue (A i : V ℝ →ₗ[ℝ] V ℝ) μ →
        Module.End.HasEigenvalue (A i : V ℝ →ₗ[ℝ] V ℝ) ν → μ < B * ν) ∧
      (∃ γ T, AttractingPeriodicOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T) ∧
      (∃ x₀, (∀ x, x ≠ x₀ → (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x₀ <
          (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x) ∧
        clippedFlow c (fun i => quadraticLoss (u i) (A i)) x₀ = 0) ∧
      ∃ l₀ : ℝ, ∀ l, l₀ < l → ∃ Bbal : V ℝ →L[ℝ] V ℝ,
        Bbal = balanceOp ((1 / 8 : ℝ) • ∑ i, A i) l ∧
        ∃ (M : ℝ) (f : Fin 8 ⊕ Fin 2 → V ℝ → ℝ),
          f = Sum.elim (fun i => quadraticLoss (u i) (A i))
            (fun j => quadraticLoss (![M, -M] j • EuclideanSpace.single 2 1) Bbal) ∧
          IsSelfAdjoint Bbal ∧
          (∀ k x, fderiv ℝ (_root_.gradient (f k)) x = Sum.elim A (fun _ => Bbal) k) ∧
          (∃ m > 0, ∀ k, StrongConvexOn univ m (f k)) ∧
          (∀ μ, Module.End.HasEigenvalue (Bbal : V ℝ →ₗ[ℝ] V ℝ) μ → 0 < μ) ∧
          (∀ μ ν, Module.End.HasEigenvalue (Bbal : V ℝ →ₗ[ℝ] V ℝ) μ →
            Module.End.HasEigenvalue (Bbal : V ℝ →ₗ[ℝ] V ℝ) ν → μ < B * ν) ∧
          (1 / 10 : ℝ) • (∑ i, A i + (2 : ℝ) • Bbal) = l • ContinuousLinearMap.id ℝ (V ℝ) ∧
          (∃ γ T, AttractingPeriodicOrbit (clippedFlow c f) γ T) ∧
          ∃ x₀, (∀ x, x ≠ x₀ → (1 / 10 : ℝ) * ∑ k, f k x₀ < (1 / 10 : ℝ) * ∑ k, f k x) ∧
            clippedFlow c f x₀ = 0 := by
  obtain ⟨hη, hcap, -, -, -⟩ := condition_budget hB
  have hB1 : 1 < B := lt_trans (by unfold K; linarith [Real.sqrt_nonneg 2]) hB
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := eight_losses hB hc
  refine ⟨eightU c, eightA c (etaFor B), h1, h2, h3, h4, h5, h6,
    4 * (B * (2 * c * (a ^ 2 + 3)) - c * (a ^ 2 - etaFor B ^ 2)) / (5 * (B - 1)),
    fun l hl => ⟨_, rfl, tenThreshold c (etaFor B) l, _, rfl, ?_⟩⟩
  have hmean := balanceOp_mean (∑ i, eightA c (etaFor B) i) l
  rw [eightA_balance] at hmean ⊢
  have hm : c * (a ^ 2 - etaFor B ^ 2) ≤ 2 * c * (a ^ 2 + 3) := by
    nlinarith [mul_nonneg hc.le (sq_nonneg a), mul_nonneg hc.le (sq_nonneg (etaFor B))]
  have hβ := (balance_margin hm hB1 hl).1
  have hb := (eig_range hη hcap 0).1
  obtain ⟨hpos, hcond⟩ := tenB_eigenvalues hc hB1 hl
  set m := min (2 * c * botEig (etaFor B)) (5 * l - 4 * (2 * c * (a ^ 2 + 3))) with hmdef
  have hm0 : 0 < m := lt_min (by positivity) hβ
  have h8 (i : Fin 8) (v : V ℝ) : m * ‖v‖ ^ 2 ≤ ⟪v, eightA c (etaFor B) i v⟫ :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
      (eight_inner_lower hc hη hcap i v)
  have h9 (v : V ℝ) : m * ‖v‖ ^ 2 ≤ ⟪v, tenB c (etaFor B) l v⟫ :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans (tenB_inner_lower hc v)
  refine ⟨tenB_selfAdjoint c _ l, fun k x => ?_, ⟨m, hm0, fun k => ?_⟩, hpos, hcond, hmean,
    ten_orbit hc hη hcap le_rfl, ten_equilibrium hc hm0 h8 h9⟩
  · rcases k with i | j
    · exact quadraticLoss_hessian (eightA_selfAdjoint c _ i) _ x
    · exact quadraticLoss_hessian (tenB_selfAdjoint c _ l) _ x
  · rcases k with i | j
    · exact quadraticLoss_strongConvexOn (eightA_selfAdjoint c _ i) (h8 i) _
    · exact quadraticLoss_strongConvexOn (tenB_selfAdjoint c _ l) h9 _

end Clipping
