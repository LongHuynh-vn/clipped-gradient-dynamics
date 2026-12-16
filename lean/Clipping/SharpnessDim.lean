module

public import Clipping.BlockLoss

@[expose] public section
noncomputable section
namespace Clipping
open WithLp Set Filter
open scoped Topology NNReal RealInnerProductSpace

section Pack

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]

/-- Transport of quadratic losses by a linear isometry L : E → M onto M. Suppose the Hessians Ãᵢ
on M are self-adjoint with m ‖w‖² ≤ ⟪w, Ãᵢ w⟫ for one m > 0, the linear terms ũᵢ sum to zero, 0
is an equilibrium of the field of equation (1), and this field has an attracting periodic
orbit. Then the losses v ↦ ⟪L⁻¹ ũᵢ, v⟫ + ½ ⟪v, L⁻¹ Ãᵢ L v⟫ on E have the self-adjoint Hessians
L⁻¹ Ãᵢ L, are m-strongly convex, their field of equation (1) has an attracting periodic orbit,
and for every weight w > 0 the strict global minimizer of w ∑ᵢ fᵢ is an equilibrium. -/
theorem conj_pack (L : E ≃ₗᵢ[ℝ] M) {ι : Type*} [Fintype ι] [Nonempty ι] {c m w : ℝ}
    {u : ι → M} {A : ι → M →L[ℝ] M} (hA : ∀ i, IsSelfAdjoint (A i)) (hm : 0 < m)
    (hlow : ∀ i v, m * ‖v‖ ^ 2 ≤ ⟪v, A i v⟫) (hu : ∑ i, u i = 0) (hw : 0 < w)
    (h0 : clippedFlow c (fun i => quadraticLoss (u i) (A i)) 0 = 0)
    (horb : ∃ γ T, AttractingPeriodicOrbit
      (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T) :
    (∀ i, IsSelfAdjoint (conjOp L (A i)) ∧ ∀ x, fderiv ℝ (_root_.gradient
      (quadraticLoss (L.symm (u i)) (conjOp L (A i)))) x = conjOp L (A i)) ∧
    (∃ m > 0, ∀ i, StrongConvexOn univ m (quadraticLoss (L.symm (u i)) (conjOp L (A i)))) ∧
    (∃ γ T, AttractingPeriodicOrbit
      (clippedFlow c fun i => quadraticLoss (L.symm (u i)) (conjOp L (A i))) γ T) ∧
    ∃ x₀, (∀ x, x ≠ x₀ → w * ∑ i, quadraticLoss (L.symm (u i)) (conjOp L (A i)) x₀ <
        w * ∑ i, quadraticLoss (L.symm (u i)) (conjOp L (A i)) x) ∧
      clippedFlow c (fun i => quadraticLoss (L.symm (u i)) (conjOp L (A i))) x₀ = 0 := by
  have hA' := fun i => conjOp_selfAdjoint L (hA i)
  have hlow' : ∀ i v, m * ‖v‖ ^ 2 ≤ ⟪v, conjOp L (A i) v⟫ := fun i v => by
    rw [conjOp_inner, ← L.norm_map v]
    exact hlow i (L v)
  have hF : (clippedFlow c fun i => quadraticLoss (L.symm (u i)) (conjOp L (A i))) =
      fun v => L.symm (clippedFlow c (fun i => quadraticLoss (u i) (A i)) (L v)) :=
    funext (clippedFlow_conj L c hA)
  obtain ⟨γ, T, hγ⟩ := horb
  refine ⟨fun i => ⟨hA' i, quadraticLoss_hessian (hA' i) _⟩,
    ⟨m, hm, fun i => quadraticLoss_strongConvexOn (hA' i) (hlow' i) _⟩,
    ⟨_, T, by rw [hF]; exact attracting_conj L hγ⟩, 0,
    fun x hx => quadratic_mean_min hm hlow' (by rw [← map_sum, hu, map_zero]) hw x hx, ?_⟩
  rw [hF]
  simp [h0]

end Pack

/-- If all eigenvalues of an operator lie in [lo, hi] with 0 < lo and hi < B lo, they are
positive and any two of them satisfy μ < B ν. -/
theorem ratio_of_range {lo hi B μ ν : ℝ} (hlo : 0 < lo) (hr : hi < B * lo)
    (hμ : lo ≤ μ ∧ μ ≤ hi) (hν : lo ≤ ν ∧ ν ≤ hi) : 0 < μ ∧ μ < B * ν := by
  have hB : 0 ≤ B := by nlinarith
  exact ⟨hlo.trans_le hμ.1, by nlinarith [mul_le_mul_of_nonneg_left hν.1 hB]⟩

/-- 1 lies between the extreme eigenvalues of H_η: λ_min(H_η) ≤ 1 ≤ λ_max(H_η). -/
theorem eig_one {η : ℝ} (hη : 0 < η) : botEig η ≤ 1 ∧ 1 ≤ topEig η := by
  obtain ⟨h1, h2⟩ := extreme_inner hη
  have hK : 1 < K := by unfold K; linarith [Real.sqrt_nonneg 2]
  constructor <;> nlinarith [sq_nonneg η]

section Model3

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

omit [InnerProductSpace ℝ Z] [CompleteSpace Z] in
/-- The sum of the vectors (uₖ, 0) is (∑ₖ uₖ, 0). -/
theorem sum_block {ι : Type*} [Fintype ι] (u : ι → V ℝ) :
    ∑ k, toLp 2 (u k, (0 : Z)) = toLp 2 (∑ k, u k, (0 : Z)) := by
  rw [← WithLp.toLp_sum]
  congr 1
  refine Prod.ext ?_ ?_ <;> simp [Prod.fst_sum, Prod.snd_sum]

omit [CompleteSpace Z] in
/-- Every eigenvalue μ of the extended Hessian Aᵢ ⊕ 2c I of the eight losses satisfies
2c λ_min(H_η) ≤ μ ≤ 2c λ_max(H_η). -/
theorem eight_block_eig {c η μ : ℝ} (hc : 0 < c) (hη : 0 < η) (hcap : η ≤ cap) (i : Fin 8)
    (h : Module.End.HasEigenvalue (blockOp (Z := Z) (eightA c η i) (2 * c) :
      WithLp 2 (V ℝ × Z) →ₗ[ℝ] WithLp 2 (V ℝ × Z)) μ) :
    2 * c * botEig η ≤ μ ∧ μ ≤ 2 * c * topEig η := by
  have hc2 : (0 : ℝ) ≤ 2 * c := by positivity
  rcases blockOp_eigenvalue h with h1 | rfl
  · obtain ⟨j, rfl⟩ := seedB_eigenvalue hc (frameIndex i) h1
    obtain ⟨-, hj, hj'⟩ := eig_range hη hcap j
    exact ⟨mul_le_mul_of_nonneg_left hj hc2, mul_le_mul_of_nonneg_left hj' hc2⟩
  · obtain ⟨h1, h2⟩ := eig_one hη
    constructor <;> nlinarith

/-- The eight extended losses (x, z) ↦ ⟪uᵢ, x⟫ + ½ ⟪x, Aᵢ x⟫ + c ‖z‖² on ℝ³ × Z (Hessian
Aᵢ ⊕ 2c I, zero linear coefficient on Z): the Hessians are self-adjoint with lower bound
2c λ_min(H_η), the linear terms sum to zero, 0 is an equilibrium of equation (1), and the
orbit of `eight_orbit` times {0} is an attracting periodic orbit. -/
theorem eight_block {c η : ℝ} (hc : 0 < c) (hη : 0 < η) (hcap : η ≤ cap) :
    (∀ i, IsSelfAdjoint (blockOp (Z := Z) (eightA c η i) (2 * c))) ∧
    (∀ i w, 2 * c * botEig η * ‖w‖ ^ 2 ≤ ⟪w, blockOp (Z := Z) (eightA c η i) (2 * c) w⟫) ∧
    ∑ i, toLp 2 (eightU c i, (0 : Z)) = 0 ∧
    clippedFlow c (fun i => quadraticLoss (toLp 2 (eightU c i, (0 : Z)))
      (blockOp (eightA c η i) (2 * c))) 0 = 0 ∧
    ∃ γ T, AttractingPeriodicOrbit (clippedFlow c fun i =>
      quadraticLoss (toLp 2 (eightU c i, (0 : Z))) (blockOp (eightA c η i) (2 * c))) γ T := by
  have hA := fun i => eightA_selfAdjoint c η i
  have hb1 := (eig_one hη).1
  have hG : clippedFlow c (fun i => quadraticLoss (eightU c i) (eightA c η i)) 0 = 0 := by
    have h := eight_flow c η 0
    rw [flow_cap_scale hc, show clippedField (1 / 2) η 0 = 0 from field_zero _ _,
      smul_zero] at h
    simpa using h
  obtain ⟨γ, T, hγ⟩ := eight_orbit hc hη hcap
  refine ⟨fun i => blockOp_selfAdjoint (hA i) _,
    fun i => blockOp_inner_lower (eight_inner_lower hc hη hcap i) (by nlinarith),
    by rw [sum_block, eightU_sum]; rfl, ?_,
    ⟨_, T, model_attracting hc hA (fun _ => by positivity) hγ⟩⟩
  have h := model_flow_zero (Z := Z) c (u := eightU c) hA (fun _ => 2 * c) 0
  rw [hG] at h
  exact h

/-- Linear terms of the ten losses on ℝ³: the eight uᵢ and ±M e₃. -/
def tenU (c M : ℝ) : Fin 8 ⊕ Fin 2 → V ℝ := Sum.elim (eightU c) (fun j => ![M, -M] j • tenAxis)

/-- Hessians of the ten losses on ℝ³: the eight Aᵢ and B_bal twice. -/
def tenA (c η l : ℝ) : Fin 8 ⊕ Fin 2 → V ℝ →L[ℝ] V ℝ :=
  Sum.elim (eightA c η) (fun _ => tenB c η l)

/-- Coefficients of the identity block of the ten extended Hessians: 2c for the eight losses
and 5λ - 4 (2c) for the pair, so that the mean Hessian is λ I on the whole space. -/
def tenKappa (c l : ℝ) : Fin 8 ⊕ Fin 2 → ℝ :=
  Sum.elim (fun _ => 2 * c) (fun _ => 5 * l - 4 * (2 * c))

/-- The ten losses on ℝ³ written with `tenU` and `tenA` are the ten losses of
`mean_isotropy_three`. -/
theorem tenU_tenA (c η l M : ℝ) :
    (fun k => quadraticLoss (tenU c M k) (tenA c η l k)) =
      Sum.elim (fun i => quadraticLoss (eightU c i) (eightA c η i))
        (fun j => quadraticLoss (![M, -M] j • EuclideanSpace.single 2 1) (tenB c η l)) := by
  funext k
  rcases k with i | j <;> rfl

/-- For c > 0 and η in (0, cap], 2c ≤ c (a² - η²) ≤ 2c (a² + 3): the identity coefficient 2c
lies below the smallest eigenvalue of the mean Hessian on ℝ³. -/
theorem two_c_le {c η : ℝ} (hc : 0 < c) (hη : 0 < η) (hcap : η ≤ cap) :
    2 * c ≤ c * (a ^ 2 - η ^ 2) ∧ c * (a ^ 2 - η ^ 2) ≤ 2 * c * (a ^ 2 + 3) := by
  have h1 : η ≤ 1 := hcap.trans (by norm_num [cap])
  have h2 : η ^ 2 ≤ 1 := by nlinarith
  have h3 := sqrt_two_bounds.1
  constructor
  · rw [a_sq]
    nlinarith
  · nlinarith [mul_nonneg hc.le (sq_nonneg a), mul_nonneg hc.le (sq_nonneg η)]

omit [CompleteSpace Z] in
/-- Every eigenvalue μ of the extended B_bal ⊕ (5λ - 8c) I satisfies
5λ - 4M₀ ≤ μ ≤ 5λ - 4 (2c), where M₀ = 2c (a² + 3). -/
theorem ten_block_eig {c η l μ : ℝ} (hc : 0 < c) (hη : 0 < η) (hcap : η ≤ cap)
    (h : Module.End.HasEigenvalue (blockOp (Z := Z) (tenB c η l) (5 * l - 4 * (2 * c)) :
      WithLp 2 (V ℝ × Z) →ₗ[ℝ] WithLp 2 (V ℝ × Z)) μ) :
    5 * l - 4 * (2 * c * (a ^ 2 + 3)) ≤ μ ∧ μ ≤ 5 * l - 4 * (2 * c) := by
  obtain ⟨h1, h2⟩ := two_c_le hc hη hcap
  rcases blockOp_eigenvalue h with h3 | rfl
  · rcases tenB_eigenvalue h3 with rfl | rfl <;> constructor <;> linarith
  · constructor <;> linarith

/-- The ten extended losses on ℝ³ × Z with Hessians Aᵢ ⊕ 2c I and B_bal ⊕ (5λ - 8c) I and linear
terms (uᵢ, 0) and (±M e₃, 0). For B > 1, λ above 4 (B M₀ - 2c) / (5 (B - 1)) with
M₀ = 2c (a² + 3), and M at least `tenThreshold`: the Hessians are self-adjoint with a common
positive lower bound, the linear terms sum to zero, 0 is an equilibrium of equation (1), and
the orbit of `ten_orbit` times {0} is an attracting periodic orbit. -/
theorem ten_block {B c η l M : ℝ} (hc : 0 < c) (hη : 0 < η) (hcap : η ≤ cap) (hB : 1 < B)
    (hl : 4 * (B * (2 * c * (a ^ 2 + 3)) - 2 * c) / (5 * (B - 1)) < l)
    (hM : tenThreshold c η l ≤ M) :
    (∀ k, IsSelfAdjoint (blockOp (Z := Z) (tenA c η l k) (tenKappa c l k))) ∧
    0 < min (2 * c * botEig η) (5 * l - 4 * (2 * c * (a ^ 2 + 3))) ∧
    (∀ k w, min (2 * c * botEig η) (5 * l - 4 * (2 * c * (a ^ 2 + 3))) * ‖w‖ ^ 2 ≤
      ⟪w, blockOp (Z := Z) (tenA c η l k) (tenKappa c l k) w⟫) ∧
    ∑ k, toLp 2 (tenU c M k, (0 : Z)) = 0 ∧
    clippedFlow c (fun k => quadraticLoss (toLp 2 (tenU c M k, (0 : Z)))
      (blockOp (tenA c η l k) (tenKappa c l k))) 0 = 0 ∧
    ∃ γ T, AttractingPeriodicOrbit (clippedFlow c fun k =>
      quadraticLoss (toLp 2 (tenU c M k, (0 : Z))) (blockOp (tenA c η l k) (tenKappa c l k)))
      γ T := by
  have hm2 : 2 * c ≤ 2 * c * (a ^ 2 + 3) := by nlinarith [mul_nonneg hc.le (sq_nonneg a)]
  obtain ⟨hp, -⟩ := balance_margin hm2 hB hl
  have hb := (eig_range hη hcap 0).1
  have hb1 := (eig_one hη).1
  have hA : ∀ k, IsSelfAdjoint (tenA c η l k) := fun k => by
    rcases k with i | j
    · exact eightA_selfAdjoint c η i
    · exact tenB_selfAdjoint c η l
  have hκ : ∀ k, 0 < tenKappa c l k := fun k => by
    rcases k with i | j
    · show 0 < 2 * c
      positivity
    · show 0 < 5 * l - 4 * (2 * c)
      linarith
  have hG : clippedFlow c (fun k => quadraticLoss (tenU c M k) (tenA c η l k)) 0 = 0 := by
    have h := ten_flow c η l M 0
    simp only [tenFlow, tenloss_mean hc, show clippedField (1 / 2) η 0 = 0 from field_zero _ _,
      WithLp.toLp_zero, (pair_cancel c (tenB c η l) tenAxis M (0 : V ℝ)).2] at h
    rw [tenU_tenA]
    simpa using h
  obtain ⟨γ, T, hγ⟩ := ten_orbit hc hη hcap hM
  rw [← tenU_tenA] at hγ
  refine ⟨fun k => blockOp_selfAdjoint (hA k) _, lt_min (by positivity) hp, fun k w => ?_, ?_,
    ?_, ⟨_, T, model_attracting hc hA hκ hγ⟩⟩
  · rcases k with i | j
    · exact blockOp_inner_lower (fun x => (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (sq_nonneg _)).trans (eight_inner_lower hc hη hcap i x))
        ((min_le_left _ _).trans (show 2 * c * botEig η ≤ 2 * c by nlinarith)) w
    · exact blockOp_inner_lower (fun x => (mul_le_mul_of_nonneg_right (min_le_right _ _)
        (sq_nonneg _)).trans (tenB_inner_lower hc x))
        ((min_le_right _ _).trans (show _ ≤ 5 * l - 4 * (2 * c) by linarith)) w
  · rw [sum_block]
    have hs : ∑ k, tenU c M k = 0 := by
      simp [tenU, Fintype.sum_sum_type, eightU_sum, Fin.sum_univ_two, neg_smul]
    rw [hs]
    rfl
  · have h := model_flow_zero (Z := Z) c (u := tenU c M) hA (tenKappa c l) 0
    rw [hG] at h
    exact h

end Model3

section Dim

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The eight linear terms on E for a linear isometry L : E → ℝ³ × Z onto: L⁻¹ (uᵢ, 0). -/
def blockU (L : E ≃ₗᵢ[ℝ] WithLp 2 (V ℝ × Z)) (c : ℝ) (i : Fin 8) : E :=
  L.symm (toLp 2 (eightU c i, 0))

/-- The eight Hessians on E for a linear isometry L : E → ℝ³ × Z onto: L⁻¹ (Aᵢ ⊕ 2c I) L. -/
def blockA (L : E ≃ₗᵢ[ℝ] WithLp 2 (V ℝ × Z)) (c η : ℝ) (i : Fin 8) : E →L[ℝ] E :=
  conjOp L (blockOp (eightA c η i) (2 * c))

/-- Theorem 1(2) on E for the explicit losses `blockU`, `blockA` with η = `etaFor B`, for any
linear isometry L : E → ℝ³ × Z onto. -/
theorem sharpness_of_isometry (L : E ≃ₗᵢ[ℝ] WithLp 2 (V ℝ × Z)) {B c : ℝ} (hB : K < B)
    (hc : 0 < c) :
    (∀ i, IsSelfAdjoint (blockA L c (etaFor B) i) ∧ ∀ x, fderiv ℝ (_root_.gradient
      (quadraticLoss (blockU L c i) (blockA L c (etaFor B) i))) x = blockA L c (etaFor B) i) ∧
    (∃ m > 0, ∀ i, StrongConvexOn univ m
      (quadraticLoss (blockU L c i) (blockA L c (etaFor B) i))) ∧
    (∀ i μ, Module.End.HasEigenvalue (blockA L c (etaFor B) i : E →ₗ[ℝ] E) μ → 0 < μ) ∧
    (∀ i μ ν, Module.End.HasEigenvalue (blockA L c (etaFor B) i : E →ₗ[ℝ] E) μ →
      Module.End.HasEigenvalue (blockA L c (etaFor B) i : E →ₗ[ℝ] E) ν → μ < B * ν) ∧
    (∃ γ T, AttractingPeriodicOrbit
      (clippedFlow c fun i => quadraticLoss (blockU L c i) (blockA L c (etaFor B) i)) γ T) ∧
    ∃ x₀, (∀ x, x ≠ x₀ →
        (1 / 8 : ℝ) * ∑ i, quadraticLoss (blockU L c i) (blockA L c (etaFor B) i) x₀ <
        (1 / 8 : ℝ) * ∑ i, quadraticLoss (blockU L c i) (blockA L c (etaFor B) i) x) ∧
      clippedFlow c (fun i => quadraticLoss (blockU L c i) (blockA L c (etaFor B) i)) x₀ = 0 := by
  obtain ⟨hη, hcap, -, -, hκ⟩ := condition_budget hB
  have hb := (eig_range hη hcap 0).1
  obtain ⟨hA, hlow, hu, h0, horb⟩ := eight_block (Z := Z) hc hη hcap
  obtain ⟨h1, h2, h3, h4⟩ :=
    conj_pack L hA (by positivity) hlow hu (by norm_num : (0 : ℝ) < 1 / 8) h0 horb
  have hr : 2 * c * topEig (etaFor B) < B * (2 * c * botEig (etaFor B)) := by
    have hκ' : topEig (etaFor B) / botEig (etaFor B) < B := hκ
    have ht := (div_lt_iff₀ hb).mp hκ'
    nlinarith [mul_lt_mul_of_pos_left ht (by positivity : (0 : ℝ) < 2 * c)]
  have hlo : 0 < 2 * c * botEig (etaFor B) := by positivity
  refine ⟨h1, h2, fun i μ hμ => ?_, fun i μ ν hμ hν => ?_, h3, h4⟩
  · have hμ' := eight_block_eig hc hη hcap i (conjOp_eigenvalue L hμ)
    exact (ratio_of_range hlo hr hμ' hμ').1
  · exact (ratio_of_range hlo hr (eight_block_eig hc hη hcap i (conjOp_eigenvalue L hμ))
      (eight_block_eig hc hη hcap i (conjOp_eigenvalue L hν))).2

/-- Theorem 1(3) on E, the ten-loss part, for the explicit losses `blockU`, `blockA` and the
unit vector e = L⁻¹ (e₃, 0), for any linear isometry L : E → ℝ³ × Z onto. The threshold is
λ₀ = 4 (B M₀ - 2c) / (5 (B - 1)) with M₀ = 2c (a² + 3) (condition (balance) with m₀ = 2c, the
smallest eigenvalue of the mean Hessian on E), and M = `tenThreshold`. -/
theorem mean_isotropy_of_isometry (L : E ≃ₗᵢ[ℝ] WithLp 2 (V ℝ × Z)) {B c : ℝ} (hB : K < B)
    (hc : 0 < c) :
    ∃ l₀ : ℝ, ∀ l, l₀ < l → ∃ Bbal : E →L[ℝ] E,
      Bbal = balanceOp ((1 / 8 : ℝ) • ∑ i, blockA L c (etaFor B) i) l ∧
      ∃ (M : ℝ) (f : Fin 8 ⊕ Fin 2 → E → ℝ),
        f = Sum.elim (fun i => quadraticLoss (blockU L c i) (blockA L c (etaFor B) i))
          (fun j => quadraticLoss (![M, -M] j • L.symm (toLp 2 (tenAxis, 0))) Bbal) ∧
        IsSelfAdjoint Bbal ∧
        (∀ k x, fderiv ℝ (_root_.gradient (f k)) x =
          Sum.elim (blockA L c (etaFor B)) (fun _ => Bbal) k) ∧
        (∃ m > 0, ∀ k, StrongConvexOn univ m (f k)) ∧
        (∀ μ, Module.End.HasEigenvalue (Bbal : E →ₗ[ℝ] E) μ → 0 < μ) ∧
        (∀ μ ν, Module.End.HasEigenvalue (Bbal : E →ₗ[ℝ] E) μ →
          Module.End.HasEigenvalue (Bbal : E →ₗ[ℝ] E) ν → μ < B * ν) ∧
        (1 / 10 : ℝ) • (∑ i, blockA L c (etaFor B) i + (2 : ℝ) • Bbal) =
          l • ContinuousLinearMap.id ℝ E ∧
        (∃ γ T, AttractingPeriodicOrbit (clippedFlow c f) γ T) ∧
        ∃ x₀, (∀ x, x ≠ x₀ → (1 / 10 : ℝ) * ∑ k, f k x₀ < (1 / 10 : ℝ) * ∑ k, f k x) ∧
          clippedFlow c f x₀ = 0 := by
  obtain ⟨hη, hcap, -, -, -⟩ := condition_budget hB
  have hB1 : 1 < B := lt_trans (by unfold K; linarith [Real.sqrt_nonneg 2]) hB
  refine ⟨4 * (B * (2 * c * (a ^ 2 + 3)) - 2 * c) / (5 * (B - 1)), fun l hl => ?_⟩
  have hBbal : balanceOp ((1 / 8 : ℝ) • ∑ i, blockA L c (etaFor B) i) l =
      conjOp L (blockOp (tenB c (etaFor B) l) (5 * l - 4 * (2 * c))) := by
    unfold blockA
    rw [conjOp_balance, blockOp_mean, blockOp_balance, eightA_balance]
  have he : ∀ (M : ℝ) (j : Fin 2), L.symm (toLp 2 (tenU c M (Sum.inr j), (0 : Z))) =
      ![M, -M] j • L.symm (toLp 2 (tenAxis, 0)) := fun M j => by
    rw [← L.symm.map_smul, ← WithLp.toLp_smul, Prod.smul_mk, smul_zero]
    rfl
  obtain ⟨hA, hm, hlow, hu, h0, horb⟩ :=
    ten_block (Z := Z) hc hη hcap hB1 hl (le_refl (tenThreshold c (etaFor B) l))
  obtain ⟨h1, h2, h3, h4⟩ :=
    conj_pack L hA hm hlow hu (by norm_num : (0 : ℝ) < 1 / 10) h0 horb
  have hm2 : 2 * c ≤ 2 * c * (a ^ 2 + 3) := by nlinarith [mul_nonneg hc.le (sq_nonneg a)]
  obtain ⟨hp, hr⟩ := balance_margin hm2 hB1 hl
  have hr' : 5 * l - 4 * (2 * c) < B * (5 * l - 4 * (2 * c * (a ^ 2 + 3))) := by
    rw [div_lt_iff₀ hp] at hr
    linarith
  refine ⟨_, hBbal.symm, tenThreshold c (etaFor B) l, _, ?_,
    conjOp_selfAdjoint L (blockOp_selfAdjoint (tenB_selfAdjoint c _ l) _),
    fun k x => ((h1 k).2 x).trans (by rcases k with i | j <;> rfl), h2, fun μ hμ => ?_,
    fun μ ν hμ hν => ?_, by rw [← hBbal]; exact balanceOp_mean _ l, h3, h4⟩
  · funext k
    rcases k with i | j
    · rfl
    · show quadraticLoss _ _ = quadraticLoss _ _
      rw [he]
      rfl
  · have hμ' := ten_block_eig hc hη hcap (conjOp_eigenvalue L hμ)
    exact (ratio_of_range hp hr' hμ' hμ').1
  · exact (ratio_of_range hp hr' (ten_block_eig hc hη hcap (conjOp_eigenvalue L hμ))
      (ten_block_eig hc hη hcap (conjOp_eigenvalue L hν))).2

end Dim

/-- Theorem 1(2) in every dimension at least three. For every finite-dimensional real inner
product space E with dim E ≥ 3, every B > K = 5 + 4√2 and every cap c > 0 there are eight
quadratic losses fᵢ(v) = ⟪uᵢ, v⟫ + ½ ⟪v, Aᵢ v⟫ on E, i ∈ Fin 8, such that: each Aᵢ is
self-adjoint and is the Hessian of fᵢ at every point; the fᵢ are m-strongly convex for one
m > 0; every eigenvalue of each Aᵢ is positive and any two eigenvalues μ, ν of the same Aᵢ
satisfy μ < B ν; the field of equation (1) with equal weights 1/8 has an attracting periodic
orbit; and the strict global minimizer of the mean loss is an equilibrium of equation (1). The
losses are those of `sharpness_three` with the identity block of Section 3.4 appended: Hessian
Aᵢ ⊕ 2c I and zero linear coefficient on the extra coordinates, written on E by a linear
isometry E → ℝ³ × ℝ^(dim E - 3). -/
theorem sharpness {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : 3 ≤ Module.finrank ℝ E) {B c : ℝ} (hB : K < B) (hc : 0 < c) :
    ∃ (u : Fin 8 → E) (A : Fin 8 → E →L[ℝ] E),
      (∀ i, IsSelfAdjoint (A i) ∧
        ∀ x, fderiv ℝ (_root_.gradient (quadraticLoss (u i) (A i))) x = A i) ∧
      (∃ m > 0, ∀ i, StrongConvexOn univ m (quadraticLoss (u i) (A i))) ∧
      (∀ i μ, Module.End.HasEigenvalue (A i : E →ₗ[ℝ] E) μ → 0 < μ) ∧
      (∀ i μ ν, Module.End.HasEigenvalue (A i : E →ₗ[ℝ] E) μ →
        Module.End.HasEigenvalue (A i : E →ₗ[ℝ] E) ν → μ < B * ν) ∧
      (∃ γ T, AttractingPeriodicOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T) ∧
      ∃ x₀, (∀ x, x ≠ x₀ → (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x₀ <
          (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x) ∧
        clippedFlow c (fun i => quadraticLoss (u i) (A i)) x₀ = 0 := by
  obtain ⟨L⟩ := exists_model_isometry hE
  exact ⟨_, _, sharpness_of_isometry L hB hc⟩

/-- Theorem 1(3) in every dimension at least three. For every finite-dimensional real inner
product space E with dim E ≥ 3, every B > K = 5 + 4√2 and every cap c > 0 take the eight
losses fᵢ(v) = ⟪uᵢ, v⟫ + ½ ⟪v, Aᵢ v⟫ of `sharpness` with all their properties and a unit
vector e. There is λ₀ such that for every λ > λ₀, with H̄ = (1/8) ∑ᵢ Aᵢ and
B_bal = 5λ I - 4 H̄, there is M such that the ten losses (the eight fᵢ and the two losses
v ↦ ±M ⟪e, v⟫ + ½ ⟪v, B_bal v⟫), indexed by Fin 8 ⊕ Fin 2, satisfy: B_bal is self-adjoint; each
loss has constant Hessian Aᵢ or B_bal; all ten are m-strongly convex for one m > 0; the
eigenvalues of B_bal are positive and any two of them satisfy μ < B ν; the mean Hessian
(1/10)(∑ᵢ Aᵢ + 2 B_bal) is λ I; the field of equation (1) with equal weights 1/10 has an
attracting periodic orbit; and the strict global minimizer of the mean loss is an equilibrium
of equation (1). -/
theorem mean_isotropy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : 3 ≤ Module.finrank ℝ E) {B c : ℝ} (hB : K < B) (hc : 0 < c) :
    ∃ (u : Fin 8 → E) (A : Fin 8 → E →L[ℝ] E) (e : E), ‖e‖ = 1 ∧
      (∀ i, IsSelfAdjoint (A i) ∧
        ∀ x, fderiv ℝ (_root_.gradient (quadraticLoss (u i) (A i))) x = A i) ∧
      (∃ m > 0, ∀ i, StrongConvexOn univ m (quadraticLoss (u i) (A i))) ∧
      (∀ i μ, Module.End.HasEigenvalue (A i : E →ₗ[ℝ] E) μ → 0 < μ) ∧
      (∀ i μ ν, Module.End.HasEigenvalue (A i : E →ₗ[ℝ] E) μ →
        Module.End.HasEigenvalue (A i : E →ₗ[ℝ] E) ν → μ < B * ν) ∧
      (∃ γ T, AttractingPeriodicOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T) ∧
      (∃ x₀, (∀ x, x ≠ x₀ → (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x₀ <
          (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x) ∧
        clippedFlow c (fun i => quadraticLoss (u i) (A i)) x₀ = 0) ∧
      ∃ l₀ : ℝ, ∀ l, l₀ < l → ∃ Bbal : E →L[ℝ] E,
        Bbal = balanceOp ((1 / 8 : ℝ) • ∑ i, A i) l ∧
        ∃ (M : ℝ) (f : Fin 8 ⊕ Fin 2 → E → ℝ),
          f = Sum.elim (fun i => quadraticLoss (u i) (A i))
            (fun j => quadraticLoss (![M, -M] j • e) Bbal) ∧
          IsSelfAdjoint Bbal ∧
          (∀ k x, fderiv ℝ (_root_.gradient (f k)) x = Sum.elim A (fun _ => Bbal) k) ∧
          (∃ m > 0, ∀ k, StrongConvexOn univ m (f k)) ∧
          (∀ μ, Module.End.HasEigenvalue (Bbal : E →ₗ[ℝ] E) μ → 0 < μ) ∧
          (∀ μ ν, Module.End.HasEigenvalue (Bbal : E →ₗ[ℝ] E) μ →
            Module.End.HasEigenvalue (Bbal : E →ₗ[ℝ] E) ν → μ < B * ν) ∧
          (1 / 10 : ℝ) • (∑ i, A i + (2 : ℝ) • Bbal) = l • ContinuousLinearMap.id ℝ E ∧
          (∃ γ T, AttractingPeriodicOrbit (clippedFlow c f) γ T) ∧
          ∃ x₀, (∀ x, x ≠ x₀ → (1 / 10 : ℝ) * ∑ k, f k x₀ < (1 / 10 : ℝ) * ∑ k, f k x) ∧
            clippedFlow c f x₀ = 0 := by
  obtain ⟨L⟩ := exists_model_isometry hE
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sharpness_of_isometry L hB hc
  refine ⟨blockU L c, blockA L c (etaFor B), L.symm (toLp 2 (tenAxis, 0)), ?_, h1, h2, h3, h4,
    h5, h6, mean_isotropy_of_isometry L hB hc⟩
  rw [LinearIsometryEquiv.norm_map, WithLp.norm_toLp_fst]
  simp [tenAxis]

/-- Theorem 1(2) on ℝ^d for every d ≥ 3 (`sharpness` for E = `EuclideanSpace ℝ (Fin d)`). -/
theorem sharpness_euclidean {d : ℕ} (hd : 3 ≤ d) {B c : ℝ} (hB : K < B) (hc : 0 < c) :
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
      (∃ γ T, AttractingPeriodicOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T) ∧
      ∃ x₀, (∀ x, x ≠ x₀ → (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x₀ <
          (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x) ∧
        clippedFlow c (fun i => quadraticLoss (u i) (A i)) x₀ = 0 :=
  sharpness (by rw [finrank_euclideanSpace_fin]; exact hd) hB hc

/-- For d ≥ 3, ℝ^d is isometric to ℝ³ × ℝ^(d - 3) by the isometry that keeps the first three
coordinates; in particular it sends the third unit vector e₃ of ℝ^d to (e₃, 0). -/
theorem exists_euclidean_isometry {d : ℕ} (hd : 3 ≤ d) :
    ∃ L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] WithLp 2 (V ℝ × EuclideanSpace ℝ (Fin (d - 3))),
      L.symm (toLp 2 (tenAxis, 0)) = EuclideanSpace.single ⟨2, by omega⟩ 1 := by
  refine ⟨(EuclideanSpace.basisFun (Fin d) ℝ).equiv ((EuclideanSpace.basisFun (Fin 3) ℝ).prod
    (EuclideanSpace.basisFun (Fin (d - 3)) ℝ))
    ((finCongr (by omega : d = 3 + (d - 3))).trans finSumFinEquiv.symm), ?_⟩
  have h1 : toLp 2 (tenAxis, (0 : EuclideanSpace ℝ (Fin (d - 3)))) =
      ((EuclideanSpace.basisFun (Fin 3) ℝ).prod
        (EuclideanSpace.basisFun (Fin (d - 3)) ℝ)) (Sum.inl 2) := by
    simp [tenAxis]
  rw [h1, OrthonormalBasis.equiv_symm, OrthonormalBasis.equiv_apply_basis,
    EuclideanSpace.basisFun_apply]
  congr 1

/-- Theorem 1(3) on ℝ^d for every d ≥ 3, with the pair ±M x₃ + ½ ⟪x, B_bal x⟫ of the paper:
`mean_isotropy` for E = `EuclideanSpace ℝ (Fin d)` and e the third unit vector. -/
theorem mean_isotropy_euclidean {d : ℕ} (hd : 3 ≤ d) {B c : ℝ} (hB : K < B) (hc : 0 < c) :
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
      (∃ γ T, AttractingPeriodicOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T) ∧
      (∃ x₀, (∀ x, x ≠ x₀ → (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x₀ <
          (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x) ∧
        clippedFlow c (fun i => quadraticLoss (u i) (A i)) x₀ = 0) ∧
      ∃ l₀ : ℝ, ∀ l, l₀ < l →
        ∃ Bbal : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
        Bbal = balanceOp ((1 / 8 : ℝ) • ∑ i, A i) l ∧
        ∃ (M : ℝ) (f : Fin 8 ⊕ Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ),
          f = Sum.elim (fun i => quadraticLoss (u i) (A i))
            (fun j => quadraticLoss (![M, -M] j • EuclideanSpace.single ⟨2, by omega⟩ 1) Bbal) ∧
          IsSelfAdjoint Bbal ∧
          (∀ k x, fderiv ℝ (_root_.gradient (f k)) x = Sum.elim A (fun _ => Bbal) k) ∧
          (∃ m > 0, ∀ k, StrongConvexOn univ m (f k)) ∧
          (∀ μ, Module.End.HasEigenvalue
            (Bbal : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) μ → 0 < μ) ∧
          (∀ μ ν, Module.End.HasEigenvalue
              (Bbal : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) μ →
            Module.End.HasEigenvalue
              (Bbal : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ν →
            μ < B * ν) ∧
          (1 / 10 : ℝ) • (∑ i, A i + (2 : ℝ) • Bbal) =
            l • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) ∧
          (∃ γ T, AttractingPeriodicOrbit (clippedFlow c f) γ T) ∧
          ∃ x₀, (∀ x, x ≠ x₀ → (1 / 10 : ℝ) * ∑ k, f k x₀ < (1 / 10 : ℝ) * ∑ k, f k x) ∧
            clippedFlow c f x₀ = 0 := by
  obtain ⟨L, hL⟩ := exists_euclidean_isometry hd
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sharpness_of_isometry L hB hc
  have h7 := mean_isotropy_of_isometry L hB hc
  rw [hL] at h7
  exact ⟨blockU L c, blockA L c (etaFor B), h1, h2, h3, h4, h5, h6, h7⟩

end Clipping
