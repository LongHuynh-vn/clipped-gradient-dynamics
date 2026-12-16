module

public import Clipping.HyperbolicDim

@[expose] public section
noncomputable section
namespace Clipping
open Matrix WithLp Set Filter Polynomial
open scoped Topology NNReal RealInnerProductSpace

/-!
# Hyperbolicity in dimensions above three for the ten losses

The ten losses of `mean_isotropy` are the ten losses of dimension three with the identity block
appended (κ = 2c for the eight losses and 5λ - 8c for the added pair). For M above
`tenThreshold` all ten gradients are strictly clipped on the ball ‖x‖ < 2η and the orbit of the
ten-loss flow lies in ‖x‖ ≤ η, so `model_hyperbolic` applies.
-/

/-- On the Euclidean ball ‖v‖ ≤ 2η every gradient of the ten losses on ℝ³ (cap c > 0,
0 ≤ η ≤ cap, M at least `tenThreshold c η l`) is strictly clipped: its norm exceeds c. -/
theorem ten_saturated {c η l M : ℝ} (hc : 0 < c) (hη : 0 ≤ η) (hcap : η ≤ cap)
    (hM : tenThreshold c η l ≤ M) (k : Fin 8 ⊕ Fin 2) {v : V ℝ} (hv : ‖v‖ ≤ 2 * η) :
    c < ‖tenU c M k + tenA c η l k v‖ := by
  rcases k with i | j
  · exact eight_saturated hc hη hcap i hv
  · have he : ‖tenAxis‖ = 1 := by simp [tenAxis]
    have h1 : η ≤ 1 := hcap.trans (by norm_num [cap])
    have hBv : ‖tenB c η l v‖ ≤ ‖tenB c η l‖ * (η + 1) :=
      ((tenB c η l).le_opNorm v).trans
        (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
    have hM' : c + ‖tenB c η l‖ * (η + 1) < M := by
      have h2 : c + ‖tenB c η l‖ * (η + 1) + 1 ≤ M := (le_max_right _ _).trans hM
      linarith
    obtain ⟨-, h3, h4⟩ := pair_saturated (c := c) he hBv hM'
    have h5 : c < M - ‖tenB c η l‖ * (η + 1) := by linarith
    obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · have e : tenU c M (Sum.inr 0) + tenA c η l (Sum.inr 0) v = tenB c η l v + M • tenAxis := by
        show ![M, -M] 0 • tenAxis + tenB c η l v = _
        simp only [Matrix.cons_val_zero]
        abel
      rw [e]
      linarith
    · have e : tenU c M (Sum.inr 1) + tenA c η l (Sum.inr 1) v = tenB c η l v - M • tenAxis := by
        show ![M, -M] 1 • tenAxis + tenB c η l v = _
        simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_smul]
        abel
      rw [e]
      linarith

/-- The orbit of `ten_orbit_hyperbolic` lies in the Euclidean ball of radius η: for M at least
`tenThreshold c η l`, the field of equation (1) for the ten losses on ℝ³, written with `tenU`
and `tenA`, has a periodic orbit γ with period T that is both an attracting periodic orbit and a
hyperbolic attracting periodic orbit in the spectrum form, with ‖γ t‖ ≤ η for all t. -/
theorem ten_orbit_ball {c η l M : ℝ} (hc : 0 < c) (hη : 0 < η) (hcap : η ≤ cap)
    (hM : tenThreshold c η l ≤ M) :
    ∃ γ T, AttractingPeriodicOrbit
        (clippedFlow c fun k => quadraticLoss (tenU c M k) (tenA c η l k)) γ T ∧
      HyperbolicAttractingOrbit
        (clippedFlow c fun k => quadraticLoss (tenU c M k) (tenA c η l k)) γ T ∧
      ∀ t, ‖γ t‖ ≤ η := by
  rw [tenU_tenA]
  obtain ⟨γ, T, hT, hhyp, hA, ⟨ρ, hρ, htube⟩, hatt, -⟩ := tenloss_hyperbolic hc hη hcap hM
  obtain ⟨L, hL⟩ : ∃ L : Coord ≃L[ℝ] V ℝ, ⇑L = toLp 2 :=
    ⟨(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm, rfl⟩
  have hhyp' := hyperbolic_map L (fun x => by rw [hL]; exact ten_flow c η l M x) hhyp
  rw [hL] at hhyp'
  obtain ⟨-, hd, hp, hmin, -⟩ := hhyp
  refine ⟨fun t => toLp 2 (γ t), T, attracting_of_coord (ten_flow c η l M) hT hd hp hmin hρ
    htube (C := η * Real.log 5 + 2 * (η ^ 3 / 1000)) (r := η ^ 2 * (8 / 10 * c) / 600)
    (by positivity) fun δ hδ hN t ht => ?_, hhyp', fun t => (hA t).2.2⟩
  obtain ⟨s, hs⟩ := hatt δ hδ hN t ht
  refine ⟨s, hs.trans ?_⟩
  have h3 : |δ 0 2| ≤ η ^ 3 / 1000 := hN.2.2
  rw [show η ^ 2 * (8 / 10 * c) / 600 * t = η ^ 2 * (8 / 10 * c) * t / 600 by ring]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-- The ten extended losses on ℝ³ × Z with Z finite-dimensional (Hessians Aᵢ ⊕ 2c I and
B_bal ⊕ (5λ - 8c) I, linear terms (uᵢ, 0) and (±M e₃, 0)), for M at least `tenThreshold c η l`
and all coefficients `tenKappa c l` positive: the field of equation (1) has a periodic orbit with
period T that is both an attracting periodic orbit and a hyperbolic attracting periodic orbit in
the spectrum form. It is the orbit of `ten_orbit_ball` times {0}. -/
theorem ten_model_hyperbolic {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] {c η l M : ℝ} (hc : 0 < c) (hη : 0 < η) (hcap : η ≤ cap)
    (hκ : ∀ k, 0 < tenKappa c l k) (hM : tenThreshold c η l ≤ M) :
    ∃ γ T, AttractingPeriodicOrbit (clippedFlow c fun k =>
        quadraticLoss (toLp 2 (tenU c M k, (0 : Z))) (blockOp (tenA c η l k) (tenKappa c l k)))
        γ T ∧
      HyperbolicAttractingOrbit (clippedFlow c fun k =>
        quadraticLoss (toLp 2 (tenU c M k, (0 : Z))) (blockOp (tenA c η l k) (tenKappa c l k)))
        γ T := by
  have hA : ∀ k, IsSelfAdjoint (tenA c η l k) := fun k => by
    rcases k with i | j
    · exact eightA_selfAdjoint c η i
    · exact tenB_selfAdjoint c η l
  obtain ⟨γ, T, hatt, hhyp, hball⟩ := ten_orbit_ball hc hη hcap hM
  exact ⟨_, T, model_hyperbolic hc hA hκ hatt hhyp (r := η) (R := 2 * η) (by linarith)
    (fun x hx k => ten_saturated hc hη.le hcap hM k hx.le) hball⟩

section DimHyp

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `mean_isotropy_of_isometry` with hyperbolicity: for the eight losses `blockU`, `blockA` on E
with η = `etaFor B`, the unit vector e = L⁻¹ (e₃, 0) and any linear isometry L : E → ℝ³ × Z
onto, the conclusions of `mean_isotropy_of_isometry` hold with the orbit conjunct of the ten
losses strengthened: one periodic orbit is both an attracting periodic orbit and a hyperbolic
attracting periodic orbit in the spectrum form. The threshold is
λ₀ = 4 (B M₀ - 2c) / (5 (B - 1)) with M₀ = 2c (a² + 3), and M = `tenThreshold`. -/
theorem mean_isotropy_hyperbolic_of_isometry (L : E ≃ₗᵢ[ℝ] WithLp 2 (V ℝ × Z)) {B c : ℝ}
    (hB : K < B) (hc : 0 < c) :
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
        (∃ γ T, AttractingPeriodicOrbit (clippedFlow c f) γ T ∧
          HyperbolicAttractingOrbit (clippedFlow c f) γ T) ∧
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
  obtain ⟨h1, h2, -, h4⟩ :=
    conj_pack L hA hm hlow hu (by norm_num : (0 : ℝ) < 1 / 10) h0 horb
  have hm2 : 2 * c ≤ 2 * c * (a ^ 2 + 3) := by nlinarith [mul_nonneg hc.le (sq_nonneg a)]
  obtain ⟨hp, hr⟩ := balance_margin hm2 hB1 hl
  have hr' : 5 * l - 4 * (2 * c) < B * (5 * l - 4 * (2 * c * (a ^ 2 + 3))) := by
    rw [div_lt_iff₀ hp] at hr
    linarith
  have hκ : ∀ k, 0 < tenKappa c l k := fun k => by
    rcases k with i | j
    · show 0 < 2 * c
      positivity
    · show 0 < 5 * l - 4 * (2 * c)
      linarith
  obtain ⟨γ, T, hatt, hhyp⟩ :=
    ten_model_hyperbolic (Z := Z) hc hη hcap hκ (le_refl (tenThreshold c (etaFor B) l))
  have h3 : ∃ γ T, AttractingPeriodicOrbit (clippedFlow c fun k =>
        quadraticLoss (L.symm (toLp 2 (tenU c (tenThreshold c (etaFor B) l) k, (0 : Z))))
          (conjOp L (blockOp (tenA c (etaFor B) l k) (tenKappa c l k)))) γ T ∧
      HyperbolicAttractingOrbit (clippedFlow c fun k =>
        quadraticLoss (L.symm (toLp 2 (tenU c (tenThreshold c (etaFor B) l) k, (0 : Z))))
          (conjOp L (blockOp (tenA c (etaFor B) l k) (tenKappa c l k)))) γ T := by
    rw [funext (clippedFlow_conj L c hA)]
    exact ⟨_, T, attracting_conj L hatt, hyperbolic_conj L hhyp⟩
  refine ⟨_, hBbal.symm, tenThreshold c (etaFor B) l, fun k =>
    quadraticLoss (L.symm (toLp 2 (tenU c (tenThreshold c (etaFor B) l) k, (0 : Z))))
      (conjOp L (blockOp (tenA c (etaFor B) l k) (tenKappa c l k))), ?_,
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

end DimHyp

/-- Theorem 1(3) in every dimension at least three with hyperbolicity in the spectrum form. For
every finite-dimensional real inner product space E with dim E ≥ 3, every B > K = 5 + 4√2 and
every cap c > 0 take the eight losses fᵢ(v) = ⟪uᵢ, v⟫ + ½ ⟪v, Aᵢ v⟫ of `sharpness_hyperbolic`
with all their properties, including the periodic orbit that is both attracting and hyperbolic
in the spectrum form, and a unit vector e. There is λ₀ such that for every λ > λ₀, with
H̄ = (1/8) ∑ᵢ Aᵢ and B_bal = 5λ I - 4 H̄, there is M such that the ten losses (the eight fᵢ and
the two losses v ↦ ±M ⟪e, v⟫ + ½ ⟪v, B_bal v⟫) have all the properties of `mean_isotropy`, and the
field of equation (1) with equal weights 1/10 has a periodic orbit γ with period T that is both
an attracting periodic orbit and a hyperbolic attracting periodic orbit in the spectrum form. -/
theorem mean_isotropy_hyperbolic {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : 3 ≤ Module.finrank ℝ E) {B c : ℝ} (hB : K < B) (hc : 0 < c) :
    ∃ (u : Fin 8 → E) (A : Fin 8 → E →L[ℝ] E) (e : E), ‖e‖ = 1 ∧
      (∀ i, IsSelfAdjoint (A i) ∧
        ∀ x, fderiv ℝ (_root_.gradient (quadraticLoss (u i) (A i))) x = A i) ∧
      (∃ m > 0, ∀ i, StrongConvexOn univ m (quadraticLoss (u i) (A i))) ∧
      (∀ i μ, Module.End.HasEigenvalue (A i : E →ₗ[ℝ] E) μ → 0 < μ) ∧
      (∀ i μ ν, Module.End.HasEigenvalue (A i : E →ₗ[ℝ] E) μ →
        Module.End.HasEigenvalue (A i : E →ₗ[ℝ] E) ν → μ < B * ν) ∧
      (∃ γ T, AttractingPeriodicOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T ∧
        HyperbolicAttractingOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T) ∧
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
          (∃ γ T, AttractingPeriodicOrbit (clippedFlow c f) γ T ∧
            HyperbolicAttractingOrbit (clippedFlow c f) γ T) ∧
          ∃ x₀, (∀ x, x ≠ x₀ → (1 / 10 : ℝ) * ∑ k, f k x₀ < (1 / 10 : ℝ) * ∑ k, f k x) ∧
            clippedFlow c f x₀ = 0 := by
  obtain ⟨L⟩ := exists_model_isometry hE
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sharpness_hyperbolic_of_isometry L hB hc
  refine ⟨blockU L c, blockA L c (etaFor B), L.symm (toLp 2 (tenAxis, 0)), ?_, h1, h2, h3, h4,
    h5, h6, mean_isotropy_hyperbolic_of_isometry L hB hc⟩
  rw [LinearIsometryEquiv.norm_map, WithLp.norm_toLp_fst]
  simp [tenAxis]

/-- Theorem 1(3) on ℝ^d for every d ≥ 3 with hyperbolicity in the spectrum form, with the pair
±M x₃ + ½ ⟪x, B_bal x⟫ of the paper: `mean_isotropy_hyperbolic` for E = `EuclideanSpace ℝ (Fin d)`
and e the third unit vector. -/
theorem mean_isotropy_euclidean_hyperbolic {d : ℕ} (hd : 3 ≤ d) {B c : ℝ} (hB : K < B)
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
          (∃ γ T, AttractingPeriodicOrbit (clippedFlow c f) γ T ∧
            HyperbolicAttractingOrbit (clippedFlow c f) γ T) ∧
          ∃ x₀, (∀ x, x ≠ x₀ → (1 / 10 : ℝ) * ∑ k, f k x₀ < (1 / 10 : ℝ) * ∑ k, f k x) ∧
            clippedFlow c f x₀ = 0 := by
  obtain ⟨L, hL⟩ := exists_euclidean_isometry hd
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sharpness_hyperbolic_of_isometry L hB hc
  have h7 := mean_isotropy_hyperbolic_of_isometry L hB hc
  rw [hL] at h7
  exact ⟨blockU L c, blockA L c (etaFor B), h1, h2, h3, h4, h5, h6, h7⟩

end Clipping
