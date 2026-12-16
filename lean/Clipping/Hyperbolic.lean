module

public import Clipping.Sharpness
public import Clipping.ODELocal

@[expose] public section
noncomputable section
namespace Clipping
open Matrix WithLp Set Filter Polynomial
open scoped Topology NNReal

section Def

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Hyperbolic attracting periodic orbit in the spectrum form: γ is a nonconstant T-periodic
solution of x' = F(x) with minimal period T, and for a flow Φ of F (Φ 0 = id, each t ↦ Φ t x a
solution) the derivative D of the time-T map at γ(0) has characteristic polynomial (X - 1) q with
every complex root of q in the open unit disc: the eigenvalue 1 is simple and all other
eigenvalues have modulus below one. -/
def HyperbolicAttractingOrbit (F : E → E) (γ : ℝ → E) (T : ℝ) : Prop :=
  0 < T ∧ (∀ t, HasDerivAt γ (F (γ t)) t) ∧ Function.Periodic γ T ∧
    (∀ t ∈ Ioo 0 T, γ t ≠ γ 0) ∧
    ∃ Φ : ℝ → E → E, (∀ x, Φ 0 x = x) ∧ (∀ t x, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t) ∧
      ∃ D : E →L[ℝ] E, HasFDerivAt (Φ T) D (γ 0) ∧
        ∃ q : ℝ[X], LinearMap.charpoly (D : E →ₗ[ℝ] E) = (X - C 1) * q ∧
          ∀ z : ℂ, (q.map (algebraMap ℝ ℂ)).IsRoot z → ‖z‖ < 1

end Def

/-- The characteristic polynomial of a 3 × 3 upper triangular matrix with diagonal 1, μ, ν. -/
theorem charpoly_upper {μ ν β α₀ α₁ : ℝ} :
    (!![1, β, α₀; 0, μ, α₁; 0, 0, ν] : Matrix (Fin 3) (Fin 3) ℝ).charpoly =
      (X - C 1) * ((X - C μ) * (X - C ν)) := by
  rw [Matrix.charpoly, det_fin_three]
  simp
  ring

/-- An endomorphism of a three-dimensional space with D b₀ = b₀, D b₁ = μ b₁ + β b₀ and
D b₂ = ν b₂ + α₁ b₁ + α₀ b₀ for a basis (b₀, b₁, b₂) has characteristic polynomial
(X - 1)(X - μ)(X - ν). -/
theorem charpoly_triangular {M : Type*} [AddCommGroup M] [Module ℝ M] [Module.Free ℝ M]
    [Module.Finite ℝ M] (b : Module.Basis (Fin 3) ℝ M) (D : M →ₗ[ℝ] M) {μ ν β α₀ α₁ : ℝ}
    (h0 : D (b 0) = b 0) (h1 : D (b 1) = μ • b 1 + β • b 0)
    (h2 : D (b 2) = ν • b 2 + α₁ • b 1 + α₀ • b 0) :
    D.charpoly = (X - C 1) * ((X - C μ) * (X - C ν)) := by
  rw [← LinearMap.charpoly_toMatrix D b, ← charpoly_upper (β := β) (α₀ := α₀) (α₁ := α₁)]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply]
  fin_cases j
  · simp [h0, Module.Basis.repr_self, Finsupp.single_apply]
    fin_cases i <;> simp
  · simp [h1, Module.Basis.repr_self, Finsupp.single_apply]
    fin_cases i <;> simp
  · simp [h2, Module.Basis.repr_self, Finsupp.single_apply]
    fin_cases i <;> simp

/-- The complex roots of (X - μ)(X - ν) with |μ|, |ν| < 1 lie in the open unit disc. -/
theorem roots_in_disc {μ ν : ℝ} (hμ : |μ| < 1) (hν : |ν| < 1) (z : ℂ)
    (hz : (((X - C μ) * (X - C ν) : ℝ[X]).map (algebraMap ℝ ℂ)).IsRoot z) : ‖z‖ < 1 := by
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    IsRoot.def, eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at hz
  rcases hz with rfl | rfl
  · simpa [Complex.norm_real] using hμ
  · simpa [Complex.norm_real] using hν

/-- Transport of a hyperbolic attracting periodic orbit by a continuous linear equivalence L:
if F (L x) = L (G x) for all x, an orbit γ of G gives the orbit L ∘ γ of F, with the derivative
of the time-T map conjugated by L and the same characteristic polynomial. -/
theorem hyperbolic_map {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    (L : E ≃L[ℝ] E') {F : E' → E'} {G : E → E} (hFG : ∀ x, F (L x) = L (G x)) {γ : ℝ → E}
    {T : ℝ} (h : HyperbolicAttractingOrbit G γ T) :
    HyperbolicAttractingOrbit F (fun t => L (γ t)) T := by
  obtain ⟨hT, hd, hp, hmin, Φ, hΦ0, hΦd, D, hD, q, hq, hroots⟩ := h
  have hLd : ∀ (f : ℝ → E) (v : E) (t : ℝ), HasDerivAt f v t →
      HasDerivAt (fun s => L (f s)) (L v) t := fun f v t hf =>
    (L : E →L[ℝ] E').hasFDerivAt.comp_hasDerivAt t hf
  refine ⟨hT, fun t => ?_, fun t => by simp only [hp t], fun t ht he => hmin t ht (L.injective he),
    fun t x => L (Φ t (L.symm x)), fun x => by simp [hΦ0], fun t x => ?_,
    (L : E →L[ℝ] E').comp (D.comp (L.symm : E' →L[ℝ] E)), ?_, q, ?_, hroots⟩
  · rw [hFG]
    exact hLd γ _ t (hd t)
  · rw [hFG]
    exact hLd (fun s => Φ s (L.symm x)) _ t (hΦd t (L.symm x))
  · have h1 : HasFDerivAt (fun x => L.symm x) (L.symm : E' →L[ℝ] E) (L (γ 0)) :=
      (L.symm : E' →L[ℝ] E).hasFDerivAt
    have h2 : HasFDerivAt (Φ T) D (L.symm (L (γ 0))) := by rw [L.symm_apply_apply]; exact hD
    exact (L : E →L[ℝ] E').hasFDerivAt.comp (L (γ 0)) (h2.comp (L (γ 0)) h1)
  · rw [← hq, ← LinearEquiv.charpoly_conj L.toLinearEquiv (D : E →ₗ[ℝ] E)]
    congr 1

/-- Derivative along a curve whose time component is only Lipschitz: let Ψ have Fréchet
derivative J at (T, x₀) with J (a, 0) = 0 for every a, let p have derivative v at ℓ₀ with
p ℓ₀ = x₀, and let |τ ℓ - T| ≤ K |ℓ - ℓ₀| near ℓ₀ with τ ℓ₀ = T. Then ℓ ↦ Ψ (τ ℓ, p ℓ) has
derivative J (0, v) at ℓ₀. -/
theorem hasDerivAt_lipschitz_fst {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Ψ : ℝ × X → ℝ} {J : ℝ × X →L[ℝ] ℝ} {T : ℝ} {x₀ : X} (hΨ : HasFDerivAt Ψ J (T, x₀))
    (hJ : ∀ a : ℝ, J (a, 0) = 0) {τ : ℝ → ℝ} {p : ℝ → X} {ℓ₀ K : ℝ} {v : X}
    (hτ0 : τ ℓ₀ = T) (hp0 : p ℓ₀ = x₀) (hp : HasDerivAt p v ℓ₀)
    (hτ : ∀ᶠ ℓ in 𝓝 ℓ₀, |τ ℓ - T| ≤ K * |ℓ - ℓ₀|) :
    HasDerivAt (fun ℓ => Ψ (τ ℓ, p ℓ)) (J (0, v)) ℓ₀ := by
  have hO1 : (fun ℓ => τ ℓ - T) =O[𝓝 ℓ₀] (fun ℓ => ℓ - ℓ₀) :=
    Asymptotics.IsBigO.of_bound K (hτ.mono fun ℓ h => by simpa [Real.norm_eq_abs] using h)
  have hO2 : (fun ℓ => p ℓ - x₀) =O[𝓝 ℓ₀] (fun ℓ => ℓ - ℓ₀) := by
    have h := hp.isBigO_sub
    rwa [hp0] at h
  have hO : (fun ℓ => (τ ℓ, p ℓ) - (T, x₀)) =O[𝓝 ℓ₀] (fun ℓ => ℓ - ℓ₀) :=
    (hO1.prod_left hO2).congr_left fun ℓ => rfl
  have hτc : Tendsto τ (𝓝 ℓ₀) (𝓝 T) := by
    have h := hO1.trans_tendsto (tendsto_sub_nhds_zero_iff.mpr tendsto_id)
    exact tendsto_sub_nhds_zero_iff.mp h
  have hGt : Tendsto (fun ℓ => (τ ℓ, p ℓ)) (𝓝 ℓ₀) (𝓝 (T, x₀)) :=
    hτc.prodMk_nhds (hp0 ▸ hp.continuousAt.tendsto)
  have h1 := (hΨ.isLittleO.comp_tendsto hGt).trans_isBigO hO
  have h2 : (fun ℓ => J (0, p ℓ - p ℓ₀ - (ℓ - ℓ₀) • v)) =o[𝓝 ℓ₀] (fun ℓ => ℓ - ℓ₀) :=
    ((J.comp (ContinuousLinearMap.inr ℝ ℝ X)).isBigO_comp _ _).trans_isLittleO
      (hasDerivAt_iff_isLittleO.mp hp)
  rw [hasDerivAt_iff_isLittleO]
  refine (h1.add h2).congr_left fun ℓ => ?_
  have hsplit : J ((τ ℓ, p ℓ) - (T, x₀)) = J (0, p ℓ - x₀) := by
    rw [show (τ ℓ, p ℓ) - (T, x₀) = (τ ℓ - T, (0 : X)) + (0, p ℓ - x₀) by simp, map_add, hJ,
      zero_add]
  have hlin : J (0, p ℓ - p ℓ₀ - (ℓ - ℓ₀) • v) = J (0, p ℓ - x₀) - (ℓ - ℓ₀) • J (0, v) := by
    rw [← map_smul, ← map_sub, hp0]
    simp
  simp only [Function.comp_apply, hsplit, hlin]
  rw [hτ0, hp0]
  abel

/-- Derivative of the time-T map for a field on coordinates that is C¹ on a Euclidean ball: let
F be globally Lipschitz with flow Φ, C¹ at every x with ‖x‖ < R, and let ‖Φ t x₀‖ ≤ r < R for
0 ≤ t ≤ T (Euclidean lengths). Then there is D such that Φ has the Fréchet derivative
(s, w) ↦ s F(Φ T x₀) + D w at (T, x₀), the time-T map has derivative D at x₀, and D (y 0) = y T
for every solution y of the variational equation y' = DF(Φ t x₀) y on [0, T]. -/
theorem coord_flow_hasFDerivAt {F : Coord → Coord} {K : ℝ≥0} (hF : LipschitzWith K F)
    {Φ : ℝ → Coord → Coord} (hΦ : ∀ t x, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t)
    (h0 : ∀ x, Φ 0 x = x) {r R : ℝ} (hsm : ∀ x, length3 x < R → ContDiffAt ℝ 1 F x)
    (hr : r < R) {x₀ : Coord} {T : ℝ} (hT : 0 ≤ T)
    (hseg : ∀ t ∈ Icc 0 T, length3 (Φ t x₀) ≤ r) :
    ∃ D : Coord →L[ℝ] Coord,
      HasFDerivAt (fun q : ℝ × Coord => Φ q.1 q.2)
        ((ContinuousLinearMap.fst ℝ ℝ Coord).smulRight (F (Φ T x₀)) +
          D ∘L ContinuousLinearMap.snd ℝ ℝ Coord) (T, x₀) ∧
      HasFDerivAt (Φ T) D x₀ ∧
      ∀ y : ℝ → Coord, (∀ t ∈ Icc 0 T, HasDerivAt y (fderiv ℝ F (Φ t x₀) (y t)) t) →
        D (y 0) = y T := by
  obtain ⟨e, he⟩ : ∃ e : Coord ≃L[ℝ] V ℝ, ⇑e = toLp 2 :=
    ⟨(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm, rfl⟩
  have hlen : ∀ x, ‖e x‖ = length3 x := fun x => by rw [he]; rfl
  set F' : V ℝ → V ℝ := fun w => e (F (e.symm w)) with hF'def
  set Φ' : ℝ → V ℝ → V ℝ := fun t w => e (Φ t (e.symm w)) with hΦ'def
  have hF' : LipschitzWith _ F' :=
    (e : Coord →L[ℝ] V ℝ).lipschitzWith.comp
      (hF.comp (e.symm : V ℝ →L[ℝ] Coord).lipschitzWith)
  have hΦ' : ∀ t w, HasDerivAt (fun s => Φ' s w) (F' (Φ' t w)) t := fun t w =>
    ((e : Coord →L[ℝ] V ℝ).hasFDerivAt.comp_hasDerivAt t (hΦ t (e.symm w))).congr_deriv
      (by simp [hF'def, hΦ'def])
  have h0' : ∀ w, Φ' 0 w = w := fun w => by simp [hΦ'def, h0]
  have hsm' : ContDiffOn ℝ 1 F' (Metric.ball 0 R) := fun w hw => by
    have hw' : length3 (e.symm w) < R := by
      rw [← hlen, e.apply_symm_apply]
      simpa using hw
    exact ((e : Coord →L[ℝ] V ℝ).contDiff.contDiffAt.comp w ((hsm _ hw').comp w
      (e.symm : V ℝ →L[ℝ] Coord).contDiff.contDiffAt)).contDiffWithinAt
  have hseg' : ∀ t ∈ Icc 0 T, Φ' t (e x₀) ∈ Metric.closedBall 0 r := fun t ht => by
    simp only [hΦ'def, e.symm_apply_apply, Metric.mem_closedBall, dist_zero_right, hlen]
    exact hseg t ht
  obtain ⟨D', hJ', hD', hvar'⟩ := ball_flow_hasFDerivAt hF' hΦ' h0' hsm' hr hT hseg'
  refine ⟨(e.symm : V ℝ →L[ℝ] Coord) ∘L D' ∘L (e : Coord →L[ℝ] V ℝ), ?_, ?_, fun y hy => ?_⟩
  · have hP : HasFDerivAt (fun q : ℝ × Coord => (q.1, e q.2))
        ((ContinuousLinearMap.fst ℝ ℝ Coord).prod
          ((e : Coord →L[ℝ] V ℝ) ∘L ContinuousLinearMap.snd ℝ ℝ Coord)) (T, x₀) :=
      ((ContinuousLinearMap.fst ℝ ℝ Coord).prod
        ((e : Coord →L[ℝ] V ℝ) ∘L ContinuousLinearMap.snd ℝ ℝ Coord)).hasFDerivAt
    have h := (e.symm : V ℝ →L[ℝ] Coord).hasFDerivAt.comp (T, x₀) (hJ'.comp (T, x₀) hP)
    have hfun : (fun q : ℝ × Coord => Φ q.1 q.2) =
        (fun w => e.symm w) ∘ (fun q : ℝ × V ℝ => Φ' q.1 q.2) ∘
          (fun q : ℝ × Coord => (q.1, e q.2)) :=
      funext fun q => by simp [hΦ'def]
    rw [hfun]
    refine h.congr_fderiv (ContinuousLinearMap.ext fun q => ?_)
    simp [hF'def, hΦ'def]
  · have hfun : Φ T = (fun w => e.symm w) ∘ Φ' T ∘ (fun x => e x) :=
      funext fun x => by simp [hΦ'def]
    rw [hfun]
    exact (e.symm : V ℝ →L[ℝ] Coord).hasFDerivAt.comp x₀
      (hD'.comp x₀ (e : Coord →L[ℝ] V ℝ).hasFDerivAt)
  · have hy' : ∀ t ∈ Icc 0 T, HasDerivAt (fun s => e (y s))
        (fderiv ℝ F' (Φ' t (e x₀)) (e (y t))) t := by
      intro t ht
      have hz : length3 (Φ t x₀) < R := (hseg t ht).trans_lt hr
      have hFd : HasFDerivAt F (fderiv ℝ F (Φ t x₀)) (e.symm (e (Φ t x₀))) := by
        rw [e.symm_apply_apply]
        exact ((hsm _ hz).differentiableAt one_ne_zero).hasFDerivAt
      have hF'd : HasFDerivAt F' ((e : Coord →L[ℝ] V ℝ) ∘L fderiv ℝ F (Φ t x₀) ∘L
          (e.symm : V ℝ →L[ℝ] Coord)) (e (Φ t x₀)) :=
        (e : Coord →L[ℝ] V ℝ).hasFDerivAt.comp (e (Φ t x₀))
          (hFd.comp (e (Φ t x₀)) (e.symm : V ℝ →L[ℝ] Coord).hasFDerivAt)
      have hΦt : Φ' t (e x₀) = e (Φ t x₀) := by simp [hΦ'def]
      rw [hΦt, hF'd.fderiv]
      exact ((e : Coord →L[ℝ] V ℝ).hasFDerivAt.comp_hasDerivAt t (hy t ht)).congr_deriv
        (by simp)
    have h := hvar' (fun s => e (y s)) hy'
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    rw [h, e.symm_apply_apply]

/-- Transfer of the characteristic polynomial of the time-T map from coordinates to the Euclidean
space: if F(x) = G(x) in coordinates and every derivative at x₀ of the time-T map of every flow
of G has characteristic polynomial P, then so does every derivative at x₀ of the time-T map of
every flow of F. -/
theorem charpoly_of_coord {F : V ℝ → V ℝ} {G : Coord → Coord}
    (hFG : ∀ x, F (toLp 2 x) = toLp 2 (G x)) {x₀ : Coord} {T : ℝ} {P : ℝ[X]}
    (h : ∀ Φ : ℝ → Coord → Coord, (∀ x, Φ 0 x = x) →
      (∀ t x, HasDerivAt (fun s => Φ s x) (G (Φ t x)) t) →
      ∀ D : Coord →L[ℝ] Coord, HasFDerivAt (Φ T) D x₀ →
        LinearMap.charpoly (D : Coord →ₗ[ℝ] Coord) = P) :
    ∀ Φ : ℝ → V ℝ → V ℝ, (∀ x, Φ 0 x = x) →
      (∀ t x, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t) →
      ∀ D : V ℝ →L[ℝ] V ℝ, HasFDerivAt (Φ T) D (toLp 2 x₀) →
        LinearMap.charpoly (D : V ℝ →ₗ[ℝ] V ℝ) = P := by
  intro Φ hΦ0 hΦ D hD
  obtain ⟨e, he⟩ : ∃ e : Coord ≃L[ℝ] V ℝ, ⇑e = toLp 2 :=
    ⟨(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm, rfl⟩
  have hFG' : ∀ y, F (e y) = e (G y) := fun y => by rw [he]; exact hFG y
  have hc := h (fun t x => e.symm (Φ t (e x))) (fun x => by simp [hΦ0]) (fun t x => ?_)
    ((e.symm : V ℝ →L[ℝ] Coord) ∘L D ∘L (e : Coord →L[ℝ] V ℝ)) ?_
  · rw [← hc, ← LinearEquiv.charpoly_conj e.symm.toLinearEquiv (D : V ℝ →ₗ[ℝ] V ℝ)]
    congr 1
  · have h1 := (e.symm : V ℝ →L[ℝ] Coord).hasFDerivAt.comp_hasDerivAt t (hΦ t (e x))
    refine h1.congr_deriv ?_
    have h2 := hFG' (e.symm (Φ t (e x)))
    rw [e.apply_symm_apply] at h2
    simp [h2]
  · have h2 : HasFDerivAt (Φ T) D (e x₀) := by rw [he]; exact hD
    exact (e.symm : V ℝ →L[ℝ] Coord).hasFDerivAt.comp x₀
      (h2.comp x₀ (e : Coord →L[ℝ] V ℝ).hasFDerivAt)

end Clipping
