module

public import Clipping.Hyperbolic
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

@[expose] public section
noncomputable section
namespace Clipping
open WithLp Set Filter Polynomial
open scoped Topology NNReal

/-!
# The spectrum with an added symmetric block

Let F be a globally Lipschitz field on the product X × Z with the 2-norm, with flow Φ. Suppose
that F restricts to a field G on X × {0} and commutes with id × R for every linear isometry R of
Z. This file computes the derivative of the time-T map of Φ at a point (x₀, 0): it maps (v, 0) to
(D v, 0), where D is the derivative of the time-T map of G at x₀, and it maps (0, ζ) to
(0, lam ζ) for one real number lam. Its characteristic polynomial is the one of D times
(X - lam) ^ dim Z. A bound ‖(Φ T w)₂‖ ≤ θ ‖w₂‖ near (x₀, 0) gives |lam| ≤ θ, so a hyperbolic
attracting periodic orbit of G stays one for F when θ < 1.
-/

section Scalar

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- A continuous linear map of a real inner product space that commutes with every linear
isometry is a scalar multiple of the identity. -/
theorem commute_isometry_scalar (B : Z →L[ℝ] Z)
    (hB : ∀ (R : Z ≃ₗᵢ[ℝ] Z) (ζ : Z), B (R ζ) = R (B ζ)) : ∃ lam : ℝ, ∀ ζ, B ζ = lam • ζ := by
  by_cases h : ∃ e : Z, e ≠ 0
  · obtain ⟨e, he⟩ := h
    obtain ⟨u, hu⟩ : ∃ u : Z, u = ‖e‖⁻¹ • e := ⟨_, rfl⟩
    have hu1 : ‖u‖ = 1 := by rw [hu]; exact norm_smul_inv_norm he
    -- `B u` is fixed by the reflection in the line of `u`, hence lies on that line.
    have hfix : (ℝ ∙ u).reflection (B u) = B u := by
      rw [← hB, Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self u)]
    obtain ⟨lam, hlam⟩ := Submodule.mem_span_singleton.mp
      ((Submodule.reflection_eq_self_iff (B u)).mp hfix)
    refine ⟨lam, fun ζ => ?_⟩
    by_cases hζ : ζ = 0
    · simp [hζ]
    · -- A reflection maps `u` to the unit vector `v` in the direction of `ζ`.
      obtain ⟨v, hv⟩ : ∃ v : Z, v = ‖ζ‖⁻¹ • ζ := ⟨_, rfl⟩
      have hv1 : ‖v‖ = 1 := by rw [hv]; exact norm_smul_inv_norm hζ
      have hR : (ℝ ∙ (u - v))ᗮ.reflection u = v := Submodule.reflection_sub (hu1.trans hv1.symm)
      have h1 : B v = lam • v := by
        calc B v = B ((ℝ ∙ (u - v))ᗮ.reflection u) := by rw [hR]
          _ = (ℝ ∙ (u - v))ᗮ.reflection (B u) := hB _ u
          _ = (ℝ ∙ (u - v))ᗮ.reflection (lam • u) := by rw [hlam]
          _ = lam • v := by rw [map_smul, hR]
      have hζv : ζ = ‖ζ‖ • v := by rw [hv, smul_inv_smul₀ (norm_ne_zero_iff.mpr hζ)]
      have h2 : B (‖ζ‖ • v) = lam • (‖ζ‖ • v) := by rw [map_smul, h1, smul_comm]
      rwa [← hζv] at h2
  · refine ⟨0, fun ζ => ?_⟩
    have hζ : ζ = 0 := by_contra fun hne => h ⟨ζ, hne⟩
    simp [hζ]

/-- The characteristic polynomial of the multiplication by lam on a finite-dimensional real
space Z is (X - lam) ^ dim Z. -/
theorem scalar_charpoly [FiniteDimensional ℝ Z] (lam : ℝ) :
    LinearMap.charpoly ((lam • ContinuousLinearMap.id ℝ Z : Z →L[ℝ] Z) : Z →ₗ[ℝ] Z) =
      (Polynomial.X - C lam) ^ Module.finrank ℝ Z := by
  have h := LinearMap.charpoly_sub_smul (0 : Module.End ℝ Z) (-lam)
  have e : ((lam • ContinuousLinearMap.id ℝ Z : Z →L[ℝ] Z) : Z →ₗ[ℝ] Z) = 0 - (-lam) • 1 := by
    ext ζ
    simp
  rw [e, h, LinearMap.charpoly_zero]
  simp [sub_eq_add_neg]

end Scalar

section Block

variable {X Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- The block diagonal map (x, z) ↦ (D x, A z) on the product X × Z with the 2-norm. -/
def blockMap (D : X →L[ℝ] X) (A : Z →L[ℝ] Z) : WithLp 2 (X × Z) →L[ℝ] WithLp 2 (X × Z) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ X Z).symm : X × Z →L[ℝ] WithLp 2 (X × Z)) ∘L
    D.prodMap A ∘L
      ((WithLp.prodContinuousLinearEquiv 2 ℝ X Z : WithLp 2 (X × Z) ≃L[ℝ] X × Z) :
        WithLp 2 (X × Z) →L[ℝ] X × Z)

/-- The block diagonal map sends w to (D w₁, A w₂). -/
theorem blockMap_apply (D : X →L[ℝ] X) (A : Z →L[ℝ] Z) (w : WithLp 2 (X × Z)) :
    blockMap D A w = toLp 2 (D w.fst, A w.snd) :=
  rfl

/-- The characteristic polynomial of a block diagonal map is the product of the characteristic
polynomials of its two blocks. -/
theorem blockMap_charpoly [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z] (D : X →L[ℝ] X)
    (A : Z →L[ℝ] Z) :
    LinearMap.charpoly (blockMap D A : WithLp 2 (X × Z) →ₗ[ℝ] WithLp 2 (X × Z)) =
      LinearMap.charpoly (D : X →ₗ[ℝ] X) * LinearMap.charpoly (A : Z →ₗ[ℝ] Z) := by
  have h : (blockMap D A : WithLp 2 (X × Z) →ₗ[ℝ] WithLp 2 (X × Z)) =
      (WithLp.linearEquiv 2 ℝ (X × Z)).symm.conj ((D : X →ₗ[ℝ] X).prodMap (A : Z →ₗ[ℝ] Z)) :=
    LinearMap.ext fun w => rfl
  rw [h, LinearEquiv.charpoly_conj, LinearMap.charpoly_prodMap]

/-- The flow of a field on X × Z that restricts to G on X × {0}: if F (x, 0) = (G x, 0) for
all x, with F globally Lipschitz, then Φ t (x, 0) = (Ψ t x, 0) for flows Φ of F and Ψ of G. -/
theorem block_flow_fst {F : WithLp 2 (X × Z) → WithLp 2 (X × Z)} {K : ℝ≥0}
    (hF : LipschitzWith K F) {Φ : ℝ → WithLp 2 (X × Z) → WithLp 2 (X × Z)}
    (hΦ : ∀ t w, HasDerivAt (fun s => Φ s w) (F (Φ t w)) t) (hΦ0 : ∀ w, Φ 0 w = w)
    {G : X → X} {Ψ : ℝ → X → X} (hΨ : ∀ t x, HasDerivAt (fun s => Ψ s x) (G (Ψ t x)) t)
    (hΨ0 : ∀ x, Ψ 0 x = x) (hF0 : ∀ x, F (toLp 2 (x, 0)) = toLp 2 (G x, 0)) (t : ℝ) (x : X) :
    Φ t (toLp 2 (x, 0)) = toLp 2 (Ψ t x, 0) := by
  obtain ⟨ι, hι⟩ : ∃ ι : X →L[ℝ] WithLp 2 (X × Z), ∀ y, ι y = toLp 2 (y, 0) :=
    ⟨((WithLp.prodContinuousLinearEquiv 2 ℝ X Z).symm : X × Z →L[ℝ] WithLp 2 (X × Z)) ∘L
      ContinuousLinearMap.inl ℝ X Z, fun _ => rfl⟩
  have hl : ∀ T : ℝ, ∃ K' : ℝ≥0, ∀ τ ∈ Icc (-T) T, LipschitzWith K' ((fun _ : ℝ => F) τ) :=
    fun _ => ⟨K, fun _ _ => hF⟩
  have hδ : ∀ s, HasDerivAt (fun τ => ι (Ψ τ x)) (F (ι (Ψ s x))) s := fun s => by
    rw [hι, hF0, ← hι]
    exact ι.hasFDerivAt.comp_hasDerivAt s (hΨ s x)
  have h := ode_unique (f := fun _ => F) hl (γ := fun τ => Φ τ (toLp 2 (x, 0)))
    (δ := fun τ => ι (Ψ τ x)) (fun τ => hΦ τ _) hδ (t₀ := 0) (by simp [hΦ0, hΨ0, hι])
  have h' : Φ t (toLp 2 (x, 0)) = ι (Ψ t x) := congrFun h t
  rwa [hι] at h'

/-- The flow of a field on X × Z that commutes with id × R, for a linear isometry R of Z,
commutes with id × R: Φ t (w₁, R w₂) = ((Φ t w)₁, R (Φ t w)₂). The field is globally
Lipschitz. -/
theorem block_flow_isometry {F : WithLp 2 (X × Z) → WithLp 2 (X × Z)} {K : ℝ≥0}
    (hF : LipschitzWith K F) {Φ : ℝ → WithLp 2 (X × Z) → WithLp 2 (X × Z)}
    (hΦ : ∀ t w, HasDerivAt (fun s => Φ s w) (F (Φ t w)) t) (hΦ0 : ∀ w, Φ 0 w = w)
    (R : Z ≃ₗᵢ[ℝ] Z)
    (hsym : ∀ w : WithLp 2 (X × Z),
      F (toLp 2 (w.fst, R w.snd)) = toLp 2 ((F w).fst, R (F w).snd))
    (t : ℝ) (w : WithLp 2 (X × Z)) :
    Φ t (toLp 2 (w.fst, R w.snd)) = toLp 2 ((Φ t w).fst, R (Φ t w).snd) := by
  obtain ⟨S, hS⟩ : ∃ S : WithLp 2 (X × Z) →L[ℝ] WithLp 2 (X × Z),
      ∀ u, S u = toLp 2 (u.fst, R u.snd) :=
    ⟨blockMap (ContinuousLinearMap.id ℝ X) (R.toContinuousLinearEquiv : Z →L[ℝ] Z),
      fun _ => rfl⟩
  have hl : ∀ T : ℝ, ∃ K' : ℝ≥0, ∀ τ ∈ Icc (-T) T, LipschitzWith K' ((fun _ : ℝ => F) τ) :=
    fun _ => ⟨K, fun _ _ => hF⟩
  have hδ : ∀ s, HasDerivAt (fun τ => S (Φ τ w)) (F (S (Φ s w))) s := fun s => by
    rw [hS, hsym, ← hS]
    exact S.hasFDerivAt.comp_hasDerivAt s (hΦ s w)
  have h := ode_unique (f := fun _ => F) hl (γ := fun τ => Φ τ (toLp 2 (w.fst, R w.snd)))
    (δ := fun τ => S (Φ τ w)) (fun τ => hΦ τ _) hδ (t₀ := 0) (by simp [hΦ0, hS])
  have h' : Φ t (toLp 2 (w.fst, R w.snd)) = S (Φ t w) := congrFun h t
  rwa [hS] at h'

/-- The derivative of the time-T map at a point (x₀, 0) commutes with id × R: if the field
commutes with id × R for a linear isometry R of Z and the time-T map has derivative Dt at
(x₀, 0), then Dt (u₁, R u₂) = ((Dt u)₁, R (Dt u)₂). -/
theorem block_fderiv_isometry {F : WithLp 2 (X × Z) → WithLp 2 (X × Z)} {K : ℝ≥0}
    (hF : LipschitzWith K F) {Φ : ℝ → WithLp 2 (X × Z) → WithLp 2 (X × Z)}
    (hΦ : ∀ t w, HasDerivAt (fun s => Φ s w) (F (Φ t w)) t) (hΦ0 : ∀ w, Φ 0 w = w)
    (R : Z ≃ₗᵢ[ℝ] Z)
    (hsym : ∀ w : WithLp 2 (X × Z),
      F (toLp 2 (w.fst, R w.snd)) = toLp 2 ((F w).fst, R (F w).snd))
    {x₀ : X} {T : ℝ} {Dt : WithLp 2 (X × Z) →L[ℝ] WithLp 2 (X × Z)}
    (hDt : HasFDerivAt (Φ T) Dt (toLp 2 (x₀, 0))) (u : WithLp 2 (X × Z)) :
    Dt (toLp 2 (u.fst, R u.snd)) = toLp 2 ((Dt u).fst, R (Dt u).snd) := by
  obtain ⟨S, hS⟩ : ∃ S : WithLp 2 (X × Z) →L[ℝ] WithLp 2 (X × Z),
      ∀ u, S u = toLp 2 (u.fst, R u.snd) :=
    ⟨blockMap (ContinuousLinearMap.id ℝ X) (R.toContinuousLinearEquiv : Z →L[ℝ] Z),
      fun _ => rfl⟩
  have hfix : S (toLp 2 (x₀, 0)) = toLp 2 (x₀, 0) := by
    rw [hS]
    simp
  have hcomm : Φ T ∘ S = S ∘ Φ T := funext fun w => by
    simp only [Function.comp_apply, hS]
    exact block_flow_isometry hF hΦ hΦ0 R hsym T w
  have h1 : HasFDerivAt (Φ T ∘ S) (Dt ∘L S) (toLp 2 (x₀, 0)) := by
    have hDt' : HasFDerivAt (Φ T) Dt (S (toLp 2 (x₀, 0))) := by rwa [hfix]
    exact hDt'.comp _ S.hasFDerivAt
  have h2 : HasFDerivAt (S ∘ Φ T) (S ∘L Dt) (toLp 2 (x₀, 0)) := S.hasFDerivAt.comp _ hDt
  rw [hcomm] at h1
  have h := congrArg (fun L : WithLp 2 (X × Z) →L[ℝ] WithLp 2 (X × Z) => L u) (h1.unique h2)
  simp only [ContinuousLinearMap.comp_apply, hS] at h
  exact h

/-- The derivative of the time-T map at a point (x₀, 0) on vectors of X × {0}: if
F (x, 0) = (G x, 0) for all x and the time-T maps of F and G have derivatives Dt at (x₀, 0) and
D at x₀, then Dt (v, 0) = (D v, 0). -/
theorem block_fderiv_fst {F : WithLp 2 (X × Z) → WithLp 2 (X × Z)} {K : ℝ≥0}
    (hF : LipschitzWith K F) {Φ : ℝ → WithLp 2 (X × Z) → WithLp 2 (X × Z)}
    (hΦ : ∀ t w, HasDerivAt (fun s => Φ s w) (F (Φ t w)) t) (hΦ0 : ∀ w, Φ 0 w = w)
    {G : X → X} {Ψ : ℝ → X → X} (hΨ : ∀ t x, HasDerivAt (fun s => Ψ s x) (G (Ψ t x)) t)
    (hΨ0 : ∀ x, Ψ 0 x = x) (hF0 : ∀ x, F (toLp 2 (x, 0)) = toLp 2 (G x, 0))
    {x₀ : X} {T : ℝ} {D : X →L[ℝ] X} (hD : HasFDerivAt (Ψ T) D x₀)
    {Dt : WithLp 2 (X × Z) →L[ℝ] WithLp 2 (X × Z)}
    (hDt : HasFDerivAt (Φ T) Dt (toLp 2 (x₀, 0))) (v : X) :
    Dt (toLp 2 (v, 0)) = toLp 2 (D v, 0) := by
  obtain ⟨ι, hι⟩ : ∃ ι : X →L[ℝ] WithLp 2 (X × Z), ∀ y, ι y = toLp 2 (y, 0) :=
    ⟨((WithLp.prodContinuousLinearEquiv 2 ℝ X Z).symm : X × Z →L[ℝ] WithLp 2 (X × Z)) ∘L
      ContinuousLinearMap.inl ℝ X Z, fun _ => rfl⟩
  have hcomm : Φ T ∘ ι = ι ∘ Ψ T := funext fun y => by
    simp only [Function.comp_apply, hι]
    exact block_flow_fst hF hΦ hΦ0 hΨ hΨ0 hF0 T y
  have h1 : HasFDerivAt (Φ T ∘ ι) (Dt ∘L ι) x₀ := by
    have hDt' : HasFDerivAt (Φ T) Dt (ι x₀) := by rwa [hι]
    exact hDt'.comp x₀ ι.hasFDerivAt
  have h2 : HasFDerivAt (ι ∘ Ψ T) (ι ∘L D) x₀ := ι.hasFDerivAt.comp x₀ hD
  rw [hcomm] at h1
  have h := congrArg (fun L : X →L[ℝ] WithLp 2 (X × Z) => L v) (h1.unique h2)
  simp only [ContinuousLinearMap.comp_apply, hι] at h
  exact h

/-- The derivative of the time-T map for a field with an added symmetric block. Let F be
globally Lipschitz on X × Z with flow Φ, with F (x, 0) = (G x, 0) and F commuting with id × R
for every linear isometry R of Z. Let Ψ be a flow of G, let the time-T maps of Ψ and Φ have
derivatives D at x₀ and Dt at (x₀, 0), and let ‖(Φ T w)₂‖ ≤ θ ‖w₂‖ for w near (x₀, 0). Then
there is a real lam with |lam| ≤ θ such that Dt (v, 0) = (D v, 0) and Dt (0, ζ) = (0, lam ζ),
and the characteristic polynomial of Dt is the one of D times (X - lam) ^ dim Z. -/
theorem block_spectrum [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z]
    {F : WithLp 2 (X × Z) → WithLp 2 (X × Z)} {K : ℝ≥0}
    (hF : LipschitzWith K F) {Φ : ℝ → WithLp 2 (X × Z) → WithLp 2 (X × Z)}
    (hΦ : ∀ t w, HasDerivAt (fun s => Φ s w) (F (Φ t w)) t) (hΦ0 : ∀ w, Φ 0 w = w)
    {G : X → X} {Ψ : ℝ → X → X} (hΨ : ∀ t x, HasDerivAt (fun s => Ψ s x) (G (Ψ t x)) t)
    (hΨ0 : ∀ x, Ψ 0 x = x) (hF0 : ∀ x, F (toLp 2 (x, 0)) = toLp 2 (G x, 0))
    (hsym : ∀ (R : Z ≃ₗᵢ[ℝ] Z) (w : WithLp 2 (X × Z)),
      F (toLp 2 (w.fst, R w.snd)) = toLp 2 ((F w).fst, R (F w).snd))
    {x₀ : X} {T : ℝ} {D : X →L[ℝ] X} (hD : HasFDerivAt (Ψ T) D x₀)
    {Dt : WithLp 2 (X × Z) →L[ℝ] WithLp 2 (X × Z)}
    (hDt : HasFDerivAt (Φ T) Dt (toLp 2 (x₀, 0))) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hdec : ∀ᶠ w in 𝓝 (toLp 2 (x₀, (0 : Z))), ‖(Φ T w).snd‖ ≤ θ * ‖w.snd‖) :
    ∃ lam : ℝ, |lam| ≤ θ ∧ (∀ v, Dt (toLp 2 (v, 0)) = toLp 2 (D v, 0)) ∧
      (∀ ζ, Dt (toLp 2 (0, ζ)) = toLp 2 (0, lam • ζ)) ∧
      LinearMap.charpoly (Dt : WithLp 2 (X × Z) →ₗ[ℝ] WithLp 2 (X × Z)) =
        LinearMap.charpoly (D : X →ₗ[ℝ] X) * (Polynomial.X - C lam) ^ Module.finrank ℝ Z := by
  have hfst := block_fderiv_fst hF hΦ hΦ0 hΨ hΨ0 hF0 hD hDt
  have hiso : ∀ (R : Z ≃ₗᵢ[ℝ] Z) (u : WithLp 2 (X × Z)),
      Dt (toLp 2 (u.fst, R u.snd)) = toLp 2 ((Dt u).fst, R (Dt u).snd) :=
    fun R u => block_fderiv_isometry hF hΦ hΦ0 R (hsym R) hDt u
  obtain ⟨ι, hι⟩ : ∃ ι : Z →L[ℝ] WithLp 2 (X × Z), ∀ ζ, ι ζ = toLp 2 (0, ζ) :=
    ⟨((WithLp.prodContinuousLinearEquiv 2 ℝ X Z).symm : X × Z →L[ℝ] WithLp 2 (X × Z)) ∘L
      ContinuousLinearMap.inr ℝ X Z, fun _ => rfl⟩
  -- The isometry -1 of Z shows that Dt maps {0} × Z into itself.
  have hmix : ∀ ζ, (Dt (ι ζ)).fst = 0 := by
    intro ζ
    have h := congrArg WithLp.fst (hiso (LinearIsometryEquiv.neg ℝ) (ι ζ))
    have e1 : toLp 2 ((ι ζ).fst, (LinearIsometryEquiv.neg ℝ) (ι ζ).snd) = ι (-ζ) := by
      rw [hι, hι]
      rfl
    rw [e1, map_neg, map_neg] at h
    have h' : -(Dt (ι ζ)).fst = (Dt (ι ζ)).fst := h
    have h2 : (2 : ℝ) • (Dt (ι ζ)).fst = 0 := by
      rw [two_smul]
      exact (congrArg (· + (Dt (ι ζ)).fst) h'.symm).trans (neg_add_cancel _)
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  -- The block of Dt on Z commutes with every isometry, so it is a scalar.
  obtain ⟨B, hB⟩ : ∃ B : Z →L[ℝ] Z, ∀ ζ, B ζ = (Dt (ι ζ)).snd :=
    ⟨WithLp.sndL 2 ℝ X Z ∘L Dt ∘L ι, fun _ => rfl⟩
  have hBR : ∀ (R : Z ≃ₗᵢ[ℝ] Z) (ζ : Z), B (R ζ) = R (B ζ) := by
    intro R ζ
    have h := congrArg WithLp.snd (hiso R (ι ζ))
    have e1 : toLp 2 ((ι ζ).fst, R (ι ζ).snd) = ι (R ζ) := by
      rw [hι, hι]
      rfl
    rw [e1] at h
    rw [hB, hB]
    exact h
  -- The bound on the second component bounds the block.
  have hzero : (Φ T (toLp 2 (x₀, 0))).snd = 0 := by
    rw [block_flow_fst hF hΦ hΦ0 hΨ hΨ0 hF0]
    rfl
  have hd : HasFDerivAt (fun w => (Φ T w).snd) (WithLp.sndL 2 ℝ X Z ∘L Dt) (toLp 2 (x₀, 0)) :=
    (WithLp.sndL 2 ℝ X Z).hasFDerivAt.comp _ hDt
  have hnorm : ‖WithLp.sndL 2 ℝ X Z ∘L Dt‖ ≤ θ := by
    refine hd.le_of_lip' hθ0 ?_
    filter_upwards [hdec] with w hw
    rw [hzero, sub_zero]
    refine hw.trans (mul_le_mul_of_nonneg_left ?_ hθ0)
    have hs : w.snd = (w - toLp 2 (x₀, 0)).snd := by simp
    rw [hs]
    exact WithLp.norm_snd_le (x := w - toLp 2 (x₀, 0))
  obtain ⟨lam, hlamθ, hlam⟩ : ∃ lam : ℝ, |lam| ≤ θ ∧ ∀ ζ, B ζ = lam • ζ := by
    obtain ⟨lam, hlam⟩ := commute_isometry_scalar B hBR
    by_cases hZ : ∃ ζ : Z, ζ ≠ 0
    · obtain ⟨ζ, hζ⟩ := hZ
      refine ⟨lam, ?_, hlam⟩
      have h1 : ‖lam • ζ‖ ≤ θ * ‖ζ‖ := by
        rw [← hlam ζ, hB]
        calc ‖(Dt (ι ζ)).snd‖ = ‖(WithLp.sndL 2 ℝ X Z ∘L Dt) (ι ζ)‖ := rfl
          _ ≤ ‖WithLp.sndL 2 ℝ X Z ∘L Dt‖ * ‖ι ζ‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ θ * ‖ζ‖ := by
            rw [hι, WithLp.norm_toLp_snd 2 X Z ζ]
            exact mul_le_mul_of_nonneg_right hnorm (norm_nonneg ζ)
      rw [norm_smul, Real.norm_eq_abs] at h1
      exact le_of_mul_le_mul_right h1 (norm_pos_iff.mpr hζ)
    · refine ⟨0, by simpa using hθ0, fun ζ => ?_⟩
      have hζ : ζ = 0 := by_contra fun hne => hZ ⟨ζ, hne⟩
      simp [hζ]
  have hsnd : ∀ ζ, Dt (toLp 2 (0, ζ)) = toLp 2 (0, lam • ζ) := by
    intro ζ
    rw [← hι, ← hlam ζ, hB]
    calc Dt (ι ζ) = toLp 2 ((Dt (ι ζ)).fst, (Dt (ι ζ)).snd) := rfl
      _ = toLp 2 (0, (Dt (ι ζ)).snd) := by rw [hmix ζ]
  refine ⟨lam, hlamθ, hfst, hsnd, ?_⟩
  have hsplit : ∀ w : WithLp 2 (X × Z), w = toLp 2 (w.fst, 0) + toLp 2 (0, w.snd) := by
    intro w
    rw [← WithLp.toLp_add, Prod.mk_add_mk, add_zero, zero_add]
    rfl
  have hDt_eq : Dt = blockMap D (lam • ContinuousLinearMap.id ℝ Z) := by
    refine ContinuousLinearMap.ext fun w => ?_
    calc Dt w = Dt (toLp 2 (w.fst, 0) + toLp 2 (0, w.snd)) := by rw [← hsplit w]
      _ = toLp 2 (D w.fst, 0) + toLp 2 (0, lam • w.snd) := by rw [map_add, hfst, hsnd]
      _ = toLp 2 (D w.fst, lam • w.snd) := by
        rw [← WithLp.toLp_add, Prod.mk_add_mk, add_zero, zero_add]
      _ = blockMap D (lam • ContinuousLinearMap.id ℝ Z) w := rfl
  rw [hDt_eq, blockMap_charpoly, scalar_charpoly]

/-- A hyperbolic attracting periodic orbit stays one when a symmetric contracting block is
added. Let F be globally Lipschitz on X × Z with flow Φ, with F (x, 0) = (G x, 0) and F
commuting with id × R for every linear isometry R of Z. Let γ be a hyperbolic attracting
periodic orbit of G with period T, let the time-T map of Φ be differentiable at (γ 0, 0), and
let ‖(Φ T w)₂‖ ≤ θ ‖w₂‖ for w near (γ 0, 0) with θ < 1. Then t ↦ (γ t, 0) is a hyperbolic
attracting periodic orbit of F with period T. -/
theorem block_hyperbolic [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z]
    {F : WithLp 2 (X × Z) → WithLp 2 (X × Z)} {K : ℝ≥0}
    (hF : LipschitzWith K F) {Φ : ℝ → WithLp 2 (X × Z) → WithLp 2 (X × Z)}
    (hΦ : ∀ t w, HasDerivAt (fun s => Φ s w) (F (Φ t w)) t) (hΦ0 : ∀ w, Φ 0 w = w)
    {G : X → X} (hF0 : ∀ x, F (toLp 2 (x, 0)) = toLp 2 (G x, 0))
    (hsym : ∀ (R : Z ≃ₗᵢ[ℝ] Z) (w : WithLp 2 (X × Z)),
      F (toLp 2 (w.fst, R w.snd)) = toLp 2 ((F w).fst, R (F w).snd))
    {γ : ℝ → X} {T : ℝ} (horb : HyperbolicAttractingOrbit G γ T)
    (hdiff : DifferentiableAt ℝ (Φ T) (toLp 2 (γ 0, 0))) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1)
    (hdec : ∀ᶠ w in 𝓝 (toLp 2 (γ 0, (0 : Z))), ‖(Φ T w).snd‖ ≤ θ * ‖w.snd‖) :
    HyperbolicAttractingOrbit F (fun t => toLp 2 (γ t, (0 : Z))) T := by
  obtain ⟨hT, hd, hp, hmin, Ψ, hΨ0, hΨ, D, hD, q, hq, hroots⟩ := horb
  obtain ⟨lam, hlam, -, -, hchar⟩ :=
    block_spectrum hF hΦ hΦ0 hΨ hΨ0 hF0 hsym hD hdiff.hasFDerivAt hθ0 hdec
  obtain ⟨ι, hι⟩ : ∃ ι : X →L[ℝ] WithLp 2 (X × Z), ∀ y, ι y = toLp 2 (y, 0) :=
    ⟨((WithLp.prodContinuousLinearEquiv 2 ℝ X Z).symm : X × Z →L[ℝ] WithLp 2 (X × Z)) ∘L
      ContinuousLinearMap.inl ℝ X Z, fun _ => rfl⟩
  refine ⟨hT, fun t => ?_, fun t => ?_, fun t ht he => hmin t ht (congrArg WithLp.fst he), Φ,
    hΦ0, hΦ, fderiv ℝ (Φ T) (toLp 2 (γ 0, 0)), hdiff.hasFDerivAt,
    q * (Polynomial.X - C lam) ^ Module.finrank ℝ Z, ?_, fun z hz => ?_⟩
  · rw [hF0]
    simp only [← hι]
    exact ι.hasFDerivAt.comp_hasDerivAt t (hd t)
  · change toLp 2 (γ (t + T), (0 : Z)) = toLp 2 (γ t, 0)
    rw [hp t]
  · rw [hchar, hq, mul_assoc]
  · simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, IsRoot.def, eval_mul, eval_pow, eval_sub, eval_X, eval_C,
      mul_eq_zero] at hz
    rcases hz with hz | hz
    · exact hroots z hz
    · have hz' : z = algebraMap ℝ ℂ lam := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hz)
      rw [hz']
      simpa [Complex.norm_real] using hlam.trans_lt hθ

end Block

end Clipping
