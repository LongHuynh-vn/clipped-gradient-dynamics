module

public import Clipping.ReturnSpectrum

@[expose] public section
noncomputable section
namespace Clipping
open WithLp Set Filter Polynomial
open scoped Topology NNReal RealInnerProductSpace

open Matrix

/-- A single orbit witnessed in both the section and time-T formulations. -/
def PaperOrbit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (F : E → E) (γ : ℝ → E) (T : ℝ) : Prop :=
  PoincareAttractingOrbit F γ T ∧
  ∃ μ ν lam, FactoredCycle F γ T μ ν lam (Module.finrank ℝ E - 3)

theorem model_paper_orbit {Z E : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : E ≃ₗᵢ[ℝ] WithLp 2 (V ℝ × Z))
    {F : WithLp 2 (V ℝ × Z) → WithLp 2 (V ℝ × Z)} {γ : ℝ → WithLp 2 (V ℝ × Z)}
    {T μ ν lam : ℝ} (h : FactoredCycle F γ T μ ν lam (Module.finrank ℝ Z)) :
    PaperOrbit (fun x => L.symm (F (L x))) (fun t => L.symm (γ t)) T := by
  rw [extra_dimension L] at h
  have hh := factored_conj L h
  exact ⟨factored_poincare hh, μ, ν, lam, hh⟩

section Application

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Theorem 1(2) under a chosen isometry, with a C¹ section return. -/
theorem sharpness_poincare_of_isometry (L : E ≃ₗᵢ[ℝ] WithLp 2 (V ℝ × Z)) {B c : ℝ}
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
      PaperOrbit
        (clippedFlow c fun i => quadraticLoss (blockU L c i) (blockA L c (etaFor B) i)) γ T) ∧
    ∃ x₀, (∀ x, x ≠ x₀ →
        (1 / 8 : ℝ) * ∑ i, quadraticLoss (blockU L c i) (blockA L c (etaFor B) i) x₀ <
        (1 / 8 : ℝ) * ∑ i, quadraticLoss (blockU L c i) (blockA L c (etaFor B) i) x) ∧
      clippedFlow c (fun i => quadraticLoss (blockU L c i) (blockA L c (etaFor B) i)) x₀ = 0 := by
  obtain ⟨hη, hcap, -, -, -⟩ := condition_budget hB
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := sharpness_of_isometry L hB hc
  obtain ⟨γ, T, _, μ, ν, -, -, -, -, -, -, -, -, hhyp⟩ :=
    eight_factored (Z := Z) hc hη hcap
  have hF : (clippedFlow c fun i => quadraticLoss (blockU L c i) (blockA L c (etaFor B) i)) =
      fun v => L.symm (clippedFlow c (fun i => quadraticLoss (toLp 2 (eightU c i, (0 : Z)))
        (blockOp (eightA c (etaFor B) i) (2 * c))) (L v)) :=
    funext (clippedFlow_conj L c fun i => blockOp_selfAdjoint (eightA_selfAdjoint c _ i) _)
  refine ⟨h1, h2, h3, h4, ?_, h6⟩
  rw [hF]
  exact ⟨_, T, attracting_conj L hhyp.att, model_paper_orbit L hhyp⟩

/-- Theorem 1(3) under a chosen isometry, with a C¹ section return. -/
theorem mean_isotropy_poincare_of_isometry (L : E ≃ₗᵢ[ℝ] WithLp 2 (V ℝ × Z)) {B c : ℝ}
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
          PaperOrbit (clippedFlow c f) γ T) ∧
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
  obtain ⟨γ, T, _, μ, ν, -, -, -, -, -, -, -, -, hhyp⟩ :=
    ten_factored (Z := Z) hc hη hcap (le_refl (tenThreshold c (etaFor B) l)) hκ
  have h3 : ∃ γ T, AttractingPeriodicOrbit (clippedFlow c fun k =>
        quadraticLoss (L.symm (toLp 2 (tenU c (tenThreshold c (etaFor B) l) k, (0 : Z))))
          (conjOp L (blockOp (tenA c (etaFor B) l k) (tenKappa c l k)))) γ T ∧
      PaperOrbit (clippedFlow c fun k =>
        quadraticLoss (L.symm (toLp 2 (tenU c (tenThreshold c (etaFor B) l) k, (0 : Z))))
          (conjOp L (blockOp (tenA c (etaFor B) l k) (tenKappa c l k)))) γ T := by
    rw [funext (clippedFlow_conj L c hA)]
    exact ⟨_, T, attracting_conj L hhyp.att, model_paper_orbit L hhyp⟩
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

end Application

/-- Theorem 1(2) in any finite-dimensional inner product space of dimension at least three, with a C¹ section return. -/
theorem sharpness_poincare {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : 3 ≤ Module.finrank ℝ E) {B c : ℝ} (hB : K < B) (hc : 0 < c) :
    ∃ (u : Fin 8 → E) (A : Fin 8 → E →L[ℝ] E),
      (∀ i, IsSelfAdjoint (A i) ∧
        ∀ x, fderiv ℝ (_root_.gradient (quadraticLoss (u i) (A i))) x = A i) ∧
      (∃ m > 0, ∀ i, StrongConvexOn univ m (quadraticLoss (u i) (A i))) ∧
      (∀ i μ, Module.End.HasEigenvalue (A i : E →ₗ[ℝ] E) μ → 0 < μ) ∧
      (∀ i μ ν, Module.End.HasEigenvalue (A i : E →ₗ[ℝ] E) μ →
        Module.End.HasEigenvalue (A i : E →ₗ[ℝ] E) ν → μ < B * ν) ∧
      (∃ γ T, AttractingPeriodicOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T ∧
        PaperOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T) ∧
      ∃ x₀, (∀ x, x ≠ x₀ → (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x₀ <
          (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x) ∧
        clippedFlow c (fun i => quadraticLoss (u i) (A i)) x₀ = 0 := by
  obtain ⟨L⟩ := exists_model_isometry hE
  exact ⟨_, _, sharpness_poincare_of_isometry L hB hc⟩

/-- Theorem 1(3) in any finite-dimensional inner product space of dimension at least three, with a C¹ section return. -/
theorem mean_isotropy_poincare {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : 3 ≤ Module.finrank ℝ E) {B c : ℝ} (hB : K < B) (hc : 0 < c) :
    ∃ (u : Fin 8 → E) (A : Fin 8 → E →L[ℝ] E) (e : E), ‖e‖ = 1 ∧
      (∀ i, IsSelfAdjoint (A i) ∧
        ∀ x, fderiv ℝ (_root_.gradient (quadraticLoss (u i) (A i))) x = A i) ∧
      (∃ m > 0, ∀ i, StrongConvexOn univ m (quadraticLoss (u i) (A i))) ∧
      (∀ i μ, Module.End.HasEigenvalue (A i : E →ₗ[ℝ] E) μ → 0 < μ) ∧
      (∀ i μ ν, Module.End.HasEigenvalue (A i : E →ₗ[ℝ] E) μ →
        Module.End.HasEigenvalue (A i : E →ₗ[ℝ] E) ν → μ < B * ν) ∧
      (∃ γ T, AttractingPeriodicOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T ∧
        PaperOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T) ∧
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
            PaperOrbit (clippedFlow c f) γ T) ∧
          ∃ x₀, (∀ x, x ≠ x₀ → (1 / 10 : ℝ) * ∑ k, f k x₀ < (1 / 10 : ℝ) * ∑ k, f k x) ∧
            clippedFlow c f x₀ = 0 := by
  obtain ⟨L⟩ := exists_model_isometry hE
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sharpness_poincare_of_isometry L hB hc
  refine ⟨blockU L c, blockA L c (etaFor B), L.symm (toLp 2 (tenAxis, 0)), ?_, h1, h2, h3, h4,
    h5, h6, mean_isotropy_poincare_of_isometry L hB hc⟩
  rw [LinearIsometryEquiv.norm_map, WithLp.norm_toLp_fst]
  simp [tenAxis]

/-- Theorem 1(2) on Euclidean space, with a C¹ section return. -/
theorem sharpness_euclidean_poincare {d : ℕ} (hd : 3 ≤ d) {B c : ℝ} (hB : K < B)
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
        PaperOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T) ∧
      ∃ x₀, (∀ x, x ≠ x₀ → (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x₀ <
          (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x) ∧
        clippedFlow c (fun i => quadraticLoss (u i) (A i)) x₀ = 0 :=
  sharpness_poincare (by rw [finrank_euclideanSpace_fin]; exact hd) hB hc

/-- Theorem 1(3) on Euclidean space, with a C¹ section return. -/
theorem mean_isotropy_euclidean_poincare {d : ℕ} (hd : 3 ≤ d) {B c : ℝ} (hB : K < B)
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
        PaperOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T) ∧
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
            PaperOrbit (clippedFlow c f) γ T) ∧
          ∃ x₀, (∀ x, x ≠ x₀ → (1 / 10 : ℝ) * ∑ k, f k x₀ < (1 / 10 : ℝ) * ∑ k, f k x) ∧
            clippedFlow c f x₀ = 0 := by
  obtain ⟨L, hL⟩ := exists_euclidean_isometry hd
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sharpness_poincare_of_isometry L hB hc
  have h7 := mean_isotropy_poincare_of_isometry L hB hc
  rw [hL] at h7
  exact ⟨blockU L c, blockA L c (etaFor B), h1, h2, h3, h4, h5, h6, h7⟩

end Clipping
