module

public import Clipping.AddedBlock

@[expose] public section
noncomputable section
namespace Clipping
open WithLp Set Filter Polynomial
open scoped Topology NNReal RealInnerProductSpace

open Matrix

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- Orbit and exact factors for the eight losses in the product model. -/
theorem eight_factored {c η : ℝ} (hc : 0 < c) (hη : 0 < η) (hcap : η ≤ cap) :
    ∃ γ : ℝ → V ℝ, ∃ T : ℝ, ∃ ℓ₀ μ ν : ℝ, oneTurn η ℓ₀ = ℓ₀ ∧ γ 0 = toLp 2 (polarPoint η ℓ₀) ∧
        HasDerivAt (oneTurn η) μ ℓ₀ ∧ 0 < μ ∧ μ < 1 ∧
        ν = Real.exp (-(c * ∫ t in (0)..T, verticalRate η (ofLp (γ t)))) ∧ 0 < ν ∧ ν < 1 ∧
        FactoredCycle (clippedFlow c fun i =>
          quadraticLoss (toLp 2 (eightU c i, (0 : Z))) (blockOp (eightA c η i) (2 * c)))
          (fun t => toLp 2 (γ t, (0 : Z))) T μ ν
          (Real.exp (-(∫ s in (0)..T, addedRate c (eightU c) (eightA c η) (fun _ => 2 * c) (γ s))))
          (Module.finrank ℝ Z) := by
  obtain ⟨γ, T, hT, hhyp, hball, ⟨ρ, hρ, htube⟩, hatt, ℓ₀, -, hfix, hγ0, -, μ, hμ, hμ0, hμ1, hν0,
    hν1, hall⟩ := eight_hyperbolic hη hcap hc
  obtain ⟨L, hL⟩ : ∃ L : Coord ≃L[ℝ] V ℝ, ⇑L = toLp 2 :=
    ⟨(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm, rfl⟩
  have hhyp' := hyperbolic_map L (fun x => by rw [hL]; exact eight_flow c η x) hhyp
  rw [hL] at hhyp'
  obtain ⟨-, hd, hp, hmin, -⟩ := hhyp
  have ha := attracting_of_coord (eight_flow c η) hT hd hp hmin hρ htube
    (C := η * Real.log 5 + 2 * (η ^ 3 / 1000)) (r := η ^ 2 * c / 600) (by positivity)
    fun δ hδ hN t ht => by
    obtain ⟨s, hs⟩ := hatt δ hδ hN t ht
    refine ⟨s, hs.trans ?_⟩
    have h3 : |δ 0 2| ≤ η ^ 3 / 1000 := hN.2.2
    rw [show η ^ 2 * c / 600 * t = η ^ 2 * c * t / 600 by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  let ν := Real.exp (-(c * ∫ t in (0)..T, verticalRate η (γ t)))
  have hall' := charpoly_of_coord (eight_flow c η)
    (P := (X - C 1) * ((X - C μ) * (X - C ν))) (x₀ := γ 0) (T := T)
    fun Φ h0 hd D hD => (hall Φ h0 hd D hD).2.2.2
  obtain ⟨-, -, -, -, Ψ, h0, hder, D, hD, -⟩ := hhyp'
  have hp := hall' Ψ h0 hder D hD
  have hA := eightA_selfAdjoint c η
  have hκ : ∀ _ : Fin 8, 0 < 2 * c := fun _ => by positivity
  refine ⟨fun t => toLp 2 (γ t), T, ℓ₀, μ, ν, hfix, by simp only [hγ0], hμ, hμ0, hμ1,
    by simp [ν], hν0, hν1, ?_⟩
  exact added_cycle (Z := Z) hc hA hκ ha (r := η) (R := 2 * η) (by linarith)
    (fun t => (hball t).2.2) (fun x hx i => eight_saturated hc hη.le hcap i hx.le)
    ⟨hμ0, hμ1⟩ ⟨hν0, hν1⟩ h0 hder hD hp

/-- Orbit and exact factors for the ten losses in the product model. -/
theorem ten_factored {c η l M : ℝ} (hc : 0 < c) (hη : 0 < η) (hcap : η ≤ cap)
    (hM : tenThreshold c η l ≤ M) (hκ : ∀ i, 0 < tenKappa c l i) :
    ∃ γ : ℝ → V ℝ, ∃ T : ℝ, ∃ ℓ₀ μ ν : ℝ, shiftTurn η (tenShift c η l M) ℓ₀ = ℓ₀ ∧ γ 0 = toLp 2 (polarPoint η ℓ₀) ∧
        HasDerivAt (shiftTurn η (tenShift c η l M)) μ ℓ₀ ∧ 0 < μ ∧ μ < 1 ∧
        ν = Real.exp (∫ t in (0)..T, fderiv ℝ (tenFlow c η l M) (ofLp (γ t)) verticalDir 2) ∧
        0 < ν ∧ ν < 1 ∧
        FactoredCycle (clippedFlow c fun i =>
          quadraticLoss (toLp 2 (tenU c M i, (0 : Z))) (blockOp (tenA c η l i) (tenKappa c l i)))
          (fun t => toLp 2 (γ t, (0 : Z))) T μ ν
          (Real.exp (-(∫ s in (0)..T, addedRate c (tenU c M) (tenA c η l) (tenKappa c l) (γ s))))
          (Module.finrank ℝ Z) := by
  obtain ⟨γ, T, hT, hhyp, hball, ⟨ρ, hρ, htube⟩, hatt, ℓ₀, -, hfix, hγ0, -, μ, hμ, hμ0, hμ1, hν0,
    hν1, hall⟩ := tenloss_hyperbolic hc hη hcap hM
  obtain ⟨L, hL⟩ : ∃ L : Coord ≃L[ℝ] V ℝ, ⇑L = toLp 2 :=
    ⟨(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm, rfl⟩
  have hhyp' := hyperbolic_map L (fun x => by rw [hL]; exact ten_flow c η l M x) hhyp
  rw [hL] at hhyp'
  obtain ⟨-, hd, hp, hmin, -⟩ := hhyp
  have ha := attracting_of_coord (ten_flow c η l M) hT hd hp hmin hρ
    htube (C := η * Real.log 5 + 2 * (η ^ 3 / 1000)) (r := η ^ 2 * (8 / 10 * c) / 600)
    (by positivity) fun δ hδ hN t ht => by
    obtain ⟨s, hs⟩ := hatt δ hδ hN t ht
    refine ⟨s, hs.trans ?_⟩
    have h3 : |δ 0 2| ≤ η ^ 3 / 1000 := hN.2.2
    rw [show η ^ 2 * (8 / 10 * c) / 600 * t = η ^ 2 * (8 / 10 * c) * t / 600 by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  let ν := Real.exp (∫ t in (0)..T, fderiv ℝ (tenFlow c η l M) (γ t) verticalDir 2)
  have hall' := charpoly_of_coord (ten_flow c η l M)
    (P := (X - C 1) * ((X - C μ) * (X - C ν))) (x₀ := γ 0) (T := T)
    fun Φ h0 hd D hD => (hall Φ h0 hd D hD).2.2.2
  obtain ⟨-, -, -, -, Ψ, h0, hder, D, hD, -⟩ := hhyp'
  have hp := hall' Ψ h0 hder D hD
  rw [← tenU_tenA] at ha hder
  have hA : ∀ i, IsSelfAdjoint (tenA c η l i) := by
    rintro (i | j)
    · exact eightA_selfAdjoint c η i
    · exact tenB_selfAdjoint c η l
  refine ⟨fun t => toLp 2 (γ t), T, ℓ₀, μ, ν, hfix, by simp only [hγ0], hμ, hμ0, hμ1,
    by simp [ν], hν0, hν1, ?_⟩
  exact added_cycle (Z := Z) hc hA hκ ha (r := η) (R := 2 * η) (by linarith)
    (fun t => (hball t).2.2) (fun x hx i => ten_saturated hc hη.le hcap hM i hx.le)
    ⟨hμ0, hμ1⟩ ⟨hν0, hν1⟩ h0 hder hD hp

end Clipping
