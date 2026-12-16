module

public import Clipping.ODEGlobal
public import Clipping.ODEFlowDeriv

@[expose] public section
noncomputable section
namespace Clipping
open Metric Set Filter
open scoped NNReal Topology ContDiff

/-!
# Smoothness of global flows

A global flow of a C^n vector field on a finite-dimensional real normed space is jointly C^n in
time and initial point, for every `n ≥ 1` including `n = ∞`. In particular a globally Lipschitz
field of class C^n has such a flow.

The derivative of the flow in the initial point solves the variational equation, so the pair of
the flow and this derivative is a global flow of the field (y, v) ↦ (G y, DG(y) v) on the product
space. That field is one degree less smooth and is not globally Lipschitz, which is why the
statement is for an arbitrary global flow. Induction on `n` then gives the result.
-/

section Smooth

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {G : X → X} {ψ : ℝ → X → X}

/-- Existence of solutions of the variational equation along a flow of a C¹ field: there is
`U` with U' = DG(ψ t p) ∘ U and U(0) = id for every initial point `p`. -/
theorem variational_exists (hG : ContDiff ℝ 1 G)
    (hψ : ∀ t p, HasDerivAt (fun s => ψ s p) (G (ψ t p)) t) :
    ∃ U : ℝ → X → X →L[ℝ] X, (∀ p, U 0 p = ContinuousLinearMap.id ℝ X) ∧
      ∀ t p, HasDerivAt (fun s => U s p) (fderiv ℝ G (ψ t p) ∘L U t p) t := by
  have h : ∀ p, ∃ V : ℝ → X →L[ℝ] X, V 0 = ContinuousLinearMap.id ℝ X ∧
      ∀ t, HasDerivAt V (fderiv ℝ G (ψ t p) ∘L V t) t := fun p =>
    ode_linear_exists ((hG.continuous_fderiv one_ne_zero).comp
      (continuous_iff_continuousAt.mpr fun t => (hψ t p).continuousAt))
  choose V hV0 hV using h
  exact ⟨fun t p => V p t, hV0, fun t p => hV p t⟩

/-- A global flow of a C^(n+1) field on a finite-dimensional space is jointly C^(n+1) in time
and initial point. The proof is by induction on `n`, applied to the field
(y, v) ↦ (G y, DG(y) v) on the product space, whose flow is the pair of the flow of `G` and its
derivative in the initial point. -/
theorem flow_contDiff_succ (n : ℕ) (hG : ContDiff ℝ (n + 1) G)
    (hψ : ∀ t p, HasDerivAt (fun s => ψ s p) (G (ψ t p)) t) (h0 : ∀ p, ψ 0 p = p) :
    ContDiff ℝ (n + 1) fun q : ℝ × X => ψ q.1 q.2 := by
  induction n generalizing X with
  | zero =>
    have hG1 : ContDiff ℝ 1 G := by simpa using hG
    obtain ⟨U, hU0, hU⟩ := variational_exists hG1 hψ
    refine contDiff_succ_of_partial (n := 0) (g := fun t p => G (ψ t p)) hψ
      (fun t p => flow_hasFDerivAt hG1 hψ h0 (fun s => hU s p) (hU0 p) t) ?_ ?_
    · rw [Nat.cast_zero, contDiff_zero]
      exact hG1.continuous.comp (flow_continuous hG1 hψ h0)
    · rw [Nat.cast_zero, contDiff_zero]
      exact variational_continuous hG1 hψ h0 hU hU0
  | succ n ih =>
    have hGn : ContDiff ℝ (n + 1) G := hG.of_le (by simp)
    have hG1 : ContDiff ℝ 1 G := hG.of_le (by simp)
    obtain ⟨U, hU0, hU⟩ := variational_exists hG1 hψ
    have hψn := ih hGn hψ h0
    have hGt : ContDiff ℝ (n + 1) fun y : X × X => (G y.1, fderiv ℝ G y.1 y.2) :=
      (hGn.comp contDiff_fst).prodMk
        (((hG.fderiv_right (m := n + 1) (by simp)).comp contDiff_fst).clm_apply contDiff_snd)
    have hψt : ∀ t (y : X × X), HasDerivAt (fun s => (ψ s y.1, U s y.1 y.2))
        (G (ψ t y.1), fderiv ℝ G (ψ t y.1) (U t y.1 y.2)) t := fun t y =>
      (hψ t y.1).prodMk
        ((ContinuousLinearMap.apply ℝ X y.2).hasFDerivAt.comp_hasDerivAt t (hU t y.1))
    have h0t : ∀ y : X × X, (ψ 0 y.1, U 0 y.1 y.2) = y := fun y => by simp [h0, hU0]
    have ht := ih (X := X × X) (G := fun y => (G y.1, fderiv ℝ G y.1 y.2))
      (ψ := fun t y => (ψ t y.1, U t y.1 y.2)) hGt hψt h0t
    have hUn : ContDiff ℝ (n + 1) fun q : ℝ × X => U q.1 q.2 :=
      contDiff_clm_apply_iff.mpr fun v =>
        contDiff_snd.comp (ht.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)))
    have h := contDiff_succ_of_partial (n := n + 1) (g := fun t p => G (ψ t p)) hψ
      (fun t p => flow_hasFDerivAt hG1 hψ h0 (fun s => hU s p) (hU0 p) t)
      (by exact_mod_cast hGn.comp hψn) (by exact_mod_cast hUn)
    exact_mod_cast h

/-- A global flow of a C^n field, `n ≥ 1`, on a finite-dimensional real normed space is jointly
C^n in time and initial point. Here `n` may be infinite, and a global flow is a map `ψ` with
`ψ 0 p = p` such that `ψ · p` solves x' = G(x) on all of `ℝ` for every `p`. -/
theorem flow_contDiff {n : ℕ∞} (hn : n ≠ 0) (hG : ContDiff ℝ n G)
    (hψ : ∀ t p, HasDerivAt (fun s => ψ s p) (G (ψ t p)) t) (h0 : ∀ p, ψ 0 p = p) :
    ContDiff ℝ n fun q : ℝ × X => ψ q.1 q.2 := by
  have hG1 : ContDiff ℝ 1 G :=
    hG.of_le (ENat.one_le_iff_ne_zero_withTop.mpr (by exact_mod_cast hn))
  refine contDiff_iff_forall_nat_le.mpr fun m hm => ?_
  rcases m with _ | m
  · rw [Nat.cast_zero, contDiff_zero]
    exact flow_continuous hG1 hψ h0
  · exact_mod_cast flow_contDiff_succ m (hG.of_le (by exact_mod_cast hm)) hψ h0

/-- The derivative of a global flow of a C¹ field on a finite-dimensional space in its initial
point: `ψ t` is differentiable at every `p`, and its derivative solves the variational equation
U' = DG(ψ t p) ∘ U with U(0) = id and is jointly continuous in time and initial point. -/
theorem flow_fderiv_variational (hG : ContDiff ℝ 1 G)
    (hψ : ∀ t p, HasDerivAt (fun s => ψ s p) (G (ψ t p)) t) (h0 : ∀ p, ψ 0 p = p) :
    (∀ t, Differentiable ℝ (ψ t)) ∧ (∀ p, fderiv ℝ (ψ 0) p = ContinuousLinearMap.id ℝ X) ∧
      (∀ t p, HasDerivAt (fun s => fderiv ℝ (ψ s) p)
        (fderiv ℝ G (ψ t p) ∘L fderiv ℝ (ψ t) p) t) ∧
      Continuous fun q : ℝ × X => fderiv ℝ (ψ q.1) q.2 := by
  obtain ⟨U, hU0, hU⟩ := variational_exists hG hψ
  have hfd : ∀ t p, HasFDerivAt (ψ t) (U t p) p := fun t p =>
    flow_hasFDerivAt hG hψ h0 (fun s => hU s p) (hU0 p) t
  have he : ∀ t p, fderiv ℝ (ψ t) p = U t p := fun t p => (hfd t p).fderiv
  refine ⟨fun t p => (hfd t p).differentiableAt, fun p => (he 0 p).trans (hU0 p), fun t p => ?_,
    ?_⟩
  · simp only [he]
    exact hU t p
  · simp only [he]
    exact variational_continuous hG hψ h0 hU hU0

end Smooth

section Lipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Growth of a solution of γ' = F(γ) for a globally `K`-Lipschitz field:
`‖γ t‖ ≤ (‖γ 0‖ + ‖F 0‖ T) exp (K T)` for `|t| ≤ T`. -/
theorem lipschitz_flow_norm_le {F : E → E} {K : ℝ≥0} (hF : LipschitzWith K F) {γ : ℝ → E}
    (hγ : ∀ t, HasDerivAt γ (F (γ t)) t) {t T : ℝ} (ht : |t| ≤ T) :
    ‖γ t‖ ≤ (‖γ 0‖ + ‖F 0‖ * T) * Real.exp (K * T) := by
  refine norm_le_mul_exp_of_norm_deriv_le K.coe_nonneg (norm_nonneg _) hγ (fun s _ => ?_) ht
  have h1 := hF.dist_le_mul (γ s) 0
  rw [dist_eq_norm, dist_zero_right] at h1
  have h2 := norm_le_norm_add_norm_sub' (F (γ s)) (F 0)
  linarith

/-- Dependence on the initial point for a globally `K`-Lipschitz field: two solutions of
x' = F(x) satisfy `‖γ t - δ t‖ ≤ ‖γ 0 - δ 0‖ exp (K T)` for `|t| ≤ T`. -/
theorem lipschitz_flow_dist_le {F : E → E} {K : ℝ≥0} (hF : LipschitzWith K F) {γ δ : ℝ → E}
    (hγ : ∀ t, HasDerivAt γ (F (γ t)) t) (hδ : ∀ t, HasDerivAt δ (F (δ t)) t) {t T : ℝ}
    (ht : |t| ≤ T) : ‖γ t - δ t‖ ≤ ‖γ 0 - δ 0‖ * Real.exp (K * T) := by
  have h := norm_le_mul_exp_of_norm_deriv_le (z := fun s => γ s - δ s)
    (z' := fun s => F (γ s) - F (δ s)) K.coe_nonneg le_rfl (fun s => (hγ s).sub (hδ s))
    (fun s _ => by
      rw [add_zero, ← dist_eq_norm, ← dist_eq_norm]
      exact hF.dist_le_mul _ _) ht
  rwa [zero_mul, add_zero] at h

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- A globally Lipschitz vector field of class C^n, `n ≥ 1`, on a finite-dimensional real
normed space has a global flow that is jointly C^n in time and initial point. Here `n` may be
infinite. -/
theorem lipschitz_flow_contDiff {n : ℕ∞} (hn : n ≠ 0) {F : X → X} {K : ℝ≥0}
    (hF : ContDiff ℝ n F) (hK : LipschitzWith K F) :
    ∃ Φ : ℝ → X → X, ContDiff ℝ n (fun q : ℝ × X => Φ q.1 q.2) ∧
      (∀ t x, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t) ∧ ∀ x, Φ 0 x = x := by
  have h : ∀ x : X, ∃ γ : ℝ → X, γ 0 = x ∧ ∀ t, HasDerivAt γ (F (γ t)) t := fun x =>
    (ode_lipschitz_existsUnique hK x).exists
  choose γ hγ0 hγ using h
  exact ⟨fun t x => γ x t, flow_contDiff hn hF (fun t p => hγ p t) hγ0, fun t x => hγ x t, hγ0⟩

end Lipschitz

end Clipping
