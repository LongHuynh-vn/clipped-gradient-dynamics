module

public import Clipping.MovingSection

@[expose] public section
noncomputable section
namespace Clipping
open WithLp Set Filter Polynomial
open scoped Topology NNReal RealInnerProductSpace

open Matrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → E} {γ : ℝ → E} {T : ℝ}

/-- The fixed-section proof of persistence. Parameter u = k/M. Time is measured
in the original eight-loss clock, so a return at θ takes 5θ/4 in the ten-loss flow G.
The ball for C¹ convergence and the section are fixed before M tends to infinity. -/
structure PersistentSection (F : E → E) (G : ℝ → E → E) (γ : ℝ → E) (T k : ℝ)
    (ψ : ℝ → ℝ × E → E) (θ : ℝ × transverse (F (γ 0)) → ℝ)
    (P : ℝ × transverse (F (γ 0)) → transverse (F (γ 0)))
    (w : ℝ → transverse (F (γ 0))) : Prop where
  scale : 0 < k
  smooth : ContDiff ℝ 1 (fun q : ℝ × ℝ × E => ψ q.1 q.2)
  start : ∀ a, ψ 0 a = a.2
  base : ∀ t, ψ t (0, γ 0) = γ t
  limitFlow : ∀ᶠ x in 𝓝 (γ 0), ∀ t ∈ Icc 0 (T + 1),
    HasDerivAt (fun s => ψ s (0, x)) (F (ψ t (0, x))) t
  finiteFlow : ∃ U ∈ 𝓝 (γ 0), ∀ᶠ M : ℝ in atTop, ∀ x ∈ U, ∀ t ∈ Icc 0 (T + 1),
    HasDerivAt (fun s => ψ s (k / M, x)) ((5 / 4 : ℝ) • G M (ψ t (k / M, x))) t
  time : θ (0, 0) = T
  timeC1 : ContDiffAt ℝ 1 θ (0, 0)
  returnC1 : ContDiffAt ℝ 1 P (0, 0)
  returnEq : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : transverse (F (γ 0)))),
    ψ (θ q) (q.1, γ 0 + (q.2 : E)) = γ 0 + (P q : E)
  uniqueTime : ∀ᶠ q in 𝓝 (((0 : ℝ), (0 : transverse (F (γ 0)))), T),
    ψ q.2 (q.1.1, γ 0 + (q.1.2 : E)) ∈ sectionThrough (γ 0) (F (γ 0)) ↔ θ q.1 = q.2
  limitReturn : ∃ (Φ : ℝ → E → E) (τ : E → ℝ) (L : E → transverse (F (γ 0))),
    (∀ x, Φ 0 x = x) ∧ (∀ t x, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t) ∧
    SectionReturn Φ (γ 0) (F (γ 0)) T τ L ∧
    (fun z => P (0, z)) =ᶠ[𝓝 0] poincareMap (γ 0) L
  convergence : ∃ r > 0, ∀ ε > 0, ∀ᶠ M : ℝ in atTop,
    ∀ x ∈ Metric.closedBall (0 : transverse (F (γ 0))) r,
      ‖P (k / M, x) - P (0, x)‖ < ε ∧
      ‖fderiv ℝ (fun y => P (k / M, y)) x - fderiv ℝ (fun y => P (0, y)) x‖ < ε
  origin : w 0 = 0
  branch : ContDiffAt ℝ 1 w 0
  uniqueFixed : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : transverse (F (γ 0)))), P q = q.2 ↔ w q.1 = q.2
  attraction : ∃ A > 0, ∃ q ∈ Ioo (0 : ℝ) 1, ∀ᶠ M : ℝ in atTop,
    P (k / M, w (k / M)) = w (k / M) ∧
    ∀ U ∈ 𝓝 (w (k / M)), ∀ᶠ x in 𝓝 (w (k / M)), ∀ n : ℕ,
      let z := (fun y => P (k / M, y))^[n] x
      z ∈ U ∧ ‖z - w (k / M)‖ ≤ A * ‖x - w (k / M)‖ * q ^ n

/-- All sufficiently large finite M, in the chosen dimension, for a fixed original
orbit and any fixed self-adjoint pair. No direct construction of a ten-loss orbit
is used in this argument. -/
theorem pair_persistence {c : ℝ} (hc : 0 < c) {B : E →L[ℝ] E} (hB : IsSelfAdjoint B)
    {e : E} (he : ‖e‖ = 1) {f : Fin 8 → E → ℝ}
    (h : PaperOrbit (clippedFlow c f) γ T) :
    ∃ k ψ θ P w, PersistentSection (clippedFlow c f)
      (fun M => clippedFlow c (Sum.elim f (fun j => quadraticLoss (![M, -M] j • e) B)))
      γ T k ψ θ P w := by
  obtain ⟨-, μ, ν, lam, hf⟩ := h
  obtain ⟨Φ, h0, hd, τ, L, hs, hpoly⟩ := factored_return hf
  obtain ⟨ha, ⟨_, hl⟩, -, ⟨r, R, hr, hb, hC⟩, ⟨hm, hn, hLam⟩, -⟩ := hf
  obtain ⟨k, hk, ψ, hψ, hψ0, hbase, hg, U, hu, hfinite⟩ :=
    smooth_shooting hc B he hr hC hb ha.2.1 T
  obtain ⟨θ, P, ht, hp, htc, hpc, hland, huni, heq⟩ :=
    moving_section hl hd h0 ha hs hψ hψ0 hbase hg
  have hp' : LinearMap.charpoly (fderiv ℝ (fun z => P (0, z)) 0).toLinearMap =
      transversePoly μ ν lam (Module.finrank ℝ E - 3) := by
    rw [heq.fderiv_eq]
    exact hpoly
  obtain ⟨w, hw, hwc, hwu, A, hA, q, hq, hass⟩ :=
    attracting_branch hpc hp hm hn hLam hp'
  have htend : Tendsto (fun M : ℝ => k / M) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨ρ, hρ, hconv⟩ := uniform_C1_slice hpc
  refine ⟨k, ψ, θ, P, w, hk, hψ, hψ0, hbase, hg, ⟨U, hu, ?_⟩, ht, htc, hpc, hland,
    huni, ⟨Φ, τ, L, h0, hd, hs, heq⟩, ⟨ρ, hρ, fun ε hε => htend.eventually (hconv ε hε)⟩,
    hw, hwc, hwu, A, hA, q, hq, htend.eventually hass⟩
  filter_upwards [hfinite] with M hM
  intro x hx t ht'
  rw [perturbed_equation f c hB, smul_smul, show (5 / 4 : ℝ) * (4 / 5) = 1 by norm_num,
    one_smul]
  exact hM x hx t ht'

end Clipping
