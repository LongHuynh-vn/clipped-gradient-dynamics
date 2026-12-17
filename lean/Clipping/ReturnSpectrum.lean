module

public import Clipping.SectionReturn

@[expose] public section
noncomputable section
namespace Clipping
open WithLp Set Filter Polynomial
open scoped Topology NNReal RealInnerProductSpace

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup M] [InnerProductSpace ℝ M]
  [FiniteDimensional ℝ M] {T μ ν lam : ℝ} {n : ℕ}

/-- The real eigenvalues of a derivative with the displayed factorization.
The third alternative contributes only in dimensions above three. -/
theorem transverse_eigenvalues {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    [FiniteDimensional ℝ Y] {D : Module.End ℝ Y}
    (h : D.charpoly = transversePoly μ ν lam n) (a : ℝ) :
    D.HasEigenvalue a ↔ a = μ ∨ a = ν ∨ (a = lam ∧ 0 < n) := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, h]
  cases n <;> simp [transversePoly, IsRoot.def, sub_eq_zero, or_assoc]

theorem transverse_roots (hμ : μ ∈ Ioo (0 : ℝ) 1) (hν : ν ∈ Ioo (0 : ℝ) 1)
    (hl : lam ∈ Ioo (0 : ℝ) 1) (z : ℂ)
    (hz : ((transversePoly μ ν lam n).map (algebraMap ℝ ℂ)).IsRoot z) :
    ∃ a : ℝ, a ∈ Ioo (0 : ℝ) 1 ∧ z = a := by
  simp only [transversePoly, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, Polynomial.map_pow, IsRoot.def, eval_mul, eval_sub, eval_X, eval_C,
    eval_pow, mul_eq_zero, sub_eq_zero] at hz
  rcases hz with (hz | hz) | hz
  · exact ⟨μ, hμ, hz⟩
  · exact ⟨ν, hν, hz⟩
  · exact ⟨lam, hl, sub_eq_zero.mp (eq_zero_of_pow_eq_zero hz)⟩

/-- All data for a factored orbit pull back together. -/
theorem factored_conj (L : E ≃ₗᵢ[ℝ] M) {F : M → M} {γ : ℝ → M}
    (h : FactoredCycle F γ T μ ν lam n) :
    FactoredCycle (fun x => L.symm (F (L x))) (fun t => L.symm (γ t)) T μ ν lam n := by
  obtain ⟨ha, ⟨K, hK⟩, ⟨b, hb⟩, ⟨r, R, hr, hball, hs⟩, rates,
    Φ, h0, hd, D, hD, hp⟩ := h
  let e := L.toContinuousLinearEquiv
  refine ⟨attracting_conj L ha, ⟨K, ?_⟩, ⟨b, fun x => by rw [L.symm.norm_map]; exact hb _⟩,
    ⟨r, R, hr, fun t => by rw [L.symm.norm_map]; exact hball _, ?_⟩, rates,
    fun t x => L.symm (Φ t (L x)), fun x => by simp [h0], fun t x => ?_,
    (e.symm : M →L[ℝ] E).comp (D.comp (e : E →L[ℝ] M)), ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [L.symm.isometry.dist_eq, ← L.isometry.dist_eq x y]
    exact hK.dist_le_mul _ _
  · intro x hx
    have hu : L x ∈ Metric.ball 0 R := by simpa [mem_ball_zero_iff] using hx
    exact (e.symm.contDiff.contDiffAt.comp x
      ((hs.contDiffAt (Metric.isOpen_ball.mem_nhds hu)).comp x
        (f := (e : E → M)) e.contDiff.contDiffAt)).contDiffWithinAt
  · rw [L.apply_symm_apply]
    exact (e.symm : M →L[ℝ] E).hasFDerivAt.comp_hasDerivAt t (hd t (L x))
  · have hD' : HasFDerivAt (Φ T) D (e (L.symm (γ 0))) := by
      change HasFDerivAt (Φ T) D (L (L.symm (γ 0)))
      rwa [L.apply_symm_apply]
    exact (e.symm : M →L[ℝ] E).hasFDerivAt.comp _ (hD'.comp _ (e : E →L[ℝ] M).hasFDerivAt)
  · rw [← hp, ← LinearEquiv.charpoly_conj e.symm.toLinearEquiv (D : M →ₗ[ℝ] M)]
    congr 1

omit [FiniteDimensional ℝ E] in
/-- The extra dimension in any isometric realization is exactly d minus three. -/
theorem extra_dimension (L : E ≃ₗᵢ[ℝ] WithLp 2 (V ℝ × M)) :
    Module.finrank ℝ M = Module.finrank ℝ E - 3 := by
  rw [L.toLinearEquiv.finrank_eq, (WithLp.linearEquiv 2 ℝ (V ℝ × M)).finrank_eq,
    Module.finrank_prod, show Module.finrank ℝ (V ℝ) = 3 from finrank_euclideanSpace_fin]
  omega

variable {F : E → E} {γ : ℝ → E}

/-- Hyperbolicity through the full section. We record the real multipliers and their
multiplicities in addition to the open-disc condition. -/
def PoincareAttractingOrbit (F : E → E) (γ : ℝ → E) (T : ℝ) : Prop :=
  AttractingPeriodicOrbit F γ T ∧
  ∃ Φ : ℝ → E → E, (∀ x, Φ 0 x = x) ∧
    (∀ t x, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t) ∧
    ∃ (τ : E → ℝ) (L : E → transverse (F (γ 0))),
      SectionReturn Φ (γ 0) (F (γ 0)) T τ L ∧
      (∀ z : ℂ, ((returnLinear (γ 0) L).charpoly.map (algebraMap ℝ ℂ)).IsRoot z → ‖z‖ < 1) ∧
      ∃ μ ν lam : ℝ, μ ∈ Ioo (0 : ℝ) 1 ∧ ν ∈ Ioo (0 : ℝ) 1 ∧ lam ∈ Ioo (0 : ℝ) 1 ∧
        (returnLinear (γ 0) L).charpoly = transversePoly μ ν lam (Module.finrank ℝ E - 3) ∧
        ∀ a : ℝ, (returnLinear (γ 0) L).HasEigenvalue a ↔
          a = μ ∨ a = ν ∨ (a = lam ∧ 3 < Module.finrank ℝ E)

/-- The same orbit, with the same multipliers, admits the paper's return map. -/
theorem factored_return (h : FactoredCycle F γ T μ ν lam n) :
    ∃ Φ : ℝ → E → E, (∀ x, Φ 0 x = x) ∧
      (∀ t x, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t) ∧
      ∃ (τ : E → ℝ) (L : E → transverse (F (γ 0))),
        SectionReturn Φ (γ 0) (F (γ 0)) T τ L ∧
        (returnLinear (γ 0) L).charpoly = transversePoly μ ν lam n := by
  obtain ⟨ha, ⟨_, hK⟩, -, ⟨_, _, hr, hb, hs⟩, -, Φ, h0, hd, D, hD, hq⟩ := h
  exact ⟨Φ, h0, hd, return_spectrum hK ha hd h0 hs hr hb hD hq⟩

theorem factored_poincare (h : FactoredCycle F γ T μ ν lam (Module.finrank ℝ E - 3)) :
    PoincareAttractingOrbit F γ T := by
  obtain ⟨Φ, h0, hd, τ, L, hs, hq⟩ := factored_return h
  obtain ⟨hm, hn, hl⟩ := h.rates
  refine ⟨h.att, Φ, h0, hd, τ, L, hs, ?_, μ, ν, lam, hm, hn, hl, hq, fun a => ?_⟩
  · rw [hq]
    intro z hz
    obtain ⟨a, ha, rfl⟩ := transverse_roots hm hn hl z hz
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha.1] using ha.2
  · rw [transverse_eigenvalues hq, show 0 < Module.finrank ℝ E - 3 ↔ 3 < Module.finrank ℝ E by omega]

end Clipping
