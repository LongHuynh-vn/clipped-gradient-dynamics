module

public import Clipping.ReciprocalField

@[expose] public section
noncomputable section
namespace Clipping
open WithLp Set Filter Polynomial
open scoped Topology NNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → E} {γ : ℝ → E} {T : ℝ}

/-- Integrate a cutoff field with the parameter as a stationary coordinate.
Only the values on the smaller ball enter the resulting local statement. -/
theorem frozen_flow {G : ℝ × E → E} {r R : ℝ} (hr : r < R)
    (hs : ContDiffOn ℝ 1 G (Metric.ball 0 R))
    (hb : ∀ t, ‖γ t‖ ≤ r) (hg : ∀ t, HasDerivAt γ (G (0, γ t)) t) (T : ℝ) :
    ∃ ψ : ℝ → ℝ × E → E, ContDiff ℝ 1 (fun q : ℝ × ℝ × E => ψ q.1 q.2) ∧
      (∀ w, ψ 0 w = w.2) ∧ (∀ t, ψ t (0, γ 0) = γ t) ∧
      ∀ᶠ w in 𝓝 ((0 : ℝ), γ 0), ∀ t ∈ Icc 0 T,
        ‖ψ t w‖ < R ∧ HasDerivAt (fun s => ψ s w) (G (w.1, ψ t w)) t := by
  obtain ⟨H, K, ρ, hρ, hC, hK, heq⟩ :=
    contDiffOn_ball_cutoff hs ((norm_nonneg _).trans (hb 0)) hr
  let V : ℝ × E → ℝ × E := fun w => (0, H w)
  have hl : LipschitzWith K V := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simpa [V, Prod.dist_eq] using hK.dist_le_mul x y
  have hc : ContDiff ℝ 1 V := contDiff_const.prodMk hC
  obtain ⟨Φ, hΦc, hd, h0⟩ := lipschitz_flow_contDiff (n := 1) one_ne_zero hc hl
  have ha (t : ℝ) : HasDerivAt (fun s => ((0 : ℝ), γ s)) (V (0, γ t)) t := by
    have hu : ((0 : ℝ), γ t) ∈ Metric.ball 0 ρ := by
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, norm_zero]
      exact ⟨(norm_nonneg _).trans_lt ((hb t).trans_lt hρ), (hb t).trans_lt hρ⟩
    unfold V
    rw [← heq _ hu]
    exact (hasDerivAt_const _ _).prodMk (hg t)
  have hbase (t : ℝ) : Φ t (0, γ 0) = (0, γ t) := follow_flow hl hd h0 ha t
  have hfst (w : ℝ × E) (t : ℝ) : (Φ t w).1 = w.1 := by
    have hh (s : ℝ) : HasDerivAt (fun u => (Φ u w).1) 0 s :=
      (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt s (hd s w)
    have h := is_const_of_deriv_eq_zero (fun s => (hh s).differentiableAt)
      (fun s => (hh s).deriv) t 0
    simpa [h0] using h
  have hop : IsOpen {q : ℝ × ℝ × E | ‖Φ q.1 q.2‖ < min ρ R} :=
    isOpen_lt hΦc.continuous.norm continuous_const
  obtain ⟨U, W, -, hw, hU, hW, hu⟩ := generalized_tube_lemma
    (isCompact_Icc (a := 0) (b := T)) (isCompact_singleton (x := ((0 : ℝ), γ 0))) hop (by
      rintro ⟨t, w⟩ ⟨-, hw'⟩
      change ‖Φ t w‖ < min ρ R
      rw [show w = (0, γ 0) from hw', hbase, Prod.norm_def, norm_zero,
        max_eq_right (norm_nonneg _)]
      exact lt_min ((hb t).trans_lt hρ) ((hb t).trans_lt hr))
  refine ⟨fun t w => (Φ t w).2, contDiff_snd.comp hΦc, fun w => by simp [h0],
    fun t => by simp [hbase], ?_⟩
  filter_upwards [hw.mem_nhds (hW (mem_singleton _))] with w wh
  intro t ht
  have hlt : ‖Φ t w‖ < min ρ R := hu (show (t, w) ∈ U ×ˢ W from ⟨hU ht, wh⟩)
  obtain ⟨h1, h2⟩ := lt_min_iff.mp hlt
  refine ⟨(_root_.norm_snd_le (Φ t w)).trans_lt h2, ?_⟩
  rw [show (w.1, (Φ t w).2) = Φ t w by rw [← hfst w t], heq _ (mem_ball_zero_iff.mpr h1)]
  exact (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp_hasDerivAt t (hd t w)

/-- Smooth dependence near the entire limiting orbit segment. For all sufficiently
large M this same C¹ function solves the finite-M equation on a fixed time interval. -/
theorem smooth_shooting {c : ℝ} (hc : 0 < c) (B : E →L[ℝ] E) {e : E} (he : ‖e‖ = 1)
    {r R : ℝ} (hr : r < R) (hs : ContDiffOn ℝ 1 F (Metric.ball 0 R))
    (hb : ∀ t, ‖γ t‖ ≤ r) (hg : ∀ t, HasDerivAt γ (F (γ t)) t) (T : ℝ) :
    ∃ k > 0, ∃ ψ : ℝ → ℝ × E → E, ContDiff ℝ 1 (fun q : ℝ × ℝ × E => ψ q.1 q.2) ∧
      (∀ w, ψ 0 w = w.2) ∧ (∀ t, ψ t (0, γ 0) = γ t) ∧
      (∀ᶠ x in 𝓝 (γ 0), ∀ t ∈ Icc 0 (T + 1),
        HasDerivAt (fun s => ψ s (0, x)) (F (ψ t (0, x))) t) ∧
      ∃ U ∈ 𝓝 (γ 0), ∀ᶠ M : ℝ in atTop, ∀ x ∈ U, ∀ t ∈ Icc 0 (T + 1),
        HasDerivAt (fun s => ψ s (k / M, x))
          (perturbed F c B e M (ψ t (k / M, x))) t := by
  obtain ⟨k, hk, hG⟩ := reciprocal_regular ((norm_nonneg _).trans_lt ((hb 0).trans_lt hr))
    hs c B he
  obtain ⟨ψ, hC, h0, hbase, hu⟩ := frozen_flow (γ := γ) hr hG hb
    (fun t => by rw [reciprocal_zero]; exact hg t) (T + 1)
  obtain ⟨V, hV, U, hU, hsub⟩ := mem_nhds_prod_iff.mp hu
  refine ⟨k, hk, ψ, hC, h0, hbase, ?_, U, hU, ?_⟩
  · filter_upwards [hU] with x hx
    intro t ht
    have h := (hsub (show ((0 : ℝ), x) ∈ V ×ˢ U from ⟨mem_of_mem_nhds hV, hx⟩) t ht).2
    rwa [reciprocal_zero] at h
  · have hlim : Tendsto (fun M : ℝ => k / M) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    filter_upwards [hlim.eventually (show ∀ᶠ u in 𝓝 (0 : ℝ), u ∈ V from hV),
      reciprocal_agrees F hc B he hk R] with M hm hM
    intro x hx t ht
    obtain ⟨h1, h2⟩ := hsub (show (k / M, x) ∈ V ×ˢ U from ⟨hm, hx⟩) t ht
    rw [← hM _ h1]
    exact h2

end Clipping
