module

public import Clipping.PersistentOrbit

@[expose] public section
noncomputable section
namespace Clipping
open WithLp Set Filter Polynomial
open scoped Topology NNReal RealInnerProductSpace

open Matrix

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

omit [FiniteDimensional ℝ E] in
/-- At every sufficiently large M the reciprocal family is a C¹ family in M
itself near the section. The time formula uses the physical ten-loss clock. -/
theorem finite_return_regular {F : E → E} {G : ℝ → E → E} {γ : ℝ → E} {T k : ℝ}
    {ψ : ℝ → ℝ × E → E} {θ : ℝ × transverse (F (γ 0)) → ℝ}
    {P : ℝ × transverse (F (γ 0)) → transverse (F (γ 0))}
    {w : ℝ → transverse (F (γ 0))} (h : PersistentSection F G γ T k ψ θ P w) :
    ∀ᶠ M : ℝ in atTop,
      ContDiffAt ℝ 1 (fun q : ℝ × transverse (F (γ 0)) => P (k / q.1, q.2)) (M, w (k / M)) ∧
      ContDiffAt ℝ 1 (fun q : ℝ × transverse (F (γ 0)) => 5 / 4 * θ (k / q.1, q.2))
        (M, w (k / M)) ∧ ContDiffAt ℝ 1 (fun m => w (k / m)) M ∧
      ∀ t x, ContDiffAt ℝ 1 (fun q : ℝ × ℝ × E =>
        ψ (4 / 5 * q.2.1) (k / q.1, q.2.2)) (M, t, x) := by
  have hu : Tendsto (fun M : ℝ => k / M) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hw : Tendsto (fun M : ℝ => w (k / M)) atTop (𝓝 0) := by
    rw [← h.origin]
    exact h.branch.continuousAt.tendsto.comp hu
  have ht := hu.prodMk_nhds hw
  filter_upwards [eventually_gt_atTop (0 : ℝ), ht.eventually (h.returnC1.eventually (by simp)),
    ht.eventually (h.timeC1.eventually (by simp)), hu.eventually (h.branch.eventually (by simp))]
    with M hm hp hc hb
  have hu' : ContDiffAt ℝ 1 (fun m : ℝ => k / m) M :=
    contDiffAt_const.div contDiffAt_id hm.ne'
  have hg : ContDiffAt ℝ 1 (fun q : ℝ × transverse (F (γ 0)) => (k / q.1, q.2))
      (M, w (k / M)) := (hu'.comp _ contDiffAt_fst).prodMk contDiffAt_snd
  refine ⟨hp.comp (f := fun q : ℝ × transverse (F (γ 0)) => (k / q.1, q.2)) (M, w (k / M)) hg,
    contDiffAt_const.mul (hc.comp (f := fun q : ℝ × transverse (F (γ 0)) =>
      (k / q.1, q.2)) (M, w (k / M)) hg), hb.comp (f := fun m => k / m) M hu', fun t x => ?_⟩
  have hj : ContDiffAt ℝ 1 (fun q : ℝ × ℝ × E => (4 / 5 * q.2.1, k / q.1, q.2.2)) (M, t, x) :=
    (contDiffAt_const.mul (contDiffAt_fst.comp _ contDiffAt_snd)).prodMk
      ((hu'.comp _ contDiffAt_fst).prodMk (contDiffAt_snd.comp _ contDiffAt_snd))
  exact h.smooth.contDiffAt.comp _ hj

/-- A fixed original orbit, and its persisting returns and physical periods for the
balanced ten-loss family. The direction is the third axis in the model. -/
theorem balanced_branch (L : E ≃ₗᵢ[ℝ] WithLp 2 (V ℝ × Z)) {B c : ℝ}
    (hB : K < B) (hc : 0 < c) :
    let A := blockA L c (etaFor B)
    let e := L.symm (toLp 2 (tenAxis, 0))
    let f := fun i => quadraticLoss (blockU L c i) (A i)
    ∃ γ T, PaperOrbit (clippedFlow c f) γ T ∧
      ∀ l > 4 * (B * (2 * c * (a ^ 2 + 3)) - 2 * c) / (5 * (B - 1)),
        let H := balanceOp ((1 / 8 : ℝ) • ∑ i, A i) l
        let G := fun M => clippedFlow c (Sum.elim f (fun j => quadraticLoss (![M, -M] j • e) H))
        IsSelfAdjoint H ∧
        (∀ μ, Module.End.HasEigenvalue (H : E →ₗ[ℝ] E) μ → 0 < μ) ∧
        (∀ μ ν, Module.End.HasEigenvalue (H : E →ₗ[ℝ] E) μ →
          Module.End.HasEigenvalue (H : E →ₗ[ℝ] E) ν → μ < B * ν) ∧
        (1 / 10 : ℝ) • (∑ i, A i + (2 : ℝ) • H) = l • ContinuousLinearMap.id ℝ E ∧
        (∃ m > 0, ∀ b : E, StrongConvexOn univ m (quadraticLoss b H)) ∧
        ∃ k ψ θ P w, PersistentSection (clippedFlow c f) G γ T k ψ θ P w ∧
          ∀ᶠ M : ℝ in atTop, 0 < 5 / 4 * θ (k / M, w (k / M)) ∧
            ∃ β : ℝ → E, β 0 = γ 0 + (w (k / M) : E) ∧
              (∀ t, HasDerivAt β (G M (β t)) t) ∧
              Function.Periodic β (5 / 4 * θ (k / M, w (k / M))) ∧ β (5 / 4 * (T / 2)) ≠ β 0 := by
  intro A e f
  obtain ⟨hη, hcap, -, -, -⟩ := condition_budget hB
  have hB1 : 1 < B := lt_trans (by unfold K; linarith [Real.sqrt_nonneg 2]) hB
  have he : ‖e‖ = 1 := by
    unfold e
    rw [L.symm.norm_map, WithLp.norm_toLp_fst]
    simp [tenAxis]
  let : Nontrivial E := ⟨e, 0, norm_pos_iff.mp (by rw [he]; norm_num)⟩
  obtain ⟨hA, -, -, -, ⟨γ, T, ha, hp⟩, -⟩ := sharpness_poincare_of_isometry L hB hc
  refine ⟨γ, T, hp, ?_⟩
  intro l hl H G
  have heq : H = conjOp L (blockOp (tenB c (etaFor B) l) (5 * l - 4 * (2 * c))) := by
    unfold H A blockA
    rw [conjOp_balance, blockOp_mean, blockOp_balance, eightA_balance]
  have hH : IsSelfAdjoint H := by
    rw [heq]
    exact conjOp_selfAdjoint L (blockOp_selfAdjoint (tenB_selfAdjoint c _ l) _)
  have hm2 : 2 * c ≤ 2 * c * (a ^ 2 + 3) := by nlinarith [mul_nonneg hc.le (sq_nonneg a)]
  obtain ⟨hpos, hr⟩ := balance_margin hm2 hB1 hl
  rw [div_lt_iff₀ hpos] at hr
  have hr' : 5 * l - 4 * (2 * c) < B * (5 * l - 4 * (2 * c * (a ^ 2 + 3))) := by linarith
  have hbound (μ : ℝ) (hμ : Module.End.HasEigenvalue (H : E →ₗ[ℝ] E) μ) :
      5 * l - 4 * (2 * c * (a ^ 2 + 3)) ≤ μ ∧ μ ≤ 5 * l - 4 * (2 * c) := by
    rw [heq] at hμ
    exact ten_block_eig hc hη hcap (conjOp_eigenvalue L hμ)
  have hlow (μ) (hμ) := (ratio_of_range hpos hr' (hbound μ hμ) (hbound μ hμ)).1
  obtain ⟨m, hm, hmin⟩ := exists_eigenvalue_le_inner hH
  obtain ⟨k, ψ, θ, P, w, hw⟩ := pair_persistence hc hH he hp
  exact ⟨hH, hlow, fun μ ν hμ hν => (ratio_of_range hpos hr' (hbound μ hμ) (hbound ν hν)).2,
    balanceOp_mean _ l, ⟨m, hlow m hm, quadraticLoss_strongConvexOn hH hmin⟩,
    k, ψ, θ, P, w, hw, persistent_orbit hw ha
      (pair_flow_lipschitz hc (blockU L c) (fun i => (hA i).1) hH e)⟩

end Clipping
