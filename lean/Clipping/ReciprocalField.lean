module

public import Clipping.AsymptoticPhase

@[expose] public section
noncomputable section
namespace Clipping
open WithLp Set Filter Polynomial
open scoped Topology NNReal RealInnerProductSpace

open Matrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → E} {B : E →L[ℝ] E} {e : E} {c M R : ℝ}

/-- The normalized perturbation, in the original eight-loss clock. -/
def perturbed (F : E → E) (c : ℝ) (B : E →L[ℝ] E) (e : E) (M : ℝ) (x : E) :=
  F x - (1 / 8 : ℝ) • pairField c B e M x

/-- Smooth extension through the reciprocal parameter zero. -/
def reciprocalField (F : E → E) (c : ℝ) (B : E →L[ℝ] E) (e : E)
    (k : ℝ) (w : ℝ × E) :=
  F w.2 - (1 / 8 : ℝ) • ((2 * c) • pairField (1 / 2) B e 1 ((w.1 / k) • w.2))

theorem reciprocal_zero (F : E → E) (c : ℝ) (B : E →L[ℝ] E) (e : E) (k : ℝ) (x : E) :
    reciprocalField F c B e k (0, x) = F x := by
  simp only [reciprocalField, zero_div, zero_smul, (pair_cancel (1 / 2) B e 1 x).2,
    smul_zero, sub_zero]

theorem reciprocal_clip (hc : 0 < c) (hM : 2 * c < M) {g : E} (hg : M / 2 < ‖g‖) :
    (2 * c) • clip (1 / 2) (M⁻¹ • g) = clip c g := by
  have hm : 0 < M := by linarith
  have hn : 0 < ‖g‖ := by linarith
  have hh : 1 / 2 ≤ ‖M⁻¹ • g‖ := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hm.le, le_inv_mul_iff₀ hm]
    linarith
  rw [clip_of_ge hh, clip_of_ge (by linarith : c ≤ ‖g‖), norm_smul, norm_inv,
    Real.norm_of_nonneg hm.le, smul_smul, smul_smul]
  congr 1
  field_simp

/-- Exact agreement with finite M on a fixed ball for all sufficiently large M. -/
theorem reciprocal_agrees (F : E → E) (hc : 0 < c) (B : E →L[ℝ] E)
    (he : ‖e‖ = 1) {k : ℝ} (hk : 0 < k) (R : ℝ) :
    ∀ᶠ M : ℝ in atTop, ∀ x : E, ‖x‖ < R →
      reciprocalField F c B e k (k / M, x) = perturbed F c B e M x := by
  filter_upwards [eventually_gt_atTop (max (2 * c) (2 * (‖B‖ * R)))] with M hM
  intro x hx
  obtain ⟨hm, hb⟩ := max_lt_iff.mp hM
  have hm0 : 0 < M := by linarith
  have hb' := (B.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx.le (norm_nonneg _))
  obtain ⟨-, h1, h2⟩ := pair_saturated (M := M) (c := c) he hb' (by linarith)
  have hy : k / M / k = M⁻¹ := by field_simp
  have h0 : M⁻¹ • (M • e) = e := inv_smul_smul₀ hm0.ne' e
  have hplus : M⁻¹ • B x + e = M⁻¹ • (B x + M • e) := by rw [smul_add, h0]
  have hminus : M⁻¹ • B x - e = M⁻¹ • (B x - M • e) := by rw [smul_sub, h0]
  simp only [reciprocalField, perturbed, pairField, hy, map_smul, one_smul,
    hplus, hminus]
  rw [smul_add (2 * c), reciprocal_clip hc hm (by linarith : M / 2 < ‖B x + M • e‖),
    reciprocal_clip hc hm (by linarith : M / 2 < ‖B x - M • e‖)]

/-- Scaling k lets a single product ball contain the entire orbit at parameter zero. -/
theorem reciprocal_regular (hR : 0 < R) (hF : ContDiffOn ℝ 1 F (Metric.ball 0 R))
    (c : ℝ) (B : E →L[ℝ] E) (he : ‖e‖ = 1) :
    ∃ k > 0, ContDiffOn ℝ 1 (reciprocalField F c B e k) (Metric.ball 0 R) := by
  let k := 1 + 4 * (‖B‖ * R * R)
  have hk : 0 < k := by unfold k; positivity
  refine ⟨k, hk, fun w hw => ?_⟩
  have hw' := mem_ball_zero_iff.mp hw
  have h1 : ‖w.1‖ < R := (norm_fst_le w).trans_lt hw'
  have h2 : ‖w.2‖ < R := (norm_snd_le w).trans_lt hw'
  have hb : ‖B ((w.1 / k) • w.2)‖ < 1 / 2 := by
    refine (B.le_opNorm _).trans_lt ?_
    rw [norm_smul, norm_div, Real.norm_of_nonneg hk.le]
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul h1.le h2.le (norm_nonneg _) hR.le)
      (norm_nonneg B)
    field_simp
    unfold k
    nlinarith
  have hp := pair_contDiffAt (c := 1 / 2) (M := 1) (n := 1) (by norm_num)
    he (le_refl ‖B ((w.1 / k) • w.2)‖) (by linarith)
  have hs : ContDiffAt ℝ 1 (fun w : ℝ × E => (w.1 / k) • w.2) w := by fun_prop
  exact ((hF.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr h2))).comp w
    contDiffAt_snd |>.sub (((hp.comp w hs).const_smul (2 * c)).const_smul (1 / 8 : ℝ))).contDiffWithinAt

/-- The actual ten-loss field, with arbitrary original losses and a self-adjoint pair. -/
theorem perturbed_equation [CompleteSpace E] (f : Fin 8 → E → ℝ)
    (c : ℝ) (hB : IsSelfAdjoint B) (e : E) (M : ℝ) (x : E) :
    clippedFlow c (Sum.elim f (fun j => quadraticLoss (![M, -M] j • e) B)) x =
      (4 / 5 : ℝ) • perturbed (clippedFlow c f) c B e M x := by
  simp only [clippedFlow, weightedField, Fintype.card_sum, Fintype.card_fin,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_two, quadraticLoss_gradient hB,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_smul, perturbed,
    pairField, ← Finset.smul_sum]
  norm_num
  rw [add_comm (M • e), add_comm (-(M • e))]
  simp only [sub_eq_add_neg]
  module

end Clipping
