module

public import Clipping.ReturnSpectrum

@[expose] public section
noncomputable section
namespace Clipping
open WithLp Set Filter Polynomial
open scoped Topology NNReal RealInnerProductSpace

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- An equivalent norm, rescaled to dominate the original one. -/
structure EquivalentNorm (N : Y → ℝ) (M : ℝ) : Prop where
  positive : 0 < M
  lower (x : Y) : ‖x‖ ≤ N x
  upper (x : Y) : N x ≤ M * ‖x‖
  triangle (x y : Y) : N (x + y) ≤ N x + N y
  scale (a : ℝ) (x : Y) : N (a • x) = |a| * N x

theorem equivalent_zero {N : Y → ℝ} {M : ℝ} (h : EquivalentNorm N M) : N 0 = 0 := by
  simpa using h.scale 0 0

/-- Auxiliary norm on all of Y contracting on the kernel of p(D). -/
def ContractsKernel (D : Y →L[ℝ] Y) (p : ℝ[X]) : Prop :=
  ∃ (N : Y → ℝ) (M q : ℝ), EquivalentNorm N M ∧ q ∈ Ioo (0 : ℝ) 1 ∧
    ∀ x : Y, aeval (D : Module.End ℝ Y) p x = 0 → N (D x) ≤ q * N x

theorem kernel_one (D : Y →L[ℝ] Y) : ContractsKernel D 1 := by
  refine ⟨norm, 1, 1 / 2, ⟨one_pos, fun _ => le_rfl, fun _ => by simp, norm_add_le,
    fun a x => by rw [norm_smul, Real.norm_eq_abs]⟩, by constructor <;> norm_num, ?_⟩
  intro x hx
  simp at hx
  simp [hx]

/-- Add one real root. The new norm controls the shear by measuring (D - aI)x
in the previous norm. No diagonalizability or separation of roots is needed. -/
theorem kernel_factor {D : Y →L[ℝ] Y} {p : ℝ[X]} (hp : ContractsKernel D p)
    {a : ℝ} (ha : |a| < 1) : ContractsKernel D (p * (X - C a)) := by
  obtain ⟨N, M, q, hN, ⟨hq0, hq⟩, h⟩ := hp
  obtain ⟨s, hs, hs1⟩ := exists_between (max_lt hq ha)
  obtain ⟨hqs, has⟩ := max_lt_iff.mp hs
  let B := D - a • ContinuousLinearMap.id ℝ Y
  let w := (s - q)⁻¹
  have hw : 0 < w := inv_pos.mpr (sub_pos.mpr hqs)
  have he (x : Y) : B x = D x - a • x := rfl
  refine ⟨fun x => ‖x‖ + w * N (B x), 1 + w * (M * ‖B‖), s,
    ⟨by have := hN.positive; positivity, fun x => ?_, fun x => ?_, fun x y => ?_,
      fun c x => ?_⟩, ⟨hq0.trans hqs, hs1⟩, fun x hx => ?_⟩
  · exact le_add_of_nonneg_right (mul_nonneg hw.le ((norm_nonneg _).trans (hN.lower _)))
  · have hb := (hN.upper (B x)).trans
      (mul_le_mul_of_nonneg_left (B.le_opNorm x) hN.positive.le)
    nlinarith only [mul_le_mul_of_nonneg_left hb hw.le]
  · rw [map_add]
    linarith only [norm_add_le x y, mul_le_mul_of_nonneg_left (hN.triangle (B x) (B y)) hw.le]
  · rw [map_smul, hN.scale, norm_smul, Real.norm_eq_abs]
    ring
  · have hbx : aeval (D : Module.End ℝ Y) p (B x) = 0 := by
      rw [map_mul, map_sub, aeval_X, aeval_C] at hx
      exact hx
    have hc : B (D x) = D (B x) := by rw [he, he, map_sub, map_smul]
    have hn : ‖D x‖ ≤ N (B x) + s * ‖x‖ := by
      calc
        ‖D x‖ = ‖B x + a • x‖ := by rw [he, sub_add_cancel]
        _ ≤ ‖B x‖ + ‖a • x‖ := norm_add_le _ _
        _ ≤ N (B x) + s * ‖x‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact add_le_add (hN.lower _) (mul_le_mul_of_nonneg_right has.le (norm_nonneg _))
    have hw' : w * (s - q) = 1 := inv_mul_cancel₀ (sub_pos.mpr hqs).ne'
    dsimp only
    rw [hc]
    nlinarith only [hn, mul_le_mul_of_nonneg_left (h (B x) hbx) hw.le,
      congrArg (fun r => r * N (B x)) hw']

/-- Cayley-Hamilton applied to the full transverse polynomial. -/
theorem adapted_norm [FiniteDimensional ℝ Y] (D : Y →L[ℝ] Y) {μ ν lam : ℝ} {n : ℕ}
    (hμ : |μ| < 1) (hν : |ν| < 1) (hl : |lam| < 1)
    (hc : (D : Module.End ℝ Y).charpoly = transversePoly μ ν lam n) :
    ∃ (N : Y → ℝ) (M q : ℝ), EquivalentNorm N M ∧ q ∈ Ioo (0 : ℝ) 1 ∧
      ∀ x, N (D x) ≤ q * N x := by
  have hv : ∀ k, ContractsKernel D (transversePoly μ ν lam k) := by
    intro k
    induction k with
    | zero =>
      simpa [transversePoly] using kernel_factor (kernel_factor (kernel_one D) hμ) hν
    | succ k ih =>
      simpa only [transversePoly, pow_succ, mul_assoc] using kernel_factor ih hl
  obtain ⟨N, M, q, hN, hq, hn⟩ := hv n
  exact ⟨N, M, q, hN, hq, fun x => hn x (by rw [← hc, LinearMap.aeval_self_charpoly]; rfl)⟩

/-- Strict differentiability transfers linear contraction to a two-point
Lipschitz estimate on a neighbourhood. -/
theorem adapted_contraction {P : Y → Y} {a : Y} {D : Y →L[ℝ] Y}
    (hd : HasStrictFDerivAt P D a) {N : Y → ℝ} {M q : ℝ} (hN : EquivalentNorm N M)
    (hq : q ∈ Ioo (0 : ℝ) 1) (h : ∀ x, N (D x) ≤ q * N x) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ∃ U ∈ 𝓝 a, ∀ x ∈ U, ∀ y ∈ U, N (P x - P y) ≤ s * N (x - y) := by
  obtain ⟨s, hqs, hs⟩ := exists_between hq.2
  have he : 0 < (s - q) / M := div_pos (sub_pos.mpr hqs) hN.positive
  obtain ⟨U, hu, ha, hh⟩ := exists_nhds_square (hd.isLittleO.bound he)
  refine ⟨s, ⟨hq.1.trans hqs, hs⟩, U, hu.mem_nhds ha, fun x hx y hy => ?_⟩
  have hr : ‖P x - P y - D (x - y)‖ ≤ (s - q) / M * ‖x - y‖ :=
    hh (mk_mem_prod hx hy)
  have hm := mul_le_mul_of_nonneg_left hr hN.positive.le
  rw [← mul_assoc, mul_div_cancel₀ _ hN.positive.ne'] at hm
  have ht := hN.triangle (P x - P y - D (x - y)) (D (x - y))
  rw [sub_add_cancel] at ht
  linarith only [ht, (hN.upper _).trans hm, h (x - y),
    mul_le_mul_of_nonneg_left (hN.lower (x - y)) (sub_pos.mpr hqs).le]

end Clipping
