module

public import Clipping.Clip
public import Clipping.Annulus
public import Clipping.Balance
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
noncomputable section
namespace Clipping
open scoped RealInnerProductSpace Topology

section Pair

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {c M ρ : ℝ} {B : E →L[ℝ] E} {e x : E}

/-- The sum of the clipped gradients `B x ± M e` of the two added losses. -/
def pairField (c : ℝ) (B : E →L[ℝ] E) (e : E) (M : ℝ) (x : E) : E :=
  clip c (B x + M • e) + clip c (B x - M • e)

/-- The derivative of the pair field where both gradients are strictly clipped. -/
def pairFieldDeriv (c : ℝ) (B : E →L[ℝ] E) (e : E) (M : ℝ) (x : E) : E →L[ℝ] E :=
  (clipDeriv c (B x + M • e)).comp B + (clipDeriv c (B x - M • e)).comp B

theorem cap_odd (c : ℝ) (g : E) : clip c (-g) = -clip c g := by
  rw [clip, clip, norm_neg, smul_neg]

/-- The linear terms cancel, and so do the clipped gradients at the origin. -/
theorem pair_cancel (c : ℝ) (B : E →L[ℝ] E) (e : E) (M : ℝ) (x : E) :
    (B x + M • e) + (B x - M • e) = (2 : ℝ) • B x ∧ pairField c B e M 0 = 0 := by
  refine ⟨by module, ?_⟩
  rw [pairField, map_zero, zero_add, zero_sub, cap_odd, add_neg_cancel]

/-- Where `B x` is orthogonal to `e`, the pair contributes `2c B x / √(M² + ‖B x‖²)`. -/
theorem pair_plane (he : ‖e‖ = 1) (hx : ⟪B x, e⟫ = 0) (hM : c ≤ M) :
    pairField c B e M x = (2 * c / √(M ^ 2 + ‖B x‖ ^ 2)) • B x := by
  have hsq (s : ℝ) : ‖B x + s • e‖ ^ 2 = s ^ 2 + ‖B x‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, hx, norm_smul, he, Real.norm_eq_abs, mul_one,
      sq_abs]
    ring
  have hr (s : ℝ) (hs : s ^ 2 = M ^ 2) : ‖B x + s • e‖ = √(M ^ 2 + ‖B x‖ ^ 2) := by
    rw [← hs, ← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hc : c ≤ √(M ^ 2 + ‖B x‖ ^ 2) := by
    refine hM.trans ((le_abs_self M).trans ?_)
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have h1 : clip c (B x + M • e) = (c / √(M ^ 2 + ‖B x‖ ^ 2)) • (B x + M • e) := by
    rw [clip_of_ge (by rw [hr M rfl]; exact hc), hr M rfl]
  have h2 : clip c (B x - M • e) = (c / √(M ^ 2 + ‖B x‖ ^ 2)) • (B x - M • e) := by
    rw [sub_eq_add_neg, ← neg_smul, clip_of_ge (by rw [hr (-M) (neg_sq M)]; exact hc),
      hr (-M) (neg_sq M)]
  rw [pairField, h1, h2]
  module

/-- Both gradient norms are at least `M - ρ`, which exceeds the cap. -/
theorem pair_saturated (he : ‖e‖ = 1) (hx : ‖B x‖ ≤ ρ) (hM : c + ρ < M) :
    c < M - ρ ∧ M - ρ ≤ ‖B x + M • e‖ ∧ M - ρ ≤ ‖B x - M • e‖ := by
  have hm : M ≤ ‖M • e‖ := by
    rw [norm_smul, he, mul_one, Real.norm_eq_abs]
    exact le_abs_self M
  have h1 : ‖M • e‖ ≤ ‖B x + M • e‖ + ‖B x‖ := by
    simpa using norm_sub_le (B x + M • e) (B x)
  have h2 : ‖M • e‖ ≤ ‖B x‖ + ‖B x - M • e‖ := by
    simpa using norm_sub_le (B x) (B x - M • e)
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Each clipped gradient lies within `2cρ/M` of its constant `± c e`. -/
theorem pair_near_const (hc : 0 < c) (he : ‖e‖ = 1) (hx : ‖B x‖ ≤ ρ) (hM : c + ρ < M) :
    ‖clip c (B x + M • e) - c • e‖ ≤ 2 * c * ρ / M ∧
    ‖clip c (B x - M • e) + c • e‖ ≤ 2 * c * ρ / M := by
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hx
  have hM0 : 0 < M := by linarith
  have key (y : E) (hy : ‖y‖ ≤ ρ) : ‖clip c (y + M • e) - c • e‖ ≤ 2 * c * ρ / M := by
    set g := y + M • e with hg
    have hme : ‖M • e‖ = M := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg hM0.le]
    have hd : |‖M • e‖ - ‖g‖| ≤ ‖y‖ := by
      simpa [hg] using abs_norm_sub_norm_le (M • e) g
    rw [hme] at hd
    have hgc : c ≤ ‖g‖ := by linarith [(abs_le.mp hd).2]
    have hg0 : ‖g‖ ≠ 0 := (hc.trans_le hgc).ne'
    have hce : c • e = (c / M) • (g - y) := by
      rw [hg, add_sub_cancel_left, smul_smul, div_mul_cancel₀ c hM0.ne']
    have hsplit : clip c g - c • e = (c / ‖g‖ - c / M) • g + (c / M) • y := by
      rw [clip_of_ge hgc, hce]
      module
    have ha : ‖(c / ‖g‖ - c / M) • g‖ = c / M * |M - ‖g‖| := by
      rw [norm_smul, Real.norm_eq_abs,
        show c / M * |M - ‖g‖| = |(c / ‖g‖ - c / M) * ‖g‖| by
          rw [show (c / ‖g‖ - c / M) * ‖g‖ = c / M * (M - ‖g‖) by field_simp, abs_mul,
            abs_of_pos (div_pos hc hM0)],
        abs_mul, abs_norm]
    have hb : ‖(c / M) • y‖ = c / M * ‖y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (div_pos hc hM0).le]
    rw [hsplit]
    calc _ ≤ ‖(c / ‖g‖ - c / M) • g‖ + ‖(c / M) • y‖ := norm_add_le _ _
      _ ≤ c / M * ρ + c / M * ρ := by
        rw [ha, hb]
        exact add_le_add (mul_le_mul_of_nonneg_left (hd.trans hy) (div_pos hc hM0).le)
          (mul_le_mul_of_nonneg_left hy (div_pos hc hM0).le)
      _ = 2 * c * ρ / M := by ring
  refine ⟨key (B x) hx, ?_⟩
  have h := key (-B x) (by rwa [norm_neg])
  rwa [show B x - M • e = -(-B x + M • e) by abel, cap_odd,
    show -clip c (-B x + M • e) + c • e = -(clip c (-B x + M • e) - c • e) by abel, norm_neg]

theorem pair_norm_le (hc : 0 < c) (he : ‖e‖ = 1) (hx : ‖B x‖ ≤ ρ) (hM : c + ρ < M) :
    ‖pairField c B e M x‖ ≤ 4 * c * ρ / M := by
  obtain ⟨h1, h2⟩ := pair_near_const hc he hx hM
  have h : pairField c B e M x =
      (clip c (B x + M • e) - c • e) + (clip c (B x - M • e) + c • e) := by
    rw [pairField]
    abel
  rw [h]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ 2 * c * ρ / M + 2 * c * ρ / M := add_le_add h1 h2
    _ = 4 * c * ρ / M := by ring

/-- The full Fréchet derivative on `E`, transverse directions included. -/
theorem pair_hasFDerivAt (hc : 0 < c) (he : ‖e‖ = 1) (hx : ‖B x‖ ≤ ρ) (hM : c + ρ < M) :
    HasFDerivAt (pairField c B e M) (pairFieldDeriv c B e M x) x := by
  obtain ⟨hlt, h1, h2⟩ := pair_saturated he hx hM
  have d1 := (clip_hasFDerivAt_saturated hc (hlt.trans_le h1)).comp x
    (B.hasFDerivAt.add_const (M • e))
  have d2 := (clip_hasFDerivAt_saturated hc (hlt.trans_le h2)).comp x
    (B.hasFDerivAt.sub_const (M • e))
  exact d1.add d2

theorem pair_deriv_norm_le (hc : 0 < c) (he : ‖e‖ = 1) (hx : ‖B x‖ ≤ ρ) (hM : c + ρ < M) :
    ‖pairFieldDeriv c B e M x‖ ≤ 2 * c * ‖B‖ / (M - ρ) := by
  obtain ⟨hlt, h1, h2⟩ := pair_saturated he hx hM
  have hpos : 0 < M - ρ := hc.trans hlt
  have hb (g : E) (hg : M - ρ ≤ ‖g‖) : ‖(clipDeriv c g).comp B‖ ≤ c * ‖B‖ / (M - ρ) := by
    calc _ ≤ ‖clipDeriv c g‖ * ‖B‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ c / ‖g‖ * ‖B‖ := mul_le_mul_of_nonneg_right (clipDeriv_norm_le hc.le g) (norm_nonneg _)
      _ ≤ c / (M - ρ) * ‖B‖ :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hc.le hpos hg) (norm_nonneg _)
      _ = c * ‖B‖ / (M - ρ) := by ring
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ c * ‖B‖ / (M - ρ) + c * ‖B‖ / (M - ρ) := add_le_add (hb _ h1) (hb _ h2)
    _ = 2 * c * ‖B‖ / (M - ρ) := by ring

theorem pair_contDiffAt {n : WithTop ℕ∞} (hc : 0 < c) (he : ‖e‖ = 1) (hx : ‖B x‖ ≤ ρ)
    (hM : c + ρ < M) : ContDiffAt ℝ n (pairField c B e M) x := by
  obtain ⟨hlt, h1, h2⟩ := pair_saturated he hx hM
  have hclip (g : E) (hg : c < ‖g‖) : ContDiffAt ℝ n (clip c) g := by
    have hg0 : g ≠ 0 := norm_pos_iff.mp (hc.trans hg)
    refine ContDiffAt.congr_of_eventuallyEq
      (((contDiffAt_const (c := c)).fun_div (contDiffAt_norm ℝ hg0) (hc.trans hg).ne').smul
        contDiffAt_id) ?_
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hg] with h hh
    exact clip_of_ge hh.le
  exact ((hclip _ (hlt.trans_le h1)).comp x (B.contDiff.add contDiff_const).contDiffAt).add
    ((hclip _ (hlt.trans_le h2)).comp x (B.contDiff.sub contDiff_const).contDiffAt)

/-- Explicit form of the limit: values and derivatives are uniformly small for large `M`. -/
theorem pair_C1_small (hc : 0 < c) (he : ‖e‖ = 1) {S : Set E} (hS : ∀ x ∈ S, ‖B x‖ ≤ ρ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀, ∀ M ≥ M₀, ∀ x ∈ S,
      ‖pairField c B e M x‖ < ε ∧ ‖fderiv ℝ (pairField c B e M) x‖ < ε := by
  set r := max ρ 0
  have hr : 0 ≤ r := le_max_right _ _
  have hS' : ∀ x ∈ S, ‖B x‖ ≤ r := fun x hx => (hS x hx).trans (le_max_left _ _)
  refine ⟨c + r + 1 + 4 * c * r / ε + 2 * c * ‖B‖ / ε, fun M hM x hx => ?_⟩
  have h1 : 0 ≤ 4 * c * r / ε := by positivity
  have h2 : 0 ≤ 2 * c * ‖B‖ / ε := by positivity
  have hcM : c + r < M := by linarith
  have hM0 : 0 < M := by linarith
  have hMr : 0 < M - r := by linarith
  refine ⟨(pair_norm_le hc he (hS' x hx) hcM).trans_lt ?_, ?_⟩
  · rw [div_lt_iff₀ hM0]
    have := (div_lt_iff₀ hε).mp (show 4 * c * r / ε < M by linarith)
    linarith
  · rw [(pair_hasFDerivAt hc he (hS' x hx) hcM).fderiv]
    refine (pair_deriv_norm_le hc he (hS' x hx) hcM).trans_lt ?_
    rw [div_lt_iff₀ hMr]
    have := (div_lt_iff₀ hε).mp (show 2 * c * ‖B‖ / ε < M - r by linarith)
    linarith

/-- On a bounded set the pair field is eventually smooth and tends to zero in `C¹`. -/
theorem pair_tendsto_C1 {n : WithTop ℕ∞} (hc : 0 < c) (he : ‖e‖ = 1) {S : Set E}
    (hS : Bornology.IsBounded S) :
    (∀ᶠ M in Filter.atTop, ∀ x ∈ S, ContDiffAt ℝ n (pairField c B e M) x) ∧
    TendstoUniformlyOn (fun M => pairField c B e M) 0 Filter.atTop S ∧
    TendstoUniformlyOn (fun M => fderiv ℝ (pairField c B e M)) 0 Filter.atTop S := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hS
  have hb : ∀ x ∈ S, ‖B x‖ ≤ ‖B‖ * R := fun x hx =>
    (B.le_opNorm x).trans (mul_le_mul_of_nonneg_left (hR x hx) (norm_nonneg _))
  refine ⟨Filter.eventually_atTop.mpr ⟨c + ‖B‖ * R + 1, fun M hM x hx =>
    pair_contDiffAt hc he (hb x hx) (by linarith)⟩, ?_⟩
  constructor <;> refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_ <;>
    obtain ⟨M₀, hM₀⟩ := pair_C1_small hc he hb hε <;>
    refine Filter.eventually_atTop.mpr ⟨M₀, fun M hM x hx => ?_⟩
  · simpa using (hM₀ M hM x hx).1
  · simpa using (hM₀ M hM x hx).2

/-- On a bounded set the two clipped gradients tend uniformly to `c e` and `-c e`. -/
theorem pair_tendsto_const (hc : 0 < c) (he : ‖e‖ = 1) {S : Set E}
    (hS : Bornology.IsBounded S) :
    TendstoUniformlyOn (fun (M : ℝ) x => clip c (B x + M • e)) (fun _ => c • e) Filter.atTop S ∧
    TendstoUniformlyOn (fun (M : ℝ) x => clip c (B x - M • e)) (fun _ => -(c • e))
      Filter.atTop S := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hS
  set r := max (‖B‖ * R) 0
  have hr : 0 ≤ r := le_max_right _ _
  have hb : ∀ x ∈ S, ‖B x‖ ≤ r := fun x hx =>
    ((B.le_opNorm x).trans (mul_le_mul_of_nonneg_left (hR x hx) (norm_nonneg _))).trans
      (le_max_left _ _)
  have hev : ∀ ε > 0, ∀ᶠ M in Filter.atTop, c + r < M ∧ 2 * c * r / M < ε := by
    intro ε hε
    refine Filter.eventually_atTop.mpr ⟨c + r + 1 + 2 * c * r / ε, fun M hM => ?_⟩
    have h1 : 0 ≤ 2 * c * r / ε := by positivity
    have hM0 : 0 < M := by linarith
    refine ⟨by linarith, ?_⟩
    rw [div_lt_iff₀ hM0]
    have := (div_lt_iff₀ hε).mp (show 2 * c * r / ε < M by linarith)
    linarith
  constructor <;> refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
    (hev ε hε).mono fun M hM x hx => ?_
  · rw [dist_comm, dist_eq_norm]
    exact (pair_near_const hc he (hb x hx) hM.1).1.trans_lt hM.2
  · rw [dist_comm, dist_eq_norm, sub_neg_eq_add]
    exact (pair_near_const hc he (hb x hx) hM.1).2.trans_lt hM.2

theorem cap_homogeneous {t : ℝ} (ht : 0 < t) (c : ℝ) (g : E) :
    clip (t * c) (t • g) = t • clip c g := by
  rw [clip, clip, norm_smul, Real.norm_of_nonneg ht.le, ← mul_max_of_nonneg _ _ ht.le,
    smul_smul, smul_smul, mul_div_mul_left _ _ ht.ne', mul_comm]

/-- Multiplying a loss by `2c` turns clipping at `1/2` into clipping at `c`. -/
theorem cap_scale (hc : 0 < c) (g : E) : clip c ((2 * c) • g) = (2 * c) • clip (1 / 2) g := by
  rw [← cap_homogeneous (by positivity : (0 : ℝ) < 2 * c), show 2 * c * (1 / 2) = c by ring]

end Pair

section Ten
open Matrix WithLp

/-- The negative mean of the ten clipped gradients at cap `c`, all with weight 1/10: the eight
seed gradients multiplied by `2c` and the two gradients `B x ± M e`. -/
def tenField (c η : ℝ) (B : V ℝ →L[ℝ] V ℝ) (e : V ℝ) (M : ℝ) (x : Coord) : Coord :=
  (-1 / 10 : ℝ) • (∑ p : Frame, (clip c ((2 * c) • toLp 2 (sampleGrad η p x))).ofLp +
    (clip c (B (toLp 2 x) + M • e)).ofLp + (clip c (B (toLp 2 x) - M • e)).ofLp)

theorem tenloss_mean {c : ℝ} (hc : 0 < c) (η : ℝ) (B : V ℝ →L[ℝ] V ℝ) (e : V ℝ) (M : ℝ)
    (x : Coord) :
    tenField c η B e M x = (8 / 10 : ℝ) • ((2 * c) • clippedField (1 / 2) η x) -
      (1 / 10 : ℝ) • (pairField c B e M (toLp 2 x)).ofLp := by
  have h (v : Coord) : (clip c ((2 * c) • toLp 2 v)).ofLp =
      (2 * c) • ((1 / 2 / max (1 / 2) (length3 v)) • v) := by
    rw [cap_scale hc, clip, ofLp_smul, ofLp_smul, ofLp_toLp]
    rfl
  simp only [tenField, clippedField, descent, pairField, h, ← Finset.smul_sum, ofLp_add]
  module

/-- On the saturated ball the eight scaled losses contribute `8/10 · c` times the unit field. -/
theorem tenloss_unit {c η : ℝ} (hc : 0 < c) (hη : 0 ≤ η) (hcap : η ≤ cap)
    (B : V ℝ →L[ℝ] V ℝ) (e : V ℝ) (M : ℝ) (x : Coord) (hx : length3 x ≤ η) :
    tenField c η B e M x = (8 / 10 * c) • unitField η x -
      (1 / 10 : ℝ) • (pairField c B e M (toLp 2 x)).ofLp := by
  rw [tenloss_mean hc, ← saturated_rescaling hη hcap x hx]
  module

/-- The balancing matrix preserves the plane `x₃ = 0`, so the planar formula holds there. -/
theorem tenloss_plane {c M : ℝ} (hM : c ≤ M) (η l : ℝ) (x : Coord) (hx : x 2 = 0) :
    pairField c (toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (balance ((2 * c) • meanConj (H η)) l))
        (EuclideanSpace.single 2 1) M (toLp 2 x) =
      (2 * c / √(M ^ 2 + length3 (balance ((2 * c) • meanConj (H η)) l *ᵥ x) ^ 2)) •
        toLp 2 (balance ((2 * c) • meanConj (H η)) l *ᵥ x) := by
  have he : ‖(EuclideanSpace.single 2 1 : V ℝ)‖ = 1 := by simp
  have hp : ⟪toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (balance ((2 * c) • meanConj (H η)) l)
      (toLp 2 x), EuclideanSpace.single 2 1⟫ = 0 := by
    rw [EuclideanSpace.inner_single_right, toEuclideanCLM_toLp]
    simp [balance, mean_hessian, mulVec, dotProduct, Fin.sum_univ_three, hx]
  rw [pair_plane he hp hM, toEuclideanCLM_toLp]
  rfl

/-- The ten-loss field tends to `8/10 · c` times the unit field in `C¹` on the ball. -/
theorem tenloss_C1 {n : WithTop ℕ∞} {c η : ℝ} (hc : 0 < c) (hη : 0 ≤ η) (hcap : η ≤ cap)
    (B : V ℝ →L[ℝ] V ℝ) {e : V ℝ} (he : ‖e‖ = 1) :
    (∀ᶠ M in Filter.atTop, ∀ x ∈ {x | length3 x < η},
      ContDiffAt ℝ n (fun y => tenField c η B e M y - (8 / 10 * c) • unitField η y) x) ∧
    TendstoUniformlyOn (fun M => tenField c η B e M) (fun x => (8 / 10 * c) • unitField η x)
      Filter.atTop {x | length3 x ≤ η} ∧
    TendstoUniformlyOn
      (fun M => fderiv ℝ (fun y => tenField c η B e M y - (8 / 10 * c) • unitField η y)) 0
      Filter.atTop {x | length3 x < η} := by
  obtain ⟨L, hL1, hL2⟩ : ∃ L : V ℝ ≃L[ℝ] Coord, ⇑L = ofLp ∧ ⇑L.symm = toLp 2 :=
    ⟨PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ), rfl, rfl⟩
  set a := ‖(L : V ℝ →L[ℝ] Coord)‖
  set b := ‖(L.symm : Coord →L[ℝ] V ℝ)‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  have hS : ∀ v ∈ {v : V ℝ | ‖v‖ ≤ η}, ‖B v‖ ≤ ‖B‖ * η := fun v hv =>
    (B.le_opNorm v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
  have hP (M : ℝ) : (fun y : Coord => (pairField c B e M (toLp 2 y)).ofLp) =
      L ∘ (pairField c B e M ∘ L.symm) := by
    rw [hL1, hL2]
    rfl
  have hdiff (M : ℝ) (x : Coord) (hx : length3 x ≤ η) :
      tenField c η B e M x - (8 / 10 * c) • unitField η x =
        ((-1 / 10 : ℝ) • (L ∘ (pairField c B e M ∘ L.symm))) x := by
    rw [← hP, tenloss_unit hc hη hcap B e M x hx, Pi.smul_apply]
    module
  have hmem (x : Coord) (hx : length3 x ≤ η) : L.symm x ∈ {v : V ℝ | ‖v‖ ≤ η} := by
    rw [hL2]
    exact hx
  have hopen : IsOpen {y : Coord | length3 y < η} := by
    have hcont : Continuous fun y : Coord => length3 y := by
      have := L.symm.continuous.norm
      rw [hL2] at this
      exact this
    exact isOpen_lt hcont continuous_const
  have hev (M : ℝ) (x : Coord) (hx : x ∈ {x | length3 x < η}) :
      (fun y => tenField c η B e M y - (8 / 10 * c) • unitField η y) =ᶠ[𝓝 x]
        (-1 / 10 : ℝ) • (L ∘ (pairField c B e M ∘ L.symm)) := by
    filter_upwards [hopen.mem_nhds hx] with y hy using hdiff M y (le_of_lt hy)
  refine ⟨Filter.eventually_atTop.mpr ⟨c + ‖B‖ * η + 1, fun M hM x hx => ?_⟩, ?_⟩
  · have hp := pair_contDiffAt (n := n) hc he (hS _ (hmem x (le_of_lt hx))) (by linarith)
    exact ((L.contDiff.contDiffAt.comp x (hp.comp x L.symm.contDiff.contDiffAt)).const_smul
      (-1 / 10 : ℝ)).congr_of_eventuallyEq (hev M x hx)
  constructor <;> refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  · obtain ⟨M₀, hM₀⟩ := pair_C1_small hc he hS (ε := ε / (a + 1)) (by positivity)
    refine Filter.eventually_atTop.mpr ⟨M₀, fun M hM x hx => ?_⟩
    rw [dist_comm, dist_eq_norm, hdiff M x hx, Pi.smul_apply, norm_smul, Function.comp_apply,
      Function.comp_apply]
    have h1 := (L : V ℝ →L[ℝ] Coord).le_opNorm (pairField c B e M (L.symm x))
    have h2 := (hM₀ M hM (L.symm x) (hmem x hx)).1
    have h3 : a * ‖pairField c B e M (L.symm x)‖ ≤ a * (ε / (a + 1)) :=
      mul_le_mul_of_nonneg_left h2.le ha0
    have h4 : a * (ε / (a + 1)) < ε := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith
    have h5 : ‖(-1 / 10 : ℝ)‖ ≤ 1 := by norm_num
    calc ‖(-1 / 10 : ℝ)‖ * ‖L (pairField c B e M (L.symm x))‖
        ≤ 1 * (a * ‖pairField c B e M (L.symm x)‖) :=
          mul_le_mul h5 h1 (norm_nonneg _) zero_le_one
      _ < ε := by linarith
  · obtain ⟨M₀, hM₀⟩ := pair_C1_small hc he hS (ε := ε / ((a + 1) * (b + 1))) (by positivity)
    refine Filter.eventually_atTop.mpr ⟨M₀, fun M hM x hx => ?_⟩
    rw [Pi.zero_apply, dist_zero_left, (hev M x hx).fderiv_eq, fderiv_const_smul_field,
      Pi.smul_apply, L.comp_fderiv, L.symm.comp_right_fderiv, norm_smul]
    have h2 := (hM₀ M hM (L.symm x) (hmem x (le_of_lt hx))).2
    have h1 : ‖(L : V ℝ →L[ℝ] Coord).comp
        ((fderiv ℝ (pairField c B e M) (L.symm x)).comp (L.symm : Coord →L[ℝ] V ℝ))‖ ≤
        a * (‖fderiv ℝ (pairField c B e M) (L.symm x)‖ * b) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) ha0)
    have h3 : a * (‖fderiv ℝ (pairField c B e M) (L.symm x)‖ * b) ≤
        a * (ε / ((a + 1) * (b + 1)) * b) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2.le hb0) ha0
    have h4 : a * (ε / ((a + 1) * (b + 1)) * b) < ε := by
      rw [show a * (ε / ((a + 1) * (b + 1)) * b) = ε * (a * b) / ((a + 1) * (b + 1)) by ring,
        div_lt_iff₀ (by positivity)]
      nlinarith
    have h5 : ‖(-1 / 10 : ℝ)‖ ≤ 1 := by norm_num
    calc ‖(-1 / 10 : ℝ)‖ * ‖(L : V ℝ →L[ℝ] Coord).comp
          ((fderiv ℝ (pairField c B e M) (L.symm x)).comp (L.symm : Coord →L[ℝ] V ℝ))‖
        ≤ 1 * (a * (‖fderiv ℝ (pairField c B e M) (L.symm x)‖ * b)) :=
          mul_le_mul h5 h1 (norm_nonneg _) zero_le_one
      _ < ε := by linarith

end Ten

section Persist

/-- A map with derivative at most `k < 1` on `[a - r, a + r]` that moves `a` by at most
`(1 - k) r` has a unique fixed point there, and it is attracting. -/
theorem persist_contraction {g : ℝ → ℝ} {a r k : ℝ} (hr : 0 ≤ r) (hk : k < 1)
    (hd : ∀ s ∈ Set.Icc (a - r) (a + r), DifferentiableAt ℝ g s ∧ |deriv g s| ≤ k)
    (ha : |g a - a| ≤ (1 - k) * r) :
    Set.MapsTo g (Set.Icc (a - r) (a + r)) (Set.Icc (a - r) (a + r)) ∧
    ∃ s ∈ Set.Icc (a - r) (a + r), g s = s ∧ |deriv g s| < 1 ∧
      ∀ t ∈ Set.Icc (a - r) (a + r), g t = t → t = s := by
  have haI : a ∈ Set.Icc (a - r) (a + r) := ⟨by linarith, by linarith⟩
  have hk0 : 0 ≤ k := (abs_nonneg _).trans (hd a haI).2
  have hlip : ∀ s ∈ Set.Icc (a - r) (a + r), ∀ t ∈ Set.Icc (a - r) (a + r),
      |g t - g s| ≤ k * |t - s| := fun s hs t ht => by
    simpa only [Real.norm_eq_abs] using
      (convex_Icc (a - r) (a + r)).norm_image_sub_le_of_norm_deriv_le
        (fun z hz => (hd z hz).1) (fun z hz => by simpa only [Real.norm_eq_abs] using (hd z hz).2)
        hs ht
  have hmap : Set.MapsTo g (Set.Icc (a - r) (a + r)) (Set.Icc (a - r) (a + r)) := by
    intro s hs
    have h2 : |s - a| ≤ r := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h3 : |g s - a| ≤ r := by
      calc |g s - a| = |(g s - g a) + (g a - a)| := by ring_nf
        _ ≤ |g s - g a| + |g a - a| := abs_add_le _ _
        _ ≤ k * r + (1 - k) * r :=
          add_le_add ((hlip a haI s hs).trans (mul_le_mul_of_nonneg_left h2 hk0)) ha
        _ = r := by ring
    exact ⟨by linarith [(abs_le.mp h3).1], by linarith [(abs_le.mp h3).2]⟩
  have hab : a - r ≤ a + r := by linarith
  have hcont : ContinuousOn (fun s => g s - s) (Set.Icc (a - r) (a + r)) :=
    ContinuousOn.sub (fun z hz => (hd z hz).1.continuousAt.continuousWithinAt) continuousOn_id
  obtain ⟨s, hs, hfix⟩ := intermediate_value_Icc' hab hcont
    ⟨sub_nonpos.mpr (hmap (Set.right_mem_Icc.mpr hab)).2,
     sub_nonneg.mpr (hmap (Set.left_mem_Icc.mpr hab)).1⟩
  have hgs : g s = s := sub_eq_zero.mp hfix
  refine ⟨hmap, s, hs, hgs, (hd s hs).2.trans_lt hk, fun t ht hgt => ?_⟩
  have h := hlip s hs t ht
  rw [hgt, hgs] at h
  have h0 : |t - s| = 0 := le_antisymm (by nlinarith [abs_nonneg (t - s)]) (abs_nonneg _)
  linarith [abs_eq_zero.mp h0]

/-- An attracting fixed point persists, unique and attracting, under `C¹`-small changes. -/
theorem persist_fixed_point {f : ℝ → ℝ} {s₀ : ℝ} (hf : ContinuousAt (deriv f) s₀)
    (h0 : f s₀ = s₀) (h1 : |deriv f s₀| < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, r ≤ ε ∧ ∃ δ > 0, ∀ g : ℝ → ℝ,
      (∀ s ∈ Set.Icc (s₀ - r) (s₀ + r), DifferentiableAt ℝ g s ∧
        |g s - f s| ≤ δ ∧ |deriv g s - deriv f s| ≤ δ) →
      Set.MapsTo g (Set.Icc (s₀ - r) (s₀ + r)) (Set.Icc (s₀ - r) (s₀ + r)) ∧
      ∃ s ∈ Set.Icc (s₀ - r) (s₀ + r), g s = s ∧ |deriv g s| < 1 ∧
        ∀ t ∈ Set.Icc (s₀ - r) (s₀ + r), g t = t → t = s := by
  set q := (1 + |deriv f s₀|) / 2 with hq
  have hq1 : q < 1 := by linarith
  have hq0 : |deriv f s₀| < q := by linarith
  obtain ⟨r₀, hr₀, hball⟩ := Metric.continuousAt_iff.mp hf (q - |deriv f s₀|) (by linarith)
  set r := min (r₀ / 2) ε
  have hr : 0 < r := lt_min (by linarith) hε
  have hrr : r ≤ r₀ / 2 := min_le_left _ _
  set δ := (1 - q) / 2 * min r 1
  have hδ : 0 < δ := mul_pos (by linarith) (lt_min hr one_pos)
  have hδ1 : δ ≤ (1 - q) / 2 := mul_le_of_le_one_right (by linarith) (min_le_right _ _)
  have hδr : δ ≤ (1 - q) / 2 * r := mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
  refine ⟨r, hr, min_le_right _ _, δ, hδ, fun g hg => ?_⟩
  refine persist_contraction (k := q + δ) hr.le (by linarith) (fun s hs => ⟨(hg s hs).1, ?_⟩) ?_
  · have hdist : dist s s₀ < r₀ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, hs.2]
    have hfs := hball hdist
    rw [Real.dist_eq] at hfs
    have e1 := abs_sub_abs_le_abs_sub (deriv f s) (deriv f s₀)
    have e2 := abs_sub_abs_le_abs_sub (deriv g s) (deriv f s)
    linarith [(hg s hs).2.2]
  · have h := (hg s₀ ⟨by linarith, by linarith⟩).2.1
    rw [h0] at h
    nlinarith [mul_le_mul_of_nonneg_right hδ1 hr.le]

end Persist

end Clipping
