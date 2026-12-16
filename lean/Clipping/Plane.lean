module

public import Clipping.Threshold
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.InnerProductSpace.Symmetric

@[expose] public section
noncomputable section
namespace Clipping

open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The order bounds need not be attained. -/
structure Bounds (H : E →ₗ[ℝ] E) (m M : ℝ) : Prop where
  symm : H.IsSymmetric
  lo (x : E) : m * ⟪x, x⟫ ≤ ⟪x, H x⟫
  hi (x : E) : ⟪x, H x⟫ ≤ M * ⟪x, x⟫

def Q (u x : E) : E := x - ⟪x, u⟫ • u

def J (H : E →ₗ[ℝ] E) (u : E) (α : ℝ) (x : E) : E := α • Q u (H x)

def T (A : E → E) (e v : E) : ℝ := ⟪e, A e⟫ + ⟪v, A v⟫

def W (A : E → E) (e v : E) : ℝ := ⟪e, A v⟫ - ⟪v, A e⟫

variable {H : E →ₗ[ℝ] E} {u e v : E} {m M α : ℝ}

theorem projection_sq (hu : ‖u‖ = 1) (e : E) :
    ⟪Q u e, e⟫ = ‖Q u e‖^2 ∧ ‖Q u e‖^2 = ‖e‖^2 - ⟪e, u⟫^2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [Q, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm e u, real_inner_self_eq_norm_sq u, real_inner_self_eq_norm_sq e, hu]
  constructor <;> ring

/-- Polarize at Qe ± ‖Qe‖e to recover the midpoint estimate. -/
theorem midpoint_bound (h : Bounds H m M) (hu : ‖u‖ = 1) (he : ‖e‖ = 1) :
    (M + m) / 2 * ‖Q u e‖^2 - (M - m) / 2 * ‖Q u e‖ ≤ ⟪Q u e, H e⟫ := by
  by_cases hz : Q u e = 0
  · simp [hz]
  let q := Q u e
  have hq : ⟪q, e⟫ = ‖q‖^2 := (projection_sq hu e).1
  have hs : ⟪e, H q⟫ = ⟪q, H e⟫ := (real_inner_comm (H q) e).trans (h.symm q e)
  have hlo := h.lo (q + ‖q‖ • e)
  have hhi := h.hi (q - ‖q‖ • e)
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm q e, hq,
    real_inner_self_eq_norm_sq q, real_inner_self_eq_norm_sq e, he, hs] at hlo hhi
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
  change ‖q‖ * ((M + m) / 2 * ‖q‖^2 - (M - m) / 2 * ‖q‖) ≤ ‖q‖ * ⟪q, H e⟫
  linarith only [hlo, hhi]

theorem trace_bound (h : Bounds H m M) (hm : 0 < m) (hmM : m ≤ M)
    (hu : ‖u‖ = 1) (he : ‖e‖ = 1) (hv : ⟪v, u⟫ = 0) (ha : 0 < α) :
    (⟪v, H v⟫ - m) + m * Delta (M / m) ≤
      (⟪v, H v⟫ - m) + m * planeQuad (M / m) ‖Q u e‖ ∧
    (⟪v, H v⟫ - m) + m * planeQuad (M / m) ‖Q u e‖ ≤ T (J H u α) e v / α := by
  refine ⟨add_le_add_right (mul_le_mul_of_nonneg_left
    (planeQuad_min ((one_le_div hm).mpr hmM) _) hm.le) _, ?_⟩
  have ht : T (J H u α) e v / α = ⟪v, H v⟫ + ⟪Q u e, H e⟫ := by
    simp only [T, J, Q, real_inner_smul_right, inner_sub_right, inner_sub_left,
      real_inner_smul_left, hv, real_inner_comm u (H e)]
    field_simp
    ring
  rw [ht]
  have hid : m * planeQuad (M / m) ‖Q u e‖ =
      m + ((M + m) / 2 * ‖Q u e‖^2 - (M - m) / 2 * ‖Q u e‖) := by
    unfold planeQuad
    field_simp
    ring
  rw [hid]
  linarith only [midpoint_bound h hu he]

theorem skew_remainder (h : Bounds H m M) (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (hvu : ⟪v, u⟫ = 0) :
    ⟪u, H v⟫^2 ≤ (M - m) * (⟪v, H v⟫ - m) := by
  have hs : ⟪v, H u⟫ = ⟪u, H v⟫ := (real_inner_comm (H u) v).trans (h.symm u v)
  have hhi := h.hi u
  rw [real_inner_self_eq_norm_sq, hu, one_pow, mul_one] at hhi
  have hpoly (x : ℝ) :
      0 ≤ (M - m) * (x * x) + (2 * ⟪u, H v⟫) * x + (⟪v, H v⟫ - m) := by
    have hlo := h.lo (x • u + v)
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm v u, hvu, hs, real_inner_self_eq_norm_sq u,
      real_inner_self_eq_norm_sq v, hu, hv]
      at hlo
    linarith only [hlo, mul_le_mul_of_nonneg_left hhi (sq_nonneg x)]
  have hd := discrim_le_zero hpoly
  unfold discrim at hd
  linarith only [hd]

theorem skew_bound (h : Bounds H m M) (hu : ‖u‖ = 1) (he : ‖e‖ = 1)
    (hv : ‖v‖ = 1) (hvu : ⟪v, u⟫ = 0) (α : ℝ) :
    W (J H u α) e v ^ 2 = α^2 * ⟪e, u⟫^2 * ⟪u, H v⟫^2 ∧
    W (J H u α) e v ^ 2 ≤ α^2 * (M - m) * (⟪v, H v⟫ - m) := by
  have hs : ⟪v, H e⟫ = ⟪e, H v⟫ := (real_inner_comm (H e) v).trans (h.symm e v)
  have hw : W (J H u α) e v = -α * ⟪e, u⟫ * ⟪u, H v⟫ := by
    simp only [W, J, Q, real_inner_smul_right, inner_sub_right, hvu, hs, real_inner_comm u (H v)]
    ring
  have hsq : ⟪e, u⟫^2 ≤ 1 := by
    have hh := (projection_sq hu e).2
    rw [he] at hh
    linarith only [hh, sq_nonneg ‖Q u e‖]
  rw [hw, mul_pow, mul_pow, neg_sq]
  refine ⟨rfl, ?_⟩
  rw [mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg α)
  exact (mul_le_of_le_one_left (sq_nonneg _) hsq).trans (skew_remainder h hu hv hvu)

/-- Only the retained trace term is needed once the extra margin is nonnegative. -/
theorem retained_skew_trace {r t w L : ℝ} (hm : 0 < m) (hmM : m ≤ M) (hL : M ≤ L)
    (ha : 0 < α) (ha1 : α ≤ 1) (hr : 0 ≤ r) (ht : r ≤ t / α)
    (hw : w^2 ≤ α^2 * (M - m) * r) : w^2 ≤ L * t := by
  have hrt : r * α ≤ t := (le_div_iff₀ ha).mp ht
  have hc : α * (M - m) ≤ L :=
    (mul_le_of_le_one_left (sub_nonneg.mpr hmM) ha1).trans (by linarith)
  calc
    w^2 ≤ α^2 * (M - m) * r := hw
    _ = α * (M - m) * (r * α) := by ring
    _ ≤ L * t := mul_le_mul hc hrt (mul_nonneg hr ha.le) (hm.le.trans (hmM.trans hL))

theorem scalar_skew_trace {r t w L : ℝ} (hm : 0 < m) (hmM : m ≤ M) (hL : M ≤ L)
    (ha : 0 < α) (ha1 : α ≤ 1) (hk : M / m ≤ K)
    (hr : 0 ≤ r) (ht : r + m * Delta (M / m) ≤ t / α)
    (hw : w^2 ≤ α^2 * (M - m) * r) : w^2 ≤ L * t := by
  have hd := (delta_nonneg_iff ((one_le_div hm).mpr hmM)).mpr hk
  exact retained_skew_trace hm hmM hL ha ha1 hr
    ((le_add_of_nonneg_right (mul_nonneg hm.le hd)).trans ht) hw

theorem whole_plane {L : ℝ} (h : Bounds H m M) (hm : 0 < m) (hmM : m ≤ M)
    (hL : M ≤ L) (ha : 0 < α) (ha1 : α ≤ 1) (hu : ‖u‖ = 1) (he : ‖e‖ = 1)
    (hv : ‖v‖ = 1) (hvu : ⟪v, u⟫ = 0) (hz : Q u e = 0) :
    0 < T (J H u α) e v ∧ W (J H u α) e v ^ 2 ≤ L * T (J H u α) e v := by
  have hr := h.lo v
  rw [real_inner_self_eq_norm_sq, hv, one_pow, mul_one] at hr
  have ht := (trace_bound h hm hmM hu he hvu ha).2
  simp [hz, planeQuad] at ht
  have hpos := (lt_div_iff₀ ha).mp ((hm.trans_le hr).trans_le ht)
  rw [zero_mul] at hpos
  exact ⟨hpos,
    retained_skew_trace hm hmM hL ha ha1 (sub_nonneg.mpr hr) (by linarith)
      (skew_bound h hu he hv hvu α).2⟩

theorem clipped_skew_trace {L : ℝ} (h : Bounds H m M) (hm : 0 < m)
    (hmM : m ≤ M) (hL : M ≤ L) (hk : M / m ≤ K) (ha : 0 < α) (ha1 : α ≤ 1)
    (hu : ‖u‖ = 1) (he : ‖e‖ = 1) (hv : ‖v‖ = 1) (hvu : ⟪v, u⟫ = 0) :
    W (J H u α) e v ^ 2 ≤ L * T (J H u α) e v := by
  have hr := h.lo v
  rw [real_inner_self_eq_norm_sq, hv, one_pow, mul_one] at hr
  have ht := trace_bound h hm hmM hu he hvu ha
  exact scalar_skew_trace hm hmM hL ha ha1 hk (sub_nonneg.mpr hr) (ht.1.trans ht.2)
    (skew_bound h hu he hv hvu α).2

theorem unclipped_skew_trace {L : ℝ} (h : Bounds H m M) (hm : 0 ≤ m) (hL : 0 ≤ L)
    (e v : E) : W H e v ^ 2 ≤ L * T H e v := by
  have hs : ⟪v, H e⟫ = ⟪e, H v⟫ := (real_inner_comm (H e) v).trans (h.symm e v)
  have hn (x : E) : 0 ≤ ⟪x, H x⟫ :=
    (mul_nonneg hm (real_inner_self_nonneg)).trans (h.lo x)
  simp only [W, hs, sub_self, zero_pow (by decide : 2 ≠ 0), T]
  exact mul_nonneg hL (add_nonneg (hn _) (hn _))

theorem weighted_skew_trace {ι : Type*} [Fintype ι] {L : ℝ} (p w t : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hw : ∀ i, w i ^ 2 ≤ L * t i) :
    (∑ i, p i * w i)^2 ≤ L * ∑ i, p i * t i := by
  let b := ∑ i, p i * w i
  have h : ∑ i, (2 * b * (p i * w i)) ≤ ∑ i, (L * (p i * t i) + b^2 * p i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hi : 2 * b * w i ≤ L * t i + b^2 := by linarith only [sq_nonneg (w i - b), hw i]
    linarith only [mul_le_mul_of_nonneg_left hi (hp i)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hs] at h
  change 2 * b * b ≤ L * (∑ i, p i * t i) + b^2 * 1 at h
  change b^2 ≤ _
  linarith only [h]

end Clipping
