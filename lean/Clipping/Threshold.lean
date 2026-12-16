module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace Clipping

def K : ℝ := 5 + 4 * Real.sqrt 2

def Delta (k : ℝ) : ℝ := 1 - (k - 1)^2 / (8 * (k + 1))

def planeQuad (k w : ℝ) : ℝ := 1 + (k + 1) / 2 * w^2 - (k - 1) / 2 * w

theorem sqrt_two_bounds : 1.414 < Real.sqrt 2 ∧ Real.sqrt 2 < 1.415 := by
  constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

theorem delta_factor {k : ℝ} (hk : 1 ≤ k) :
    8 * (k + 1) * Delta k = (K - k) * (k - 5 + 4 * Real.sqrt 2) := by
  have hp : 0 < k + 1 := by linarith
  unfold Delta K
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem delta_boundary : Delta K = 0 := by
  have hk : 1 ≤ K := by unfold K; linarith [sqrt_two_bounds.1]
  have h := delta_factor hk
  rw [sub_self, zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by linarith)

theorem delta_pos {k : ℝ} (hk : 1 ≤ k) (h : k < K) : 0 < Delta k := by
  have hpos : 0 < k - 5 + 4 * Real.sqrt 2 := by linarith [sqrt_two_bounds.1]
  have ht := mul_pos (sub_pos.mpr h) hpos
  rw [← delta_factor hk] at ht
  exact pos_of_mul_pos_right ht (by linarith)

theorem delta_nonneg_iff {k : ℝ} (hk : 1 ≤ k) : 0 ≤ Delta k ↔ k ≤ K := by
  constructor
  · intro h
    have ht := mul_nonneg (by linarith : 0 ≤ 8 * (k + 1)) h
    rw [delta_factor hk] at ht
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left ht (by linarith [sqrt_two_bounds.1]))
  · intro h
    rcases h.lt_or_eq with h | rfl
    · exact (delta_pos hk h).le
    · exact delta_boundary.ge

theorem planeQuad_complete {k : ℝ} (hk : 1 ≤ k) (w : ℝ) :
    planeQuad k w = Delta k + (k + 1) / 2 * (w - (k - 1) / (2 * (k + 1)))^2 := by
  have hp : 0 < k + 1 := by linarith
  unfold planeQuad Delta
  field_simp
  ring

theorem planeQuad_min {k : ℝ} (hk : 1 ≤ k) (w : ℝ) : Delta k ≤ planeQuad k w := by
  rw [planeQuad_complete hk]
  exact le_add_of_nonneg_right (mul_nonneg (by linarith) (sq_nonneg _))

theorem endpoint_direction : (K - 1) / (2 * (K + 1)) = Real.sqrt 2 - 1 := by
  unfold K
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

end Clipping
