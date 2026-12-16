module

public import Clipping.Equivariance
public import Clipping.Vertical
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section
noncomputable section
namespace Clipping
open Matrix WithLp

theorem horizontal_field (φ : ℝ → ℝ) (η : ℝ) (x : Coord) (hx : x 2 = 0) :
    descent φ η x 2 = 0 := by
  have hf (w : Coord) : frame (0, 1) *ᵥ w = ![w 0, w 1, -w 2] := by
    funext i
    fin_cases i <;> simp [frame, U, mulVec] <;> rfl
  have he : frame (0, 1) *ᵥ x = x := by
    rw [hf]
    funext i
    fin_cases i <;> simp [hx]
  have h := descent_equivariant φ η (0, 1) x
  rw [he, hf] at h
  have h2 := congrFun h 2
  change descent φ η x 2 = -descent φ η x 2 at h2
  linarith

theorem odd_field (φ : ℝ → ℝ) (η : ℝ) (x : Coord) :
    descent φ η (-x) = -descent φ η x := by
  have hf : frame (2, 1) = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [frame, U, Matrix.one_apply]
  simpa only [hf, neg_mulVec, one_mulVec] using descent_equivariant φ η (2, 1) x

theorem field_zero (φ : ℝ → ℝ) (η : ℝ) : descent φ η 0 = 0 := by
  have h := odd_field φ η 0
  rw [neg_zero] at h
  funext i
  have hi := congrFun h i
  change descent φ η 0 i = -descent φ η 0 i at hi
  change descent φ η 0 i = 0
  linarith

theorem all_saturated {η : ℝ} (hη : 0 ≤ η) (hc : η ≤ cap)
    (x : Coord) (hx : length3 x ≤ η) (p : Frame) :
    1 / 2 < length3 (sampleGrad η p x) := by
  have ho : frame p * (frame p)ᵀ = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp (frame_orthogonal p.1 p.2)
  let y : V ℝ := toLp 2 ((frame p)ᵀ *ᵥ x)
  have hy : ‖y‖ ≤ η := by
    change length3 ((frame p)ᵀ *ᵥ x) ≤ η
    rw [← frame_length p, mulVec_mulVec, ho, one_mulVec]
    exact hx
  have hs := (real_normalization hη hc y hy).2.1
  rw [gradient, real_extension] at hs
  rw [sampleGrad, frame_length, length3, toLp_add]
  exact hs

theorem saturated_rescaling {η : ℝ} (hη : 0 ≤ η) (hc : η ≤ cap)
    (x : Coord) (hx : length3 x ≤ η) :
    (2 : ℝ) • clippedField (1 / 2) η x = unitField η x := by
  unfold clippedField unitField descent
  rw [smul_comm (2 : ℝ), Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  dsimp only
  rw [max_eq_right (all_saturated hη hc x hx p).le, smul_smul,
    ← mul_div_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_div]

theorem return_fixed_point (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc (1 / 5) 1))
    (hm : Set.MapsTo f (Set.Icc (1 / 5) 1) (Set.Icc (1 / 5) 1)) :
    ∃ s ∈ Set.Icc (1 / 5 : ℝ) 1, f s = s := by
  have hab : (1 / 5 : ℝ) ≤ 1 := by norm_num
  have h := intermediate_value_Icc' hab (hf.sub continuousOn_id)
  have hz : (0 : ℝ) ∈ Set.Icc (f 1 - 1) (f (1 / 5) - 1 / 5) :=
    ⟨sub_nonpos.mpr (hm (Set.right_mem_Icc.mpr hab)).2,
     sub_nonneg.mpr (hm (Set.left_mem_Icc.mpr hab)).1⟩
  obtain ⟨s, hs, he⟩ := h hz
  exact ⟨s, hs, sub_eq_zero.mp he⟩

theorem log_drift_derivative {η t dP dQ : ℝ} {P Q : ℝ → ℝ} (hη : 0 < η)
    (hp : HasDerivAt P dP t) (hq : HasDerivAt Q dQ t) (hpos : 0 < Q t)
    (hs : dP * Q t - P t * dQ < 0) :
    deriv (fun l => η * P l / Q l) t < 0 := by
  rw [((hp.const_mul η).fun_div hq hpos.ne').deriv]
  exact div_neg_of_neg_of_pos (by linarith only [mul_neg_of_pos_of_neg hη hs]) (by positivity)

theorem multiplier_range (d : ℝ → ℝ) (hc : ContinuousOn d (Set.Icc 0 (2 * Real.pi)))
    (hn : ∀ t ∈ Set.Icc 0 (2 * Real.pi), d t < 0) :
    Real.exp (∫ t in (0 : ℝ)..(2 * Real.pi), d t) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hp : 0 < 2 * Real.pi := by positivity
  have hh := intervalIntegral.integral_pos (f := fun t => -d t) hp hc.neg
    (fun t ht => (neg_pos.mpr (hn t ⟨ht.1.le, ht.2⟩)).le)
    ⟨0, ⟨le_rfl, hp.le⟩, neg_pos.mpr (hn 0 ⟨le_rfl, hp.le⟩)⟩
  rw [intervalIntegral.integral_neg, neg_pos] at hh
  exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr hh⟩

end Clipping
