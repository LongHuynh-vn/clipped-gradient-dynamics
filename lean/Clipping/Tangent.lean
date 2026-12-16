module

public import Clipping.Plane
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
noncomputable section
namespace Clipping
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem rotate_plane (A : E →ₗ[ℝ] E) (e v : E) {c s : ℝ} (h : c^2 + s^2 = 1) :
    T A (c • e + s • v) (c • v - s • e) = T A e v ∧
    W A (c • e + s • v) (c • v - s • e) = W A e v := by
  simp only [T, W, map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  constructor
  · linear_combination (⟪e, A e⟫ + ⟪v, A v⟫) * h
  · linear_combination (⟪e, A v⟫ - ⟪v, A e⟫) * h

theorem reflect_plane (A : E →ₗ[ℝ] E) (e v : E) :
    T A e (-v) = T A e v ∧ W A e (-v) = -W A e v := by
  simp [T, W]
  ring

def gram (e v : E) : ℝ := ⟪e, e⟫ * ⟪v, v⟫ - ⟪e, v⟫ ^ 2

theorem tangent_area {e v : ℝ → E} {t : ℝ} (A : E → E)
    (he : ‖e t‖ = 1) (hv : ‖v t‖ = 1) (ho : ⟪e t, v t⟫ = 0)
    (de : HasDerivAt e (-A (e t)) t) (dv : HasDerivAt v (-A (v t)) t) :
    HasDerivAt (fun r => gram (e r) (v r)) (-2 * T A (e t) (v t)) t ∧
    HasDerivAt (fun r => Real.sqrt (gram (e r) (v r))) (-T A (e t) (v t)) t := by
  have hg : gram (e t) (v t) = 1 := by simp [gram, he, hv, ho]
  have hd : HasDerivAt (fun r => gram (e r) (v r)) (-2 * T A (e t) (v t)) t := by
    refine (((de.inner ℝ de).fun_mul (dv.inner ℝ dv)).fun_sub
      ((de.inner ℝ dv).fun_pow 2)).congr_deriv ?_
    simp [T, he, hv, ho, real_inner_comm (e t) (A (e t)),
      real_inner_comm (v t) (A (v t))]
    ring
  refine ⟨hd, (hd.sqrt (by simp [hg])).congr_deriv ?_⟩
  simp [hg]
  ring

end Clipping
