module

public import Clipping.Frames

@[expose] public section
noncomputable section
namespace Clipping
open Matrix WithLp

abbrev Frame := Fin 4 × Fin 2
abbrev Coord := Fin 3 → ℝ
def frame (p : Frame) : Mat := U p.1 p.2
def length3 (x : Coord) : ℝ := ‖(toLp 2 x : V ℝ)‖

theorem frame_mul (p q : Frame) : frame (p + q) = frame p * frame q := by
  have hr : R^4 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [R, pow_succ, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  have hs : S^2 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [S, pow_two, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, diagonal]
  have hc : Commute S R := by
    change S * R = R * S
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [S, R, Matrix.mul_apply, Fin.sum_univ_three, diagonal]
  have hmod (A : Mat) (d n : ℕ) (ha : A^d = 1) : A^(n % d) = A^n := by
    calc
      _ = A^(n % d + d * (n / d)) := by rw [pow_add, pow_mul, ha, one_pow, mul_one]
      _ = _ := by rw [Nat.mod_add_div]
  simp only [frame, frame_power, Prod.fst_add, Prod.snd_add, Fin.val_add,
    hmod R 4 _ hr, hmod S 2 _ hs, pow_add]
  rw [mul_assoc, ← mul_assoc (R ^ q.1.val), ← (hc.pow_pow p.2.val q.1.val).eq]
  simp only [mul_assoc]

theorem frame_length (p : Frame) (x : Coord) : length3 (frame p *ᵥ x) = length3 x := by
  have hd (v : Coord) : length3 v ^ 2 = v ⬝ᵥ v := by
    rw [length3, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp
  have he : length3 (frame p *ᵥ x) ^ 2 = length3 x ^ 2 := by
    rw [hd, hd, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, frame,
      frame_orthogonal, one_mulVec]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

def sampleGrad (η : ℝ) (p : Frame) (x : Coord) : Coord :=
  frame p *ᵥ (seed.ofLp + H η *ᵥ ((frame p)ᵀ *ᵥ x))

theorem sample_transform (η : ℝ) (p q : Frame) (x : Coord) :
    sampleGrad η (p + q) (frame p *ᵥ x) = frame p *ᵥ sampleGrad η q x := by
  have ho : (frame p)ᵀ * frame p = 1 := frame_orthogonal _ _
  unfold sampleGrad
  rw [frame_mul, transpose_mul, ← mulVec_mulVec, mulVec_mulVec x, Matrix.mul_assoc, ho,
    Matrix.mul_one]

/-- Negative average after scaling each gradient by a function of its Euclidean length. -/
def descent (φ : ℝ → ℝ) (η : ℝ) (x : Coord) : Coord :=
  (-1 / 8 : ℝ) • ∑ p : Frame, φ (length3 (sampleGrad η p x)) • sampleGrad η p x

def clippedField (c η : ℝ) := descent (fun r => c / max c r) η
def unitField (η : ℝ) := descent (fun r => r⁻¹) η

theorem descent_equivariant (φ : ℝ → ℝ) (η : ℝ) (p : Frame) (x : Coord) :
    descent φ η (frame p *ᵥ x) = frame p *ᵥ descent φ η x := by
  unfold descent
  rw [mulVec_smul, mulVec_sum]
  congr 1
  symm
  refine Fintype.sum_equiv (Equiv.addLeft p) _ _ fun q => ?_
  simp only [Equiv.coe_addLeft, sample_transform, frame_length, mulVec_smul]

theorem clipped_equivariant (c η : ℝ) (p : Frame) (x : Coord) :
    clippedField c η (frame p *ᵥ x) = frame p *ᵥ clippedField c η x :=
  descent_equivariant _ _ _ _

theorem unit_equivariant (η : ℝ) (p : Frame) (x : Coord) :
    unitField η (frame p *ᵥ x) = frame p *ᵥ unitField η x :=
  descent_equivariant _ _ _ _

end Clipping
