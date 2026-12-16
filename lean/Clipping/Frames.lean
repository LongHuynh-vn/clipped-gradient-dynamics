module

public import Clipping.Operator

@[expose] public section
noncomputable section
namespace Clipping
open Matrix WithLp

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

def seed : V ℝ := toLp 2 ![a / Real.sqrt D, 0, 1 / Real.sqrt D]

def R : Mat := !![0, -1, 0; 1, 0, 0; 0, 0, 1]
def S : Mat := diagonal ![1, 1, -1]

def U (j : Fin 4) (k : Fin 2) : Mat :=
  let c := ![1, 0, -1, 0] j
  let s := ![0, 1, 0, -1] j
  let d := ![1, -1] k
  !![c, -s, 0; s, c, 0; 0, 0, d]

def meanConj (M : Mat) : Mat :=
  (1 / 8 : ℝ) • ∑ j, ∑ k, U j k * M * (U j k)ᵀ

def seedJ (η : ℝ) : Mat := (1 - vecMulVec seed.ofLp seed.ofLp) * H η

theorem unit_seed : ‖seed‖ = 1 ∧ 1 / Real.sqrt D = Real.sqrt 2 - 1 := by
  have hd : 0 < D := by unfold D; positivity
  have hs : Real.sqrt D = 1 + Real.sqrt 2 := by
    refine (Real.sqrt_eq_iff_eq_sq hd.le (by positivity)).mpr ?_
    unfold D
    rw [a_sq]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  constructor
  · rw [EuclideanSpace.norm_eq]
    simp [seed, Fin.sum_univ_three, sq_abs, div_pow, Real.sq_sqrt hd.le]
    have h : a^2 / D + 1 / D = 1 := by rw [← add_div]; exact div_self hd.ne'
    simpa using h
  · rw [hs]
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem frame_power (j : Fin 4) (k : Fin 2) : U j k = R^j.val * S^k.val := by
  fin_cases j <;> fin_cases k <;> ext i l <;> fin_cases i <;> fin_cases l <;>
    norm_num [U, R, S, pow_succ, Matrix.mul_apply, Fin.sum_univ_three, diagonal, Matrix.one_apply]

theorem frame_orthogonal (j : Fin 4) (k : Fin 2) : (U j k)ᵀ * U j k = 1 := by
  ext i l
  fin_cases j <;> fin_cases k <;> fin_cases i <;> fin_cases l <;>
    norm_num [U, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]

theorem frame_spectrum (η : ℝ) (j : Fin 4) (k : Fin 2) :
    (U j k * H η * (U j k)ᵀ).charpoly = (H η).charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, frame_orthogonal, Matrix.one_mul]

theorem cancellation : (∑ j, ∑ k, U j k *ᵥ seed.ofLp) = 0 := by
  funext i
  fin_cases i <;>
    simp [Fin.sum_univ_four, Fin.sum_univ_two, U] <;> ring

set_option maxHeartbeats 800000 in
theorem mean_formula (M : Mat) :
    meanConj M =
      !![(M 0 0 + M 1 1) / 2, (M 0 1 - M 1 0) / 2, 0;
         (M 1 0 - M 0 1) / 2, (M 0 0 + M 1 1) / 2, 0;
         0, 0, M 2 2] := by
  ext i l
  simp only [meanConj, Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply, transpose_apply,
    Fin.sum_univ_three]
  fin_cases i <;> fin_cases l <;>
    simp [U, Fin.sum_univ_four, Fin.sum_univ_two] <;> ring

theorem mean_hessian (η : ℝ) :
    meanConj (H η) = diagonal ![(a^2 - η^2) / 2, (a^2 - η^2) / 2, a^2 + 3] := by
  rw [mean_formula]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H, diagonal]

theorem seed_jacobian (η : ℝ) :
    seedJ η = !![-1, η / D, -a; η, 1 - η^2, 0; a, -a * η / D, a^2] := by
  have hd : 0 < D := by unfold D; positivity
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [seedJ, seed, H, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;>
    field_simp <;> simp only [Real.sq_sqrt hd.le] <;> unfold D <;> ring

theorem linearization (η : ℝ) :
    -meanConj (seedJ η) =
      !![η^2 / 2, omega * η, 0; -omega * η, η^2 / 2, 0; 0, 0, -a^2] := by
  rw [mean_formula, seed_jacobian]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [omega, D] <;> field_simp <;> ring

end Clipping
