module

public import Clipping.Margins
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

@[expose] public section
noncomputable section
namespace Clipping
open Matrix Polynomial
open scoped Matrix.Norms.L2Operator

variable {𝕜 : Type*} [RCLike 𝕜]

def shear (𝕜 : Type*) [RCLike 𝕜] : Matrix (Fin 3) (Fin 3) 𝕜 :=
  !![0, 1, 0; 1, 0, 0; 0, 0, 0]

def extensionH (z : 𝕜) : Matrix (Fin 3) (Fin 3) 𝕜 :=
  (H 0).map (algebraMap ℝ 𝕜) + z • shear 𝕜 - diagonal ![0, z^2, 0]

theorem real_extension (η : ℝ) : extensionH η = H η := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [extensionH, H, shear, diagonal]

theorem perturbation_norm (z : 𝕜) :
    ‖extensionH z - (H 0).map (algebraMap ℝ 𝕜)‖ ≤ ‖z‖ + ‖z‖^2 := by
  have hsh : (shear 𝕜)ᴴ * shear 𝕜 = diagonal ![1, 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [shear, Matrix.mul_apply, Fin.sum_univ_three, diagonal]
  have hs : ‖shear 𝕜‖ ≤ 1 := by
    have hh : ‖shear 𝕜‖ * ‖shear 𝕜‖ ≤ 1 := by
      rw [← l2_opNorm_conjTranspose_mul_self, hsh, l2_opNorm_diagonal,
        pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      fin_cases i <;> simp
    nlinarith
  have hd : ‖diagonal ![0, z^2, 0]‖ ≤ ‖z‖^2 := by
    rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (sq_nonneg _)]
    intro i
    fin_cases i <;> simp [norm_pow]
  unfold extensionH
  rw [sub_right_comm, add_sub_cancel_left]
  refine (norm_sub_le _ _).trans (add_le_add ?_ hd)
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) hs

theorem base_norm (𝕜 : Type*) [RCLike 𝕜] : ‖(H 0).map (algebraMap ℝ 𝕜)‖ ≤ K := by
  have h := (hermitian_H 0).map (algebraMap ℝ 𝕜) (by intro x; simp [RCLike.algebraMap_eq_ofReal])
  have hk : 1 ≤ K := by unfold K; linarith [sqrt_two_bounds.1]
  rw [h.spectral_theorem, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal,
    pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ K)]
  intro i
  have hr : (RCLike.ofReal ∘ h.eigenvalues) i ∈
      ((H 0).map (algebraMap ℝ 𝕜)).charpoly.roots := by
    rw [h.roots_charpoly_eq_eigenvalues]
    exact Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
  have he := (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp hr
  rw [Matrix.charpoly_map, charpoly_zero, Polynomial.IsRoot.def] at he
  simp [RCLike.algebraMap_eq_ofReal] at he
  rcases he with hi | hi
  · rw [Function.comp_apply, sub_eq_zero.mp hi, norm_one]
    exact hk
  · rw [Function.comp_apply, sub_eq_zero.mp hi, RCLike.norm_ofReal,
      abs_of_nonneg (show 0 ≤ K by linarith)]

theorem operator_bound (z : 𝕜) (hz : ‖z‖ ≤ 1 / 48) : ‖extensionH z‖ < 11 := by
  have hr := norm_sub_norm_le (extensionH z) ((H 0).map (algebraMap ℝ 𝕜))
  have hs := pow_le_pow_left₀ (norm_nonneg z) hz 2
  linarith only [hr, perturbation_norm z, base_norm 𝕜, hs, hz, complex_radius.1]

open WithLp

abbrev V (𝕜 : Type*) [RCLike 𝕜] := EuclideanSpace 𝕜 (Fin 3)

def gradient (z : 𝕜) (u x : V 𝕜) : V 𝕜 := u + toLp 2 (extensionH z *ᵥ x.ofLp)

theorem gradient_deviation {z : 𝕜} (hz : ‖z‖ ≤ 1 / 48) (u x : V 𝕜) :
    ‖gradient z u x - u‖ ≤ 11 * ‖x‖ := by
  rw [gradient, add_sub_cancel_left]
  exact (l2_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_right (operator_bound z hz).le
    (norm_nonneg _))

theorem complex_deviation {z : ℂ} (hz : ‖z‖ ≤ 1 / 48) (u x : V ℂ)
    (hx : ‖x‖ ≤ ‖z‖ * (6 / 5)) : ‖gradient z u x - u‖ ≤ 11 / 40 := by
  linarith only [gradient_deviation hz u x, hz, hx]

theorem bilinear_bound (x y : V ℂ) : ‖x.ofLp ⬝ᵥ y.ofLp‖ ≤ ‖x‖ * ‖y‖ := by
  have hn : ‖(toLp 2 (star y.ofLp) : V ℂ)‖ = ‖y‖ := by
    simp [EuclideanSpace.norm_eq]
  have hi := norm_inner_le_norm (𝕜 := ℂ) (toLp 2 (star y.ofLp) : V ℂ) x
  rw [EuclideanSpace.inner_eq_star_dotProduct, ofLp_toLp, star_star, hn, mul_comm] at hi
  exact hi

theorem complex_normalization {u g : V ℂ} (hu : ‖u‖ = 1) (hu' : u.ofLp ⬝ᵥ u.ofLp = 1)
    (hg : ‖g - u‖ ≤ 11 / 40) {r : ℂ} (hr : r^2 = g.ofLp ⬝ᵥ g.ofLp) :
    ‖g.ofLp ⬝ᵥ g.ofLp - 1‖ ≤ 2 * (11 / 40) + (11 / 40)^2 ∧
    0 < ‖r‖ ∧ ‖g‖ / ‖r‖ ≤ (1 + 11 / 40) / Real.sqrt (1 - 2 * (11 / 40) - (11 / 40)^2) ∧
    ‖g‖ / ‖r‖ < 3 := by
  have hgn : ‖g‖ ≤ 1 + 11 / 40 := by linarith [norm_sub_norm_le g u]
  have he : g.ofLp ⬝ᵥ g.ofLp - 1 =
      (g - u).ofLp ⬝ᵥ g.ofLp + u.ofLp ⬝ᵥ (g - u).ofLp := by
    rw [WithLp.ofLp_sub, sub_dotProduct, dotProduct_sub, hu']
    ring
  have hb : ‖g.ofLp ⬝ᵥ g.ofLp - 1‖ ≤ 2 * (11 / 40) + (11 / 40)^2 := by
    rw [he]
    refine (norm_add_le _ _).trans ?_
    have h1 := (bilinear_bound (g - u) g).trans (mul_le_mul hg hgn (norm_nonneg _) (by norm_num))
    have h2 := bilinear_bound u (g - u)
    rw [hu] at h2
    linarith only [h1, h2, hg]
  have hd : 1 - 2 * (11 / 40) - (11 / 40)^2 ≤ ‖r‖^2 := by
    have hh := norm_sub_norm_le (1 : ℂ) (g.ofLp ⬝ᵥ g.ofLp)
    rw [norm_one, norm_sub_rev] at hh
    rw [← norm_pow, hr]
    linarith
  have hs : Real.sqrt (1 - 2 * (11 / 40) - (11 / 40)^2) ≤ ‖r‖ :=
    Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hd⟩
  have hp : 0 < Real.sqrt (1 - 2 * (11 / 40) - (11 / 40)^2) :=
    Real.sqrt_pos.mpr (by norm_num)
  have hratio := div_le_div₀ (by norm_num) hgn hp hs
  exact ⟨hb, hp.trans_le hs, hratio, hratio.trans_lt complex_radius.2.2.2⟩

end Clipping
