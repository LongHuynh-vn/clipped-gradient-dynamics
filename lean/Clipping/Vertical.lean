module

public import Clipping.Frames
public import Mathlib.Analysis.Normed.Module.Normalize

@[expose] public section
noncomputable section
namespace Clipping
open Matrix WithLp NormedSpace
open scoped Matrix.Norms.L2Operator

def proj (v : V ℝ) : Mat := vecMulVec v.ofLp v.ofLp
def vertical (η : ℝ) (v : V ℝ) : ℝ := ((1 - proj v) * H η) 2 2

theorem outer_norm (u v : V ℝ) : ‖vecMulVec u.ofLp v.ofLp‖ ≤ ‖u‖ * ‖v‖ := by
  refine (l2_opNorm_le_frobenius_norm _).trans_eq ?_
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sqrt_eq_iff_eq_sq (by positivity)
    (by positivity), mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Finset.sum_mul]
  simp only [vecMulVec_apply, norm_mul, Real.rpow_two, mul_pow, Finset.mul_sum]

theorem proj_distance {u v : V ℝ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖proj v - proj u‖ ≤ 2 * ‖v - u‖ := by
  have he : proj v - proj u = vecMulVec (v - u).ofLp v.ofLp +
      vecMulVec u.ofLp (v - u).ofLp := by
    rw [WithLp.ofLp_sub, sub_vecMulVec, vecMulVec_sub, sub_add_sub_cancel]
    rfl
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (outer_norm (v - u) v) (outer_norm u (v - u))).trans_eq ?_)
  rw [hu, hv]
  ring

theorem normalize_distance {u g : V ℝ} (hu : ‖u‖ = 1) (hg : g ≠ 0) :
    ‖normalize g - u‖ ≤ 2 * ‖g - u‖ := by
  have he : g - normalize g = (‖g‖ - 1) • normalize g := by
    rw [sub_smul, one_smul, norm_smul_normalize]
  have hh : ‖normalize g - g‖ ≤ ‖g - u‖ := by
    rw [norm_sub_rev, he, norm_smul, norm_normalize hg, mul_one, Real.norm_eq_abs]
    simpa [hu] using abs_norm_sub_norm_le g u
  have h := norm_add_le (normalize g - g) (g - u)
  rw [sub_add_sub_cancel] at h
  linarith

theorem real_normalization {η : ℝ} (hη : 0 ≤ η) (hc : η ≤ cap)
    (x : V ℝ) (hx : ‖x‖ ≤ η) :
    let g := gradient η seed x
    let v := normalize g
    ‖g - seed‖ ≤ 11 * η ∧ 1 / 2 < ‖g‖ ∧ ‖v - seed‖ ≤ 22 * η ∧
    ‖proj v - proj seed‖ ≤ 44 * η := by
  intro g v
  have hz : ‖η‖ ≤ 1 / 48 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hη]
    unfold cap at hc
    linarith
  have hg : ‖g - seed‖ ≤ 11 * η :=
    (gradient_deviation hz seed x).trans (mul_le_mul_of_nonneg_left hx (by norm_num))
  have hs : 1 / 2 < ‖g‖ := by
    have hh := norm_sub_norm_le seed g
    rw [norm_sub_rev, unit_seed.1] at hh
    linarith only [hg, hh, (vertical_margins hc).2]
  have hn := norm_pos_iff.mp (show 0 < ‖g‖ by linarith)
  have hv : ‖v - seed‖ ≤ 22 * η := by linarith only [normalize_distance unit_seed.1 hn, hg]
  refine ⟨hg, hs, hv, ?_⟩
  linarith only [hv, proj_distance unit_seed.1 (norm_normalize hn)]

theorem vertical_contraction {η : ℝ} (hη : 0 ≤ η) (hc : η ≤ cap)
    (x : V ℝ) (hx : ‖x‖ ≤ η) :
    let g := gradient η seed x
    let v := normalize g
    0 < a^2 - (44 * 11 + 2) * η ∧ a^2 - (44 * 11 + 2) * η ≤ vertical η v ∧
    -vertical η v / ‖g‖ < 0 := by
  intro g v
  obtain ⟨_, hs, _, hp⟩ := real_normalization hη hc x hx
  have hz : ‖η‖ ≤ 1 / 48 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hη]
    unfold cap at hc
    linarith
  have hH : ‖H η‖ < 11 := by rw [← real_extension]; exact operator_bound η hz
  have he : seedJ η - (1 - proj v) * H η = (proj v - proj seed) * H η := by
    change (1 - proj seed) * H η - (1 - proj v) * H η = _
    rw [← Matrix.sub_mul, sub_sub_sub_cancel_left]
  have hb : a^2 - vertical η v ≤ 44 * η * 11 := by
    have he22 : seedJ η 2 2 = a^2 := by rw [seed_jacobian]; rfl
    rw [← he22, vertical, ← Matrix.sub_apply, he]
    refine le_trans (le_abs_self _) ?_
    rw [← Real.norm_eq_abs]
    exact (norm_apply_le_l2_opNorm _ _ _).trans
      ((l2_opNorm_mul _ _).trans (mul_le_mul hp hH.le (norm_nonneg _) (by positivity)))
  have ht := (vertical_margins hc).1
  have hl : a^2 - (44 * 11 + 2) * η ≤ vertical η v := by linarith only [hη, hb]
  exact ⟨ht, hl, div_neg_of_neg_of_pos (neg_neg_of_pos (ht.trans_le hl)) (by linarith only [hs])⟩

end Clipping
