module

public import Clipping.Threshold
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace Clipping
open Polynomial

def a : ℝ := Real.sqrt (2 + 2 * Real.sqrt 2)
def D : ℝ := a^2 + 1
def cap : ℝ := 1 / 10^10
def etaFor (B : ℝ) : ℝ := min cap ((B - K) / 16)

theorem a_sq : a^2 = 2 + 2 * Real.sqrt 2 := Real.sq_sqrt (by positivity)

def H (η : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![a^2 - 1, η, 2 * a; η, 1 - η^2, 0; 2 * a, 0, a^2 + 3]

theorem hermitian_H (η : ℝ) : (H η).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [H]

def eig (η : ℝ) : Fin 3 → ℝ := (hermitian_H η).eigenvalues
def topEig (η : ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty (eig η)
def botEig (η : ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty (eig η)
def kappa (η : ℝ) : ℝ := topEig η / botEig η

theorem charpoly_eval (η z : ℝ) :
    (H η).charpoly.eval z =
      (z - 1) * (z - K) * (z - 1 + η^2) - η^2 * (z - (a^2 + 3)) := by
  have block : (z - (a^2 - 1)) * (z - (a^2 + 3)) - 4 * a^2 = (z - 1) * (z - K) := by
    rw [a_sq]
    unfold K
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← block, Matrix.eval_charpoly, Matrix.det_fin_three]
  simp [Matrix.scalar_apply, Matrix.diagonal, H]
  ring

theorem charpoly_zero : (H 0).charpoly = (X - C 1)^2 * (X - C K) := by
  apply Polynomial.funext
  intro z
  rw [charpoly_eval]
  simp
  ring

theorem eigenvalues_zero :
    Multiset.map (eig 0) Finset.univ.val = {1, 1, K} := by
  have hr := (hermitian_H 0).roots_charpoly_eq_eigenvalues
  rw [RCLike.ofReal_real_eq_id, Function.id_comp] at hr
  unfold eig
  rw [← hr, charpoly_zero, pow_two]
  have h1 := X_sub_C_ne_zero (1 : ℝ)
  rw [roots_mul (mul_ne_zero (mul_ne_zero h1 h1) (X_sub_C_ne_zero K)),
    roots_mul (mul_ne_zero h1 h1), roots_X_sub_C, roots_X_sub_C]
  simp

theorem spectral_product (η z : ℝ) :
    (H η).charpoly.eval z = (z - eig η 0) * (z - eig η 1) * (z - eig η 2) := by
  rw [(hermitian_H η).charpoly_eq, Fin.prod_univ_three]
  simp [eig, RCLike.ofReal_real_eq_id]

/-- At the two test points the cubic has strictly opposite signs. -/
theorem extreme_inner {η : ℝ} (hη : 0 < η) :
    K < topEig η ∧ botEig η < 1 - η^2 := by
  have hk : a^2 + 3 < K := by rw [a_sq]; unfold K; linarith [sqrt_two_bounds.1]
  constructor
  · have hs : (H η).charpoly.eval K < 0 := by
      rw [charpoly_eval, sub_self, mul_zero, zero_mul, zero_sub]
      exact neg_neg_of_pos (mul_pos (sq_pos_of_pos hη) (sub_pos.mpr hk))
    by_contra! h
    have hn (i : Fin 3) : 0 ≤ K - eig η i :=
      sub_nonneg.mpr ((Finset.le_sup' (eig η) (Finset.mem_univ i)).trans h)
    rw [spectral_product] at hs
    exact hs.not_ge (mul_nonneg (mul_nonneg (hn 0) (hn 1)) (hn 2))
  · have hs : 0 < (H η).charpoly.eval (1 - η^2) := by
      rw [charpoly_eval, show 1 - η^2 - 1 + η^2 = 0 by ring, mul_zero, zero_sub]
      exact neg_pos.mpr (mul_neg_of_pos_of_neg (sq_pos_of_pos hη)
        (by nlinarith [sq_nonneg a]))
    by_contra! h
    have hn (i : Fin 3) : 1 - η^2 - eig η i ≤ 0 :=
      sub_nonpos.mpr (h.trans (Finset.inf'_le (eig η) (Finset.mem_univ i)))
    rw [spectral_product] at hs
    exact hs.not_ge (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg_of_nonpos_of_nonpos (hn 0) (hn 1)) (hn 2))

theorem eigenvalue_bounds {η : ℝ} (hη : 0 ≤ η) (i : Fin 3) :
    1 - η - η^2 ≤ eig η i ∧ eig η i ≤ K + η + η^2 := by
  let z := eig η i
  have hr : (H η).charpoly.eval z = 0 := by
    rw [spectral_product]
    unfold z
    fin_cases i <;> simp
  rw [charpoly_eval] at hr
  have hk : a^2 + 3 < K := by rw [a_sq]; unfold K; linarith [sqrt_two_bounds.1]
  change 1 - η - η^2 ≤ z ∧ z ≤ K + η + η^2
  constructor
  · by_contra! hz
    have hh : η^2 < (1 - z) * (1 - z - η^2) := by
      rw [pow_two η] at hz ⊢
      exact mul_lt_mul_of_nonneg (by nlinarith) (by linarith) hη hη
    have hl := mul_lt_mul_of_pos_right hh (show 0 < K - z by nlinarith [sq_nonneg a])
    have hu := mul_le_mul_of_nonneg_left (show a^2 + 3 - z ≤ K - z by linarith) (sq_nonneg η)
    linarith only [hr, hl, hu]
  · by_contra! hz
    have hh : η^2 < (z - K) * (z - 1 + η^2) := by
      rw [pow_two η] at hz ⊢
      exact mul_lt_mul_of_nonneg (by nlinarith) (by nlinarith [sq_nonneg a]) hη hη
    have hl := mul_lt_mul_of_pos_left hh (show 0 < z - 1 by nlinarith [sq_nonneg a])
    have hu := mul_le_mul_of_nonneg_left (show z - (a^2 + 3) ≤ z - 1 by nlinarith) (sq_nonneg η)
    linarith only [hr, hl, hu]

theorem extreme_outer {η : ℝ} (hη : 0 ≤ η) :
    1 - η - η^2 ≤ botEig η ∧ topEig η ≤ K + η + η^2 :=
  ⟨Finset.le_inf' _ _ (fun i _ => (eigenvalue_bounds hη i).1),
   Finset.sup'_le _ _ (fun i _ => (eigenvalue_bounds hη i).2)⟩

theorem positive_H {η : ℝ} (hη : 0 ≤ η) (hd : 0 < 1 - η - η^2) : (H η).PosDef :=
  (hermitian_H η).posDef_iff_eigenvalues_pos.mpr fun i => hd.trans_le (eigenvalue_bounds hη i).1

theorem kappa_bounds {η : ℝ} (hη : 0 < η) (hd : 0 < 1 - η - η^2) :
    K < kappa η ∧ kappa η ≤ (K + η + η^2) / (1 - η - η^2) := by
  obtain ⟨hb, ht⟩ := extreme_outer hη.le
  obtain ⟨ht', hb'⟩ := extreme_inner hη
  have hk : 0 < K := by unfold K; positivity
  unfold kappa
  constructor
  · rw [lt_div_iff₀ (hd.trans_le hb)]
    exact (mul_lt_of_lt_one_right hk (by nlinarith only [hb', sq_nonneg η])).trans ht'
  · exact div_le_div₀ (by positivity) ht hd hb

theorem budget_margin {η : ℝ} (hη : 0 < η) (hc : η ≤ cap) :
    0 < 1 - η - η^2 ∧ (K + 1) * (1 + η) < 12 * (1 - η - η^2) := by
  have heta : η ≤ 1 / 10000000000 := by norm_num [cap] at hc ⊢; exact hc
  have hs : η^2 ≤ η := by nlinarith
  have hk : K + 1 < 11.66 := by unfold K; linarith [sqrt_two_bounds.2]
  constructor
  · linarith
  · linarith only [mul_lt_mul_of_pos_right hk (show 0 < 1 + η by linarith), hs, heta]

theorem kappa_gap {η : ℝ} (hη : 0 < η) (hc : η ≤ cap) : kappa η - K < 12 * η := by
  obtain ⟨hd, hm⟩ := budget_margin hη hc
  rw [sub_lt_iff_lt_add]
  refine (kappa_bounds hη hd).2.trans_lt ((div_lt_iff₀ hd).mpr ?_)
  linarith only [mul_lt_mul_of_pos_right hm hη]

theorem condition_budget {B : ℝ} (hB : K < B) :
    0 < etaFor B ∧ etaFor B ≤ cap ∧ (H (etaFor B)).PosDef ∧
    K < kappa (etaFor B) ∧ kappa (etaFor B) < B := by
  have hp : 0 < etaFor B :=
    lt_min (by unfold cap; positivity) (div_pos (sub_pos.mpr hB) (by norm_num))
  have hc : etaFor B ≤ cap := min_le_left _ _
  have hd := (budget_margin hp hc).1
  refine ⟨hp, hc, positive_H hp.le hd, (kappa_bounds hp hd).1, ?_⟩
  have hs : etaFor B ≤ (B - K) / 16 := min_le_right _ _
  linarith only [kappa_gap hp hc, hp, hs]

end Clipping
