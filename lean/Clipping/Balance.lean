module

public import Clipping.Threshold
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Tactic.Module

@[expose] public section
noncomputable section
namespace Clipping
open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

def balance (A : Matrix ι ι ℝ) (l : ℝ) : Matrix ι ι ℝ :=
  (5 * l) • (1 : Matrix ι ι ℝ) - (4 : ℝ) • A

omit [Fintype ι] in
theorem balance_hermitian (h : A.IsHermitian) (l : ℝ) : (balance A l).IsHermitian :=
  (isHermitian_one.smul (show IsSelfAdjoint (5 * l) from star_trivial _)).sub
    (h.smul (show IsSelfAdjoint (4 : ℝ) from star_trivial _))

theorem balance_spectrum (A : Matrix ι ι ℝ) (l z : ℝ) :
    z ∈ spectrum ℝ (balance A l) ↔ (5 * l - z) / 4 ∈ spectrum ℝ A := by
  let c : ℝˣ := Units.mk0 (-4) (by norm_num)
  have he : z • (1 : Matrix ι ι ℝ) - balance A l =
      c • (((5 * l - z) / 4) • (1 : Matrix ι ι ℝ) - A) := by
    change _ = (-4 : ℝ) • (((5 * l - z) / 4) • (1 : Matrix ι ι ℝ) - A)
    unfold balance
    module
  rw [spectrum.mem_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, he, isUnit_smul_iff]

theorem balance_margin {m M B l : ℝ} (hm : m ≤ M) (hB : 1 < B)
    (hl : 4 * (B * M - m) / (5 * (B - 1)) < l) :
    0 < 5 * l - 4 * M ∧ (5 * l - 4 * m) / (5 * l - 4 * M) < B := by
  have hb := (div_lt_iff₀ (by linarith : 0 < 5 * (B - 1))).mp hl
  have hp : 0 < 5 * l - 4 * M := by
    apply pos_of_mul_pos_right (a := B - 1) _ (by linarith)
    linarith only [hm, hb]
  exact ⟨hp, (div_lt_iff₀ hp).mpr (by linarith only [hb])⟩

omit [Fintype ι] in
theorem balance_mean (A : Matrix ι ι ℝ) (l : ℝ) :
    (1 / 10 : ℝ) • ((8 : ℝ) • A + (2 : ℝ) • balance A l) = l • (1 : Matrix ι ι ℝ) := by
  unfold balance
  module

variable [Nonempty ι]

def spectralRatio (h : A.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty h.eigenvalues /
    Finset.univ.inf' Finset.univ_nonempty h.eigenvalues

theorem balancing (h : A.IsHermitian) {m M B l : ℝ} (hm : m ≤ M)
    (hb : ∀ i, m ≤ h.eigenvalues i ∧ h.eigenvalues i ≤ M)
    (hB : 1 < B) (hl : 4 * (B * M - m) / (5 * (B - 1)) < l) :
    (balance A l).PosDef ∧ spectralRatio (balance_hermitian h l) < B ∧
    (1 / 10 : ℝ) • ((8 : ℝ) • A + (2 : ℝ) • balance A l) = l • (1 : Matrix ι ι ℝ) := by
  let g := balance_hermitian h l
  obtain ⟨hp, hr⟩ := balance_margin hm hB hl
  have he (i : ι) : 5 * l - 4 * M ≤ g.eigenvalues i ∧ g.eigenvalues i ≤ 5 * l - 4 * m := by
    have hz := (balance_spectrum A l _).mp (g.eigenvalues_mem_spectrum_real i)
    rw [h.spectrum_real_eq_range_eigenvalues] at hz
    obtain ⟨j, hj⟩ := hz
    constructor <;> linarith only [hj, (hb j).1, (hb j).2]
  refine ⟨g.posDef_iff_eigenvalues_pos.mpr (fun i => hp.trans_le (he i).1), ?_, balance_mean A l⟩
  apply lt_of_le_of_lt _ hr
  exact div_le_div₀ (by linarith) (Finset.sup'_le _ _ (fun i _ => (he i).2))
    hp (Finset.le_inf' _ _ (fun i _ => (he i).1))

end Clipping
