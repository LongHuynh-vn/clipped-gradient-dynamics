module

public import Clipping.Threshold
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
noncomputable section
namespace Clipping
open MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {w t : X → ℝ}

/-- Cauchy–Schwarz against 1, including a zero-area surface. -/
theorem area_cauchy_schwarz (hw : Integrable w μ)
    (hw2 : Integrable (fun x => w x ^ 2) μ) :
    (∫ x, w x ∂μ)^2 ≤ μ.real Set.univ * ∫ x, w x ^ 2 ∂μ := by
  have hp (y : ℝ) : 0 ≤ μ.real Set.univ * (y * y) + (-2 * ∫ x, w x ∂μ) * y +
      ∫ x, w x ^ 2 ∂μ := by
    have hc : Integrable (fun _ : X => y * y) μ := integrable_const _
    have hl := hw.const_mul (-2 * y)
    have h : 0 ≤ ∫ x, (y * y + (-2 * y) * w x + w x ^ 2) ∂μ :=
      integral_nonneg fun x => by
        change 0 ≤ y * y + -2 * y * w x + w x ^ 2
        linarith only [sq_nonneg (w x - y)]
    have hcl : Integrable (fun x => y * y + (-2 * y) * w x) μ := hc.add hl
    rw [integral_add hcl hw2, integral_add hc hl, integral_const, smul_eq_mul,
      integral_const_mul] at h
    linarith only [h]
  have hd := discrim_le_zero hp
  unfold discrim at hd
  linarith only [hd]

theorem circulation_bound {I A A' L : ℝ} (hw : Integrable w μ)
    (hw2 : Integrable (fun x => w x ^ 2) μ) (ht : Integrable t μ)
    (hlocal : ∀ᵐ x ∂μ, w x ^ 2 ≤ L * t x)
    (hI : I = ∫ x, w x ∂μ) (hA : A = μ.real Set.univ) (hd : A' = -∫ x, t x ∂μ) :
    I^2 ≤ A * (∫ x, w x ^ 2 ∂μ) ∧ A * (∫ x, w x ^ 2 ∂μ) ≤ -L * A * A' := by
  subst I A A'
  refine ⟨area_cauchy_schwarz hw hw2, ?_⟩
  have hb := integral_mono_ae hw2 (ht.const_mul L) hlocal
  rw [integral_const_mul] at hb
  calc
    _ ≤ μ.real Set.univ * (L * ∫ x, t x ∂μ) :=
      mul_le_mul_of_nonneg_left hb measureReal_nonneg
    _ = _ := by ring

/-- The version with a trace margin, for positive area. -/
theorem filling_bound {m C : ℝ} (hC : 0 < C) (hB : 0 < μ.real Set.univ)
    (hw : Integrable w μ) (hw2 : Integrable (fun x => w x ^ 2) μ) (ht : Integrable t μ)
    (hlocal : ∀ᵐ x ∂μ, m + w x ^ 2 / C ≤ t x) :
    m * μ.real Set.univ + (∫ x, w x ∂μ)^2 / (C * μ.real Set.univ) ≤ ∫ x, t x ∂μ := by
  have hi : Integrable (fun x => m + w x ^ 2 / C) μ :=
    (integrable_const m).add (hw2.div_const C)
  have hb := integral_mono_ae hi ht hlocal
  rw [integral_add (integrable_const m) (hw2.div_const C), integral_const, smul_eq_mul,
    integral_div] at hb
  refine le_trans ?_ hb
  rw [mul_comm m]
  apply add_le_add_right
  rw [div_le_div_iff₀ (mul_pos hC hB) hC]
  linarith only [mul_le_mul_of_nonneg_right (area_cauchy_schwarz hw hw2) hC.le]

theorem time_bound {I A A' : ℝ → ℝ} {S L : ℝ} (hS : 0 ≤ S) (hL : 0 ≤ L)
    (hd : ∀ x ∈ Set.Icc 0 S, HasDerivAt A (A' x) x)
    (hi : IntervalIntegrable (fun x => I x ^ 2) volume 0 S)
    (ha : IntervalIntegrable (fun x => -L * A x * A' x) volume 0 S)
    (hb : ∀ x ∈ Set.Icc 0 S, I x ^ 2 ≤ -L * A x * A' x) :
    (∫ x in (0 : ℝ)..S, I x ^ 2) ≤ L / 2 * A 0 ^ 2 := by
  have hder (x : ℝ) (hx : x ∈ Set.uIcc 0 S) :
      HasDerivAt (fun y => -L / 2 * A y ^ 2) (-L * A x * A' x) x := by
    rw [Set.uIcc_of_le hS] at hx
    convert ((hd x hx).fun_pow 2).const_mul (-L / 2) using 1
    norm_num
    ring
  have h := intervalIntegral.integral_mono_on hS hi ha hb
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder ha] at h
  linarith only [h, mul_nonneg hL (sq_nonneg (A S))]

theorem circulation_zero {I B : ℝ} (h : ∀ S : ℝ, 0 < S → S * I^2 ≤ B) : I = 0 := by
  by_contra hn
  have hp := sq_pos_of_ne_zero hn
  have hs : 0 < (B + 1) / I^2 := div_pos (by linarith [h 1 one_pos]) hp
  have hb := h _ hs
  rw [div_mul_cancel₀ _ hp.ne'] at hb
  linarith

end Clipping
