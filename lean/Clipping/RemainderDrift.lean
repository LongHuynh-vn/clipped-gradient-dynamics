module

public import Clipping.Annulus
public import Clipping.RemainderField
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section
namespace Clipping
open Matrix

/-- The normalized radial drift P(s, η) in the unit direction p = (x, y, 0). -/
def driftP (x y η s : ℝ) : ℝ :=
  planeDir x y ⬝ᵥ unitField η ((η * s) • planeDir x y) / (s * η^3)

/-- The normalized angular drift Q(s, η), measured along the clockwise quarter turn of p. -/
def driftQ (x y η s : ℝ) : ℝ :=
  planeTurn x y ⬝ᵥ unitField η ((η * s) • planeDir x y) / (s * η^2)

/-- Geometric tails: the two numerators differ from s η³ P₀ and s η² Q₀ by at most
η³ E₄ and η² E₃, for complex s in the disc of radius 6/5. -/
theorem remainder_tails {x y η : ℝ} (hη : 0 ≤ η) (hc : η ≤ cap) (hu : x^2 + y^2 = 1) {s : ℂ}
    (hs : ‖s‖ ≤ 6 / 5) :
    ‖complexField x y x y η s - s * (1 / 2 - damping x y * s^2) * η^3‖ ≤ η^3 * err 4 η ∧
    ‖complexField y (-x) x y η s - s * omega * η^2‖ ≤ η^2 * err 3 η := by
  have hu' : y^2 + (-x)^2 = 1 := by linarith [neg_sq x]
  constructor
  · have h := (tail_bound (f := fun z => complexField x y x y z s)
      (fun z hz => (holo_field hu hu hz hs).2.1) (fun z hz => (holo_field hu hu hz hs).1)
      (jet_radial hu s) hη hc).2
    convert h using 2
    ring
  · obtain ⟨c, hj⟩ := jet_angular hu s
    have h := (tail_bound (f := fun z => complexField y (-x) x y z s)
      (fun z hz => (holo_field hu' hu hz hs).2.1) (fun z hz => (holo_field hu' hu hz hs).1)
      hj hη hc).1
    convert h using 2
    ring

/-- Radial drift error and its logarithmic derivative on the scaled annulus. -/
theorem drift_radial {x y η s : ℝ} (hη : 0 < η) (hc : η ≤ cap) (hu : x^2 + y^2 = 1)
    (hs : 1 / 5 ≤ s) (hs' : s ≤ 1) :
    |driftP x y η s - (1 / 2 - damping x y * s^2)| ≤ 5 * err 4 η ∧
    DifferentiableAt ℝ (driftP x y η) s ∧
    |s * deriv (driftP x y η) s + 2 * damping x y * s^2| ≤ 10 * err 4 η := by
  have hη3 : (0 : ℝ) < η^3 := by positivity
  have hηn : ‖(η : ℂ)‖ ≤ 1 / 48 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
    unfold cap at hc
    linarith
  let G : ℂ → ℂ := fun z =>
    (complexField x y x y η z - z * (1 / 2 - damping x y * z^2) * η^3) / η^3
  have hd : ∀ z : ℂ, ‖z‖ ≤ 6 / 5 → DifferentiableAt ℂ G z := fun z hz =>
    (((holo_field hu hu hηn hz).2.2).sub (by fun_prop)).div_const _
  have hb : ∀ z : ℂ, ‖z‖ ≤ 6 / 5 → ‖G z‖ ≤ err 4 η := by
    intro z hz
    have h := (remainder_tails hη.le hc hu hz).1
    simp only [G]
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη,
      div_le_iff₀ hη3]
    linarith
  have hG : ∀ t : ℝ, 0 < t → t < 6 / 5 →
      t * (driftP x y η t - (1 / 2 - damping x y * t^2)) = (G t).re := by
    intro t ht _
    have he : G t = ((t * (driftP x y η t - (1 / 2 - damping x y * t^2)) : ℝ) : ℂ) := by
      simp only [G]
      rw [complexField_real, driftP]
      push_cast
      field_simp
    rw [he, Complex.ofReal_re]
  obtain ⟨h5, d, hder, h10⟩ := remainder_division hd hb hG hs hs'
  have hP : HasDerivAt (driftP x y η) (d + (-(damping x y * (2 * s)))) s := by
    have h1 : HasDerivAt (fun t : ℝ => 1 / 2 - damping x y * t^2)
        (-(damping x y * (2 * s))) s := by
      have h2 := ((hasDerivAt_pow 2 s).const_mul (damping x y)).const_sub (1 / 2)
      simpa using h2
    have h3 := hder.add h1
    refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp
  refine ⟨h5, hP.differentiableAt, ?_⟩
  rw [hP.deriv]
  have he : s * (d + (-(damping x y * (2 * s)))) + 2 * damping x y * s^2 = s * d := by ring
  rw [he]
  exact h10

/-- Angular drift error and its logarithmic derivative on the scaled annulus. -/
theorem drift_angular {x y η s : ℝ} (hη : 0 < η) (hc : η ≤ cap) (hu : x^2 + y^2 = 1)
    (hs : 1 / 5 ≤ s) (hs' : s ≤ 1) :
    |driftQ x y η s - omega| ≤ 5 * err 3 η ∧
    DifferentiableAt ℝ (driftQ x y η) s ∧
    |s * deriv (driftQ x y η) s| ≤ 10 * err 3 η := by
  have hη2 : (0 : ℝ) < η^2 := by positivity
  have hηn : ‖(η : ℂ)‖ ≤ 1 / 48 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
    unfold cap at hc
    linarith
  have hu' : y^2 + (-x)^2 = 1 := by linarith [neg_sq x]
  let G : ℂ → ℂ := fun z => (complexField y (-x) x y η z - z * omega * η^2) / η^2
  have hd : ∀ z : ℂ, ‖z‖ ≤ 6 / 5 → DifferentiableAt ℂ G z := fun z hz =>
    (((holo_field hu' hu hηn hz).2.2).sub (by fun_prop)).div_const _
  have hb : ∀ z : ℂ, ‖z‖ ≤ 6 / 5 → ‖G z‖ ≤ err 3 η := by
    intro z hz
    have h := (remainder_tails hη.le hc hu hz).2
    simp only [G]
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη,
      div_le_iff₀ hη2]
    linarith
  have hG : ∀ t : ℝ, 0 < t → t < 6 / 5 → t * (driftQ x y η t - omega) = (G t).re := by
    intro t ht _
    have he : G t = ((t * (driftQ x y η t - omega) : ℝ) : ℂ) := by
      simp only [G]
      rw [complexField_real, driftQ, planeTurn]
      push_cast
      field_simp
    rw [he, Complex.ofReal_re]
  obtain ⟨h5, d, hder, h10⟩ := remainder_division hd hb hG hs hs'
  have hQ : HasDerivAt (driftQ x y η) d s := by
    have h3 := hder.add_const omega
    refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp
  refine ⟨h5, hQ.differentiableAt, ?_⟩
  rw [hQ.deriv]
  exact h10

/-- Drift signs on the scaled annulus: outward at the inner radius, inward at the outer radius,
bounded radial drift and angular drift above 0.4. -/
theorem drift_signs {x y η s : ℝ} (hη : 0 < η) (hc : η ≤ cap) (hu : x^2 + y^2 = 1)
    (hs : 1 / 5 ≤ s) (hs' : s ≤ 1) :
    (s = 1 / 5 → 0 < driftP x y η s) ∧ (s = 1 → driftP x y η s < 0) ∧
    |driftP x y η s| < 8 ∧ 0.4 < driftQ x y η s := by
  obtain ⟨hp, -, hdp⟩ := drift_radial hη hc hu hs hs'
  obtain ⟨hq, -, hdq⟩ := drift_angular hη hc hu hs hs'
  obtain ⟨h1, h2, h3⟩ := radial_signs hc hu hs hs' hp
  exact ⟨h1, h2, h3, (contraction_sign hc hu hs hs' hp hq hdp hdq).1⟩

/-- Contraction margins for the logarithmic derivatives s ∂ₛP and s ∂ₛQ. -/
theorem drift_contraction {x y η s : ℝ} (hη : 0 < η) (hc : η ≤ cap) (hu : x^2 + y^2 = 1)
    (hs : 1 / 5 ≤ s) (hs' : s ≤ 1) :
    s * deriv (driftP x y η) s < -0.08 ∧ |s * deriv (driftQ x y η) s| < 0.00034 ∧
    s * deriv (driftP x y η) s * driftQ x y η s -
      driftP x y η s * (s * deriv (driftQ x y η) s) < 0 := by
  obtain ⟨hp, -, hdp⟩ := drift_radial hη hc hu hs hs'
  obtain ⟨hq, -, hdq⟩ := drift_angular hη hc hu hs hs'
  obtain ⟨-, -, h1, h2, h3⟩ := contraction_sign hc hu hs hs' hp hq hdp hdq
  exact ⟨h1, h2, h3⟩

/-- In the coordinate ℓ = log s the derivatives are s ∂ₛP and s ∂ₛQ, and the radial rate per
unit angle η P / Q is strictly decreasing in ℓ. -/
theorem drift_return {x y η s : ℝ} (hη : 0 < η) (hc : η ≤ cap) (hu : x^2 + y^2 = 1)
    (hs : 1 / 5 ≤ s) (hs' : s ≤ 1) :
    HasDerivAt (fun l => driftP x y η (Real.exp l)) (s * deriv (driftP x y η) s) (Real.log s) ∧
    HasDerivAt (fun l => driftQ x y η (Real.exp l)) (s * deriv (driftQ x y η) s) (Real.log s) ∧
    deriv (fun l => η * driftP x y η (Real.exp l) / driftQ x y η (Real.exp l)) (Real.log s) <
      0 := by
  have hexp : Real.exp (Real.log s) = s := Real.exp_log (by linarith)
  obtain ⟨-, hdP, -⟩ := drift_radial hη hc hu hs hs'
  obtain ⟨-, hdQ, -⟩ := drift_angular hη hc hu hs hs'
  have hP : HasDerivAt (fun l => driftP x y η (Real.exp l)) (s * deriv (driftP x y η) s)
      (Real.log s) := by
    have h : HasDerivAt (driftP x y η) (deriv (driftP x y η) s) (Real.exp (Real.log s)) := by
      rw [hexp]
      exact hdP.hasDerivAt
    exact (h.comp (Real.log s) (Real.hasDerivAt_exp (Real.log s))).congr_deriv
      (by rw [hexp, mul_comm])
  have hQ : HasDerivAt (fun l => driftQ x y η (Real.exp l)) (s * deriv (driftQ x y η) s)
      (Real.log s) := by
    have h : HasDerivAt (driftQ x y η) (deriv (driftQ x y η) s) (Real.exp (Real.log s)) := by
      rw [hexp]
      exact hdQ.hasDerivAt
    exact (h.comp (Real.log s) (Real.hasDerivAt_exp (Real.log s))).congr_deriv
      (by rw [hexp, mul_comm])
  obtain ⟨-, -, -, hpos⟩ := drift_signs hη hc hu hs hs'
  obtain ⟨-, -, hneg⟩ := drift_contraction hη hc hu hs hs'
  refine ⟨hP, hQ, log_drift_derivative hη hP hQ ?_ ?_⟩
  · rw [hexp]
    linarith
  · rw [hexp]
    exact hneg

end Clipping
