module

public import Clipping.Spectrum
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
noncomputable section
namespace Clipping

def omega : ℝ := a^2 / (2 * D)
def cubic (x y : ℝ) : ℝ := -(D * x^4 + (2 * a^4 + 3 * a^2) * x^2 * y^2 - y^4) / 2
def damping (x y : ℝ) : ℝ := a^2 / 4 * (1 + 4 * D * x^2 * y^2)
def cLo : ℝ := a^2 / 4
def cHi : ℝ := a^2 * (1 + D) / 4
def err (j : ℕ) (η : ℝ) : ℝ := 3 * 48^j * η / (1 - 48 * η)

theorem omega_eq : omega = Real.sqrt 2 - 1 := by
  unfold omega D
  rw [a_sq]
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Substitute the degree-three binomial polynomial before collecting powers of r. -/
def radialPoly (x y r : ℝ) : ℝ :=
  let z := 2 * a * Real.sqrt D * x * r + (D^2 * x^2 + y^2) * r^2
  (-(a * x / Real.sqrt D + r * ((a^2 - 1) * x^2 + y^2))) *
    (1 - z / 2 + 3 * z^2 / 8 - 5 * z^3 / 16)

theorem radial_coefficients (x y : ℝ) :
    ∃ c₂ c₄ c₅ c₆ c₇ : ℝ, ∀ r : ℝ, radialPoly x y r =
      -(a * x / Real.sqrt D) + (x^2 - y^2) * r + c₂ * r^2 + cubic x y * r^3 +
        c₄ * r^4 + c₅ * r^5 + c₆ * r^6 + c₇ * r^7 := by
  let b := a * Real.sqrt D * x
  let c := D^2 * x^2 + y^2
  let s := a * x / Real.sqrt D
  let t := (a^2 - 1) * x^2 + y^2
  let b₂ := (3 * b^2 - c) / 2
  let b₃ := (3 * b * c - 5 * b^3) / 2
  let b₄ := 3 * c^2 / 8 - 15 * b^2 * c / 4
  let b₅ := -15 * b * c^2 / 8
  let b₆ := -5 * c^3 / 16
  have hd : 0 < D := by unfold D; positivity
  have hsb : s * b = a^2 * x^2 := by unfold s b; field_simp
  have hb : b^2 = a^2 * D * x^2 := by unfold b; rw [mul_pow, mul_pow, Real.sq_sqrt hd.le]
  have hlin : s * b - t = x^2 - y^2 := by rw [hsb]; unfold t; ring
  have hcub : -s * b₃ - t * b₂ = cubic x y := by
    calc
      _ = -(s * b) * (3 * c - 5 * b^2) / 2 - t * ((3 * b^2 - c) / 2) := by
        unfold b₂ b₃
        ring
      _ = _ := by
        rw [hsb, hb]
        unfold c t cubic D
        ring
  refine ⟨t*b - s*b₂, -s*b₄ - t*b₃, -s*b₅ - t*b₄, -s*b₆ - t*b₅, -t*b₆, ?_⟩
  intro r
  rw [← hlin, ← hcub]
  have hp : radialPoly x y r =
      -(s + r*t) * (1 - b*r + b₂*r^2 + b₃*r^3 + b₄*r^4 + b₅*r^5 + b₆*r^6) := by
    change -(s + r*t) * (1 - (2 * a * Real.sqrt D * x * r + c*r^2) / 2 +
      3 * (2 * a * Real.sqrt D * x * r + c*r^2)^2 / 8 -
      5 * (2 * a * Real.sqrt D * x * r + c*r^2)^3 / 16) = _
    rw [show 2 * a * Real.sqrt D * x * r = 2 * b * r by unfold b; ring]
    unfold b₂ b₃ b₄ b₅ b₆
    ring
  rw [hp]
  change _ = -s + _ + _ + _ + _ + _ + _ + _
  ring

theorem cubic_average {x y : ℝ} (h : x^2 + y^2 = 1) :
    (cubic x y + cubic (-y) x) / 2 = -damping x y := by
  unfold cubic damping D
  linear_combination -(a^2 / 4) * (x^2 + y^2 + 1) * h

theorem damping_bounds {x y : ℝ} (h : x^2 + y^2 = 1) :
    cLo ≤ damping x y ∧ damping x y ≤ cHi := by
  have ht : 4 * x^2 * y^2 ≤ 1 := by
    nlinarith only [congrArg (fun r : ℝ => r^2) h, sq_nonneg (x^2 - y^2)]
  unfold cLo cHi damping
  have hd : 0 ≤ D := by unfold D; positivity
  constructor
  · exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
  · linarith only [mul_le_mul_of_nonneg_left ht (mul_nonneg (sq_nonneg a) hd)]

theorem limiting_margins :
    1 / 2 - cHi / 25 = 17 / 50 - 3 * Real.sqrt 2 / 25 ∧
    cLo - 1 / 2 = Real.sqrt 2 / 2 := by
  unfold cHi cLo D
  rw [a_sq]
  constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem complex_radius :
    K + 1 / 48 + (1 / 48 : ℝ)^2 < 11 ∧
    (11 : ℝ) * (1 / 48) * (6 / 5) = 11 / 40 ∧
    (2 : ℝ) * (11 / 40) + (11 / 40)^2 < 1 ∧
    (1 + 11 / 40) / Real.sqrt (1 - 2 * (11 / 40) - (11 / 40)^2) < 3 := by
  refine ⟨?_, by norm_num, by norm_num, ?_⟩
  · unfold K
    linarith [sqrt_two_bounds.2]
  · have hs : (1 + 11 / 40) / 3 < Real.sqrt (1 - 2 * (11 / 40) - (11 / 40)^2) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    exact (div_lt_iff₀ (by linarith)).mpr (by linarith)

theorem error_at_cap :
    5 * err 4 cap = 4976640 / 624999997 ∧ 5 * err 3 cap = 103680 / 624999997 ∧
    10 * err 4 cap = 9953280 / 624999997 ∧ 10 * err 3 cap = 207360 / 624999997 := by
  norm_num [err, cap]

variable {η : ℝ}

/-- After division by η^(j-1), the tail starting at degree j starts with η. -/
theorem taylor_tail (j : ℕ) (hη : 0 ≤ η) (hc : η ≤ cap) (b : ℕ → ℂ)
    (hb : ∀ n : ℕ, ‖b (j + n)‖ ≤ 3 * 48^(j + n)) :
    Summable (fun n : ℕ => b (j + n) * (η : ℂ)^(n + 1)) ∧
    ‖∑' n : ℕ, b (j + n) * (η : ℂ)^(n + 1)‖ ≤ err j η := by
  have hr : 48 * η < 1 := by unfold cap at hc; linarith
  have hn : 0 ≤ 48 * η := by positivity
  have hg := (summable_geometric_of_lt_one hn hr).mul_left (3 * 48^j * η)
  have ht (n : ℕ) :
      ‖b (j + n) * (η : ℂ)^(n + 1)‖ ≤ 3 * 48^j * η * (48 * η)^n := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hη]
    refine (mul_le_mul_of_nonneg_right (hb n) (pow_nonneg hη (n+1))).trans_eq ?_
    rw [pow_add, mul_pow, pow_succ]
    ring
  have hs := Summable.of_norm_bounded hg ht
  refine ⟨hs, (norm_tsum_le_tsum_norm hs.norm).trans
    ((hs.norm.tsum_le_tsum ht hg).trans_eq ?_)⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hn hr, err, div_eq_mul_inv]

theorem error_bounds (hc : η ≤ cap) :
    5 * err 4 η < 0.008 ∧ 5 * err 3 η < 0.00017 ∧
    10 * err 4 η < 0.016 ∧ 10 * err 3 η < 0.00034 := by
  have hm (j : ℕ) : err j η ≤ err j cap := by
    exact div_le_div₀ (by unfold cap; positivity)
      (mul_le_mul_of_nonneg_left hc (by positivity)) (by norm_num [cap]) (by linarith)
  obtain ⟨hr, hq, hdr, hdq⟩ := error_at_cap
  have h4 := hm 4
  have h3 := hm 3
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem sign_margins (hc : η ≤ cap) :
    5 * err 4 η < 1 / 2 - cHi / 25 ∧ 5 * err 4 η < cLo - 1 / 2 ∧
    0.4 < omega - 5 * err 3 η ∧ cHi - 1 / 2 + 5 * err 4 η < 8 ∧
    -a^2 / 50 + 10 * err 4 η < -0.08 ∧
    8 * (10 * err 3 η) < 0.08 * 0.4 := by
  obtain ⟨hr, hq, hdr, hdq⟩ := error_bounds hc
  obtain ⟨hi, ho⟩ := limiting_margins
  obtain ⟨hs, hs'⟩ := sqrt_two_bounds
  rw [omega_eq, a_sq]
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem vertical_margins (hc : η ≤ cap) :
    0 < a^2 - (44 * 11 + 2) * η ∧ 1 / 2 < 1 - 11 * η := by
  rw [a_sq]
  unfold cap at hc
  constructor <;> linarith [sqrt_two_bounds.1]

/-- Divide a product error by s and differentiate with respect to log s.
Here d is the logarithmic derivative of the error b, so (s b)' = b + d. -/
theorem product_error {b d s E : ℝ} (hs : 1 / 5 ≤ s) (he : |s * b| ≤ E)
    (hd : |b + d| ≤ 5 * E) : |b| ≤ 5 * E ∧ |d| ≤ 10 * E := by
  rw [abs_mul, abs_of_pos (show 0 < s by linarith)] at he
  have hb : |b| ≤ 5 * E := by linarith [mul_le_mul_of_nonneg_right hs (abs_nonneg b)]
  refine ⟨hb, ?_⟩
  rw [abs_le] at hb hd ⊢
  constructor <;> linarith

theorem radial_signs {x y s P : ℝ} (hc : η ≤ cap) (hu : x^2 + y^2 = 1)
    (hs : 1 / 5 ≤ s) (hs' : s ≤ 1) (hp : |P - (1 / 2 - damping x y * s^2)| ≤ 5 * err 4 η) :
    (s = 1 / 5 → 0 < P) ∧ (s = 1 → P < 0) ∧ |P| < 8 := by
  obtain ⟨hl, hh⟩ := damping_bounds hu
  obtain ⟨hi, ho, _, hm, _⟩ := sign_margins hc
  have hn : 0 ≤ damping x y := le_trans (by unfold cLo; positivity) hl
  have h1 : s^2 ≤ 1 := by nlinarith
  have he := (error_bounds hc).1
  rw [abs_le] at hp
  refine ⟨fun h => ?_, fun h => ?_, abs_lt.mpr ⟨?_, ?_⟩⟩
  · rw [h] at hp
    linarith
  · rw [h] at hp
    linarith
  · linarith [mul_le_of_le_one_right hn h1]
  · linarith [mul_nonneg hn (sq_nonneg s)]

theorem contraction_sign {x y s P Q dP dQ : ℝ} (hc : η ≤ cap) (hu : x^2 + y^2 = 1)
    (hs : 1 / 5 ≤ s) (hs' : s ≤ 1) (hp : |P - (1 / 2 - damping x y * s^2)| ≤ 5 * err 4 η)
    (hq : |Q - omega| ≤ 5 * err 3 η) (hdp : |dP + 2 * damping x y * s^2| ≤ 10 * err 4 η)
    (hdq : |dQ| ≤ 10 * err 3 η) :
    0.4 < Q ∧ dP ≤ -a^2 / 50 + 10 * err 4 η ∧ dP < -0.08 ∧
    |dQ| < 0.00034 ∧ dP * Q - P * dQ < 0 := by
  obtain ⟨_, _, hq0, _, hd, _⟩ := sign_margins hc
  have hQ : 0.4 < Q := by linarith [(abs_le.mp hq).1]
  have hP := (radial_signs hc hu hs hs' hp).2.2
  have hl := (damping_bounds hu).1
  unfold cLo at hl
  have h0 : a^2 / 4 * (1 / 25) ≤ damping x y * s^2 :=
    mul_le_mul hl (by nlinarith) (by norm_num) (le_trans (by positivity) hl)
  have h1 : dP ≤ -a^2 / 50 + 10 * err 4 η := by linarith [(abs_le.mp hdp).2]
  have h2 := h1.trans_lt hd
  have h3 := hdq.trans_lt (error_bounds hc).2.2.2
  refine ⟨hQ, h1, h2, h3, ?_⟩
  have ha : |P * dQ| < 8 * 0.00034 := by
    rw [abs_mul]
    exact mul_lt_mul_of_nonneg hP h3 (abs_nonneg _) (abs_nonneg _)
  have hb : 0.08 * 0.4 < -dP * Q :=
    mul_lt_mul_of_nonneg (by linarith) hQ (by norm_num) (by norm_num)
  linarith only [hb, (abs_lt.mp ha).1]

end Clipping
