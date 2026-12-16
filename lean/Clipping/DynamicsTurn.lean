module

public import Clipping.Dynamics
public import Mathlib.Analysis.Calculus.Deriv.Shift

@[expose] public section
noncomputable section
namespace Clipping
open Matrix WithLp Set Filter
open scoped Topology NNReal

/-- The slope dℓ/dθ = η P / Q of the logarithmic radius ℓ = log s along the clockwise angle θ,
in the direction p(θ) = (cos θ, -sin θ, 0). -/
def turnRate (η θ ℓ : ℝ) : ℝ :=
  η * driftP (Real.cos θ) (-Real.sin θ) η (Real.exp ℓ) /
    driftQ (Real.cos θ) (-Real.sin θ) η (Real.exp ℓ)

/-- The slope with ℓ clamped to the strip [-log 5, 0], that is, s clamped to [1/5, 1]. -/
def turnField (η θ ℓ : ℝ) : ℝ := turnRate η θ (max (-Real.log 5) (min ℓ 0))

/-- The direction (cos θ, -sin θ) is a unit vector. -/
theorem polar_unit (θ : ℝ) : Real.cos θ ^ 2 + (-Real.sin θ) ^ 2 = 1 := by
  rw [neg_sq]; exact Real.cos_sq_add_sin_sq θ

/-- The point c (x, y, 0) with x² + y² = 1 and c ≥ 0 has Euclidean length c. -/
theorem polar_length {x y c : ℝ} (hu : x^2 + y^2 = 1) (hc : 0 ≤ c) :
    length3 (c • planeDir x y) = c := by
  rw [length3, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [planeDir, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, mul_zero]
  rw [show (c * x)^2 + (c * y)^2 + 0^2 = c^2 * (x^2 + y^2) by ring, hu, mul_one,
    Real.sqrt_sq hc]

/-- The strip -log 5 ≤ ℓ ≤ 0 is the scaled annulus 1/5 ≤ s ≤ 1 in the coordinate ℓ = log s. -/
theorem turn_exp {ℓ : ℝ} (hl : ℓ ∈ Icc (-Real.log 5) 0) :
    1 / 5 ≤ Real.exp ℓ ∧ Real.exp ℓ ≤ 1 := by
  constructor
  · have h := Real.exp_le_exp.mpr hl.1
    rwa [Real.exp_neg, Real.exp_log (by norm_num), ← one_div] at h
  · exact Real.exp_le_one_iff.mpr hl.2

/-- Proposition 3 in the coordinates (θ, ℓ): on the strip the slope is below 20 η in absolute
value, negative on the outer circle ℓ = 0 and positive on the inner circle ℓ = -log 5. -/
theorem turn_bounds {η θ ℓ : ℝ} (hη : 0 < η) (hc : η ≤ cap) (hl : ℓ ∈ Icc (-Real.log 5) 0) :
    |turnRate η θ ℓ| < 20 * η ∧ (ℓ = 0 → turnRate η θ ℓ < 0) ∧
    (ℓ = -Real.log 5 → 0 < turnRate η θ ℓ) := by
  obtain ⟨hs1, hs2⟩ := turn_exp hl
  obtain ⟨hp1, hp5, hp, hq⟩ := drift_signs hη hc (polar_unit θ) hs1 hs2
  have hq0 : 0 < driftQ (Real.cos θ) (-Real.sin θ) η (Real.exp ℓ) := by linarith
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · rw [turnRate, abs_div, abs_mul, abs_of_pos hη, abs_of_pos hq0, div_lt_iff₀ hq0]
    nlinarith [abs_nonneg (driftP (Real.cos θ) (-Real.sin θ) η (Real.exp ℓ))]
  · have h1 : Real.exp ℓ = 1 := by rw [h, Real.exp_zero]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hη (hp5 h1)) hq0
  · have h1 : Real.exp ℓ = 1 / 5 := by
      rw [h, Real.exp_neg, Real.exp_log (by norm_num), one_div]
    exact div_pos (mul_pos hη (hp1 h1)) hq0

/-- Section 3.3, hyperbolic attraction: on the strip the slope η P / Q is differentiable in ℓ
with ∂ℓ(η P / Q) between -50 η and the uniform negative bound -η/10. -/
theorem turn_slope {η θ ℓ : ℝ} (hη : 0 < η) (hc : η ≤ cap) (hl : ℓ ∈ Icc (-Real.log 5) 0) :
    ∃ d, HasDerivAt (turnRate η θ) d ℓ ∧ d ≤ -(η / 10) ∧ -(50 * η) ≤ d := by
  obtain ⟨hs1, hs2⟩ := turn_exp hl
  have hu := polar_unit θ
  obtain ⟨hP, hQ, -⟩ := drift_return hη hc hu hs1 hs2
  rw [Real.log_exp] at hP hQ
  obtain ⟨-, -, hPb, hQlo⟩ := drift_signs hη hc hu hs1 hs2
  obtain ⟨hdP, hdQ, -⟩ := drift_contraction hη hc hu hs1 hs2
  obtain ⟨hQω, -, -⟩ := drift_angular hη hc hu hs1 hs2
  obtain ⟨-, -, hdr⟩ := drift_radial hη hc hu hs1 hs2
  obtain ⟨-, he3, he4, -⟩ := error_bounds hc
  obtain ⟨hdlo, hdhi⟩ := damping_bounds hu
  have hω : omega < 0.415 := by rw [omega_eq]; linarith [sqrt_two_bounds.2]
  have hcHi : cHi < 8.25 := by
    unfold cHi D
    rw [a_sq]
    nlinarith [sqrt_two_bounds.2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have key : ∀ P Q dP dQ : ℝ, |P| < 8 → 2 / 5 < Q → Q < 21 / 50 → dP < -2 / 25 → -18 < dP →
      |dQ| < 34 / 100000 → (η * dP * Q - η * P * dQ) / Q^2 ≤ -(η / 10) ∧
        -(50 * η) ≤ (η * dP * Q - η * P * dQ) / Q^2 := by
    intro P Q dP dQ hP hQ1 hQ2 hd1 hd2 hdQ
    have hQ0 : 0 < Q := by linarith
    have hPdQ : |P * dQ| < 8 * (34 / 100000) := by
      rw [abs_mul]
      exact mul_lt_mul_of_nonneg hP hdQ (abs_nonneg _) (abs_nonneg _)
    have h2 := abs_lt.mp hPdQ
    have hm1 : dP * Q < -2 / 25 * Q := mul_lt_mul_of_pos_right hd1 hQ0
    have hm2 : -18 * Q < dP * Q := mul_lt_mul_of_pos_right hd2 hQ0
    have hq1 : Q^2 < (21 / 50)^2 := by nlinarith
    have hq2 : (2 / 5)^2 < Q^2 := by nlinarith
    have hN1 : dP * Q - P * dQ < -(Q^2 / 10) := by linarith
    have hN2 : -(50 * Q^2) < dP * Q - P * dQ := by linarith
    have he : η * dP * Q - η * P * dQ = η * (dP * Q - P * dQ) := by ring
    constructor
    · rw [div_le_iff₀ (by positivity), he]
      nlinarith [mul_lt_mul_of_pos_left hN1 hη]
    · rw [le_div_iff₀ (by positivity), he]
      nlinarith [mul_lt_mul_of_pos_left hN2 hη]
  have hQhi : driftQ (Real.cos θ) (-Real.sin θ) η (Real.exp ℓ) < 21 / 50 := by
    linarith [(abs_le.mp hQω).2]
  have hs2' : Real.exp ℓ ^ 2 ≤ 1 := by nlinarith
  have hC0 : 0 ≤ damping (Real.cos θ) (-Real.sin θ) := le_trans (by unfold cLo; positivity) hdlo
  have hdPlo : -18 < Real.exp ℓ * deriv (driftP (Real.cos θ) (-Real.sin θ) η) (Real.exp ℓ) := by
    have h1 := (abs_le.mp hdr).1
    have h2 : damping (Real.cos θ) (-Real.sin θ) * Real.exp ℓ ^ 2 ≤ cHi := by nlinarith
    linarith
  have hd := (hP.const_mul η).div hQ (by linarith)
  obtain ⟨k1, k2⟩ := key _ _ _ _ hPb (by linarith) hQhi (by linarith) hdPlo
    (lt_of_lt_of_eq hdQ (by norm_num))
  exact ⟨_, hd, k1, k2⟩

/-- Mean value form of `turn_slope`: every secant slope of ℓ ↦ η P / Q over the strip lies
between -50 η and -η/10. -/
theorem turn_secant {η θ a b : ℝ} (hη : 0 < η) (hc : η ≤ cap) (ha : a ∈ Icc (-Real.log 5) 0)
    (hb : b ∈ Icc (-Real.log 5) 0) (hab : b < a) :
    -(50 * η) * (a - b) ≤ turnRate η θ a - turnRate η θ b ∧
      turnRate η θ a - turnRate η θ b ≤ -(η / 10) * (a - b) := by
  have hsub : Icc b a ⊆ Icc (-Real.log 5) 0 := Icc_subset_Icc hb.1 ha.2
  have hder : ∀ x ∈ Icc b a, HasDerivAt (turnRate η θ) (deriv (turnRate η θ) x) x := by
    intro x hx
    obtain ⟨d, hd, -⟩ := turn_slope (θ := θ) hη hc (hsub hx)
    rw [hd.deriv]
    exact hd
  obtain ⟨c, hc', hcd⟩ := exists_hasDerivAt_eq_slope (turnRate η θ) (deriv (turnRate η θ))
    hab (fun x hx => (hder x hx).continuousAt.continuousWithinAt)
    (fun x hx => hder x (Ioo_subset_Icc_self hx))
  obtain ⟨d, hd, hd1, hd2⟩ := turn_slope (θ := θ) hη hc (hsub (Ioo_subset_Icc_self hc'))
  rw [hd.deriv, eq_div_iff (by linarith)] at hcd
  rw [← hcd]
  have hp : 0 < a - b := by linarith
  constructor <;> nlinarith

/-- Joint continuity of P and Q in (θ, ℓ) on the saturated region ℓ ≤ 0, from continuity of the
unit field on the saturated ball. -/
theorem turn_continuous {η : ℝ} (hη : 0 < η) (hc : η ≤ cap) {θ ℓ : ℝ} (hl : ℓ ≤ 0) :
    ContinuousAt (fun q : ℝ × ℝ => driftP (Real.cos q.1) (-Real.sin q.1) η (Real.exp q.2))
      (θ, ℓ) ∧
    ContinuousAt (fun q : ℝ × ℝ => driftQ (Real.cos q.1) (-Real.sin q.1) η (Real.exp q.2))
      (θ, ℓ) := by
  have hpd : ∀ (f g : ℝ × ℝ → ℝ), Continuous f → Continuous g →
      Continuous fun q => planeDir (f q) (g q) := by
    intro f g hf hg
    refine continuous_pi fun i => ?_
    fin_cases i
    · simpa [planeDir] using hf
    · simpa [planeDir] using hg
    · simpa [planeDir] using continuous_const
  have hz : Continuous fun q : ℝ × ℝ =>
      (η * Real.exp q.2) • planeDir (Real.cos q.1) (-Real.sin q.1) :=
    (continuous_const.mul (Real.continuous_exp.comp continuous_snd)).smul
      (hpd _ _ (Real.continuous_cos.comp continuous_fst)
        (Real.continuous_sin.comp continuous_fst).neg)
  have hF : ContinuousAt (fun q : ℝ × ℝ =>
      unitField η ((η * Real.exp q.2) • planeDir (Real.cos q.1) (-Real.sin q.1))) (θ, ℓ) := by
    have hlen : length3 ((η * Real.exp ℓ) • planeDir (Real.cos θ) (-Real.sin θ)) ≤ η := by
      rw [polar_length (polar_unit θ) (by positivity)]
      exact mul_le_of_le_one_right hη.le (Real.exp_le_one_iff.mpr hl)
    exact (planar_continuous hη.le hc hlen).comp (x := (θ, ℓ)) hz.continuousAt
  have hdot : ∀ v : ℝ × ℝ → Coord, Continuous v → ContinuousAt (fun q : ℝ × ℝ =>
      v q ⬝ᵥ unitField η ((η * Real.exp q.2) • planeDir (Real.cos q.1) (-Real.sin q.1)))
        (θ, ℓ) := by
    intro v hv
    have h : ContinuousAt (fun q : ℝ × ℝ => ∑ i, v q i *
        unitField η ((η * Real.exp q.2) • planeDir (Real.cos q.1) (-Real.sin q.1)) i) (θ, ℓ) :=
      tendsto_finsetSum _ fun i _ =>
        ((continuous_apply i).comp hv).continuousAt.mul ((continuous_apply i).continuousAt.comp hF)
    exact h
  have hden : ∀ k : ℕ, ContinuousAt (fun q : ℝ × ℝ => Real.exp q.2 * η^k) (θ, ℓ) :=
    fun k => ((Real.continuous_exp.comp continuous_snd).mul continuous_const).continuousAt
  constructor
  · exact (hdot _ (hpd _ _ (Real.continuous_cos.comp continuous_fst)
      (Real.continuous_sin.comp continuous_fst).neg)).div (hden 3) (by positivity)
  · exact (hdot _ (hpd _ _ (Real.continuous_sin.comp continuous_fst).neg
      (Real.continuous_cos.comp continuous_fst).neg)).div (hden 2) (by positivity)

/-- On the strip the clamped slope is the slope itself. -/
theorem turn_field_eq {η θ ℓ : ℝ} (hl : ℓ ∈ Icc (-Real.log 5) 0) :
    turnField η θ ℓ = turnRate η θ ℓ := by
  rw [turnField, min_eq_left hl.2, max_eq_right hl.1]

/-- The clamped slope is bounded by 20 η, 1-Lipschitz in ℓ, jointly continuous and 2π-periodic
in θ, so the scalar equation dℓ/dθ = turnField η θ ℓ satisfies the Picard-Lindelöf hypotheses. -/
theorem turn_field {η : ℝ} (hη : 0 < η) (hc : η ≤ cap) :
    (∀ θ ℓ, |turnField η θ ℓ| ≤ 20 * η) ∧ (∀ θ, LipschitzWith 1 (turnField η θ)) ∧
    Continuous (fun q : ℝ × ℝ => turnField η q.1 q.2) ∧
    ∀ θ ℓ, turnField η (θ + 2 * Real.pi) ℓ = turnField η θ ℓ := by
  have hcap : η ≤ 1 / 50 := by unfold cap at hc; linarith
  have hcl : ∀ ℓ : ℝ, max (-Real.log 5) (min ℓ 0) ∈ Icc (-Real.log 5) 0 := fun ℓ =>
    ⟨le_max_left _ _, max_le (neg_nonpos.mpr (Real.log_nonneg (by norm_num))) (min_le_right _ _)⟩
  refine ⟨fun θ ℓ => (turn_bounds hη hc (hcl ℓ)).1.le, fun θ => ?_, ?_, fun θ ℓ => ?_⟩
  · have hd : ∀ x ∈ Icc (-Real.log 5) 0,
        HasDerivWithinAt (turnRate η θ) (deriv (turnRate η θ) x) (Icc (-Real.log 5) 0) x ∧
          ‖deriv (turnRate η θ) x‖ ≤ 1 := by
      intro x hx
      obtain ⟨d, hd, hd1, hd2⟩ := turn_slope (θ := θ) hη hc hx
      rw [hd.deriv, Real.norm_eq_abs, abs_le]
      exact ⟨hd.hasDerivWithinAt, by linarith, by linarith⟩
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    have h := (convex_Icc (-Real.log 5) 0).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (hd x hx).1) (fun x hx => (hd x hx).2) (hcl b) (hcl a)
    have hm : dist (max (-Real.log 5) (min a 0)) (max (-Real.log 5) (min b 0)) ≤ dist a b := by
      have := (((LipschitzWith.id.min_const 0).const_max (-Real.log 5))).dist_le_mul a b
      simpa using this
    rw [dist_eq_norm, turnField, turnField, NNReal.coe_one, one_mul]
    rw [one_mul, ← dist_eq_norm] at h
    exact h.trans hm
  · refine continuous_iff_continuousAt.mpr fun q => ?_
    obtain ⟨hP, hQ⟩ := turn_continuous (θ := q.1) hη hc (hcl q.2).2
    obtain ⟨-, -, -, hq⟩ := drift_signs hη hc (polar_unit q.1) (turn_exp (hcl q.2)).1
      (turn_exp (hcl q.2)).2
    have hr := ((continuousAt_const : ContinuousAt (fun _ : ℝ × ℝ => η) _).mul hP).div hQ
      (by linarith)
    have h2 := hr.comp₂ (g := fun p : ℝ × ℝ => p.1)
      (h := fun p : ℝ × ℝ => max (-Real.log 5) (min p.2 0)) continuousAt_fst
      (continuous_const.max (continuous_snd.min continuous_const)).continuousAt
    unfold turnField turnRate
    exact h2
  · unfold turnField turnRate
    rw [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Global solutions of the clamped scalar equation through every initial value. -/
theorem turn_exists {η : ℝ} (hη : 0 < η) (hc : η ≤ cap) (θ₀ ℓ₀ : ℝ) :
    ∃ ℓ : ℝ → ℝ, ℓ θ₀ = ℓ₀ ∧ ∀ θ, HasDerivAt ℓ (turnField η θ (ℓ θ)) θ := by
  obtain ⟨hb, hl, hc', -⟩ := turn_field hη hc
  have hb' : ∀ θ ℓ, ‖turnField η θ ℓ‖ ≤ 20 * η := fun θ ℓ => by
    rw [Real.norm_eq_abs]
    exact hb θ ℓ
  have hc'' : ∀ ℓ, Continuous fun θ => turnField η θ ℓ := fun ℓ =>
    hc'.comp₂ continuous_id' continuous_const
  have hl' : ∀ (x : ℝ) (R : ℝ), ∃ K : NNReal, ∀ θ,
      LipschitzOnWith K (turnField η θ) (Metric.closedBall x R) :=
    fun _ _ => ⟨1, fun θ => (hl θ).lipschitzOnWith⟩
  exact flow_exists hb' hc'' hl' θ₀ ℓ₀

/-- Forward invariance of the strip, from the boundary signs of Proposition 3: a solution that
starts in -log 5 ≤ ℓ ≤ 0 stays there for all larger angles, where the clamp is inactive. -/
theorem turn_strip {η : ℝ} (hη : 0 < η) (hc : η ≤ cap) {ℓ : ℝ → ℝ}
    (hℓ : ∀ θ, HasDerivAt ℓ (turnField η θ (ℓ θ)) θ) {θ₀ : ℝ}
    (h0 : ℓ θ₀ ∈ Icc (-Real.log 5) 0) : ∀ θ, θ₀ ≤ θ → ℓ θ ∈ Icc (-Real.log 5) 0 := by
  have hcont : Continuous ℓ := continuous_iff_continuousAt.mpr fun θ => (hℓ θ).continuousAt
  have hlog : -Real.log 5 ≤ 0 := neg_nonpos.mpr (Real.log_nonneg (by norm_num))
  intro θ hθ
  constructor
  · have h := image_le_of_deriv_right_lt_deriv_boundary (a := θ₀) (b := θ) (f := fun t => -ℓ t)
      (f' := fun t => -turnField η t (ℓ t)) (B := fun _ => Real.log 5) (B' := fun _ => 0)
      hcont.neg.continuousOn (fun t _ => (hℓ t).neg.hasDerivWithinAt) (by linarith [h0.1])
      (fun _ => hasDerivAt_const _ _) (fun t _ ht => ?_) ⟨hθ, le_rfl⟩
    · linarith
    · have ht' : ℓ t = -Real.log 5 := by linarith
      rw [ht', turn_field_eq ⟨le_rfl, hlog⟩]
      linarith [(turn_bounds (θ := t) hη hc ⟨le_rfl, hlog⟩).2.2 rfl]
  · have h := image_le_of_deriv_right_lt_deriv_boundary (a := θ₀) (b := θ) (f := ℓ)
      (f' := fun t => turnField η t (ℓ t)) (B := fun _ => 0) (B' := fun _ => 0)
      hcont.continuousOn (fun t _ => (hℓ t).hasDerivWithinAt) h0.2
      (fun _ => hasDerivAt_const _ _) (fun t _ ht => ?_) ⟨hθ, le_rfl⟩
    · exact h
    · rw [ht, turn_field_eq ⟨hlog, le_rfl⟩]
      exact (turn_bounds (θ := t) hη hc ⟨hlog, le_rfl⟩).2.1 rfl

/-- Section 3.3, hyperbolic attraction: two solutions that start in the strip approach each other
at the rate exp(-η (θ - θ₀) / 10), from ∂ℓ(η P / Q) ≤ -η/10. -/
theorem turn_contraction {η : ℝ} (hη : 0 < η) (hc : η ≤ cap) {ℓ₁ ℓ₂ : ℝ → ℝ}
    (h1 : ∀ θ, HasDerivAt ℓ₁ (turnField η θ (ℓ₁ θ)) θ)
    (h2 : ∀ θ, HasDerivAt ℓ₂ (turnField η θ (ℓ₂ θ)) θ) {θ₀ : ℝ}
    (h10 : ℓ₁ θ₀ ∈ Icc (-Real.log 5) 0) (h20 : ℓ₂ θ₀ ∈ Icc (-Real.log 5) 0) :
    ∀ θ, θ₀ ≤ θ → |ℓ₁ θ - ℓ₂ θ| ≤ Real.exp (-(η / 10) * (θ - θ₀)) * |ℓ₁ θ₀ - ℓ₂ θ₀| := by
  have hs1 := turn_strip hη hc h1 h10
  have hs2 := turn_strip hη hc h2 h20
  have hmono : ∀ θ a b, a ∈ Icc (-Real.log 5) 0 → b ∈ Icc (-Real.log 5) 0 →
      (a - b) * (turnRate η θ a - turnRate η θ b) ≤ -(η / 10) * (a - b)^2 := by
    have hlt : ∀ θ a b, a ∈ Icc (-Real.log 5) 0 → b ∈ Icc (-Real.log 5) 0 → b < a →
        (a - b) * (turnRate η θ a - turnRate η θ b) ≤ -(η / 10) * (a - b)^2 := by
      intro θ a b ha hb hab
      have h := (turn_secant (θ := θ) hη hc ha hb hab).2
      have hp : 0 < a - b := by linarith
      nlinarith
    intro θ a b ha hb
    rcases lt_trichotomy b a with h | h | h
    · exact hlt θ a b ha hb h
    · rw [h]; simp
    · have := hlt θ b a hb ha h
      linarith [show (a - b) * (turnRate η θ a - turnRate η θ b) =
        (b - a) * (turnRate η θ b - turnRate η θ a) by ring, show (a - b)^2 = (b - a)^2 by ring]
  intro θ hθ
  let E : ℝ → ℝ := fun t => (ℓ₁ t - ℓ₂ t)^2 * Real.exp ((η / 5) * (t - θ₀))
  have hE : ∀ t, HasDerivAt E (2 * (ℓ₁ t - ℓ₂ t) * (turnField η t (ℓ₁ t) - turnField η t (ℓ₂ t))
      * Real.exp ((η / 5) * (t - θ₀)) +
      (ℓ₁ t - ℓ₂ t)^2 * (Real.exp ((η / 5) * (t - θ₀)) * (η / 5))) t := by
    intro t
    have hD := (h1 t).sub (h2 t)
    have hD2 := hD.pow 2
    have hx : HasDerivAt (fun t => (η / 5) * (t - θ₀)) (η / 5) t := by
      simpa using ((hasDerivAt_id t).sub_const θ₀).const_mul (η / 5)
    have hex := (Real.hasDerivAt_exp _).comp t hx
    convert hD2.mul hex using 1
    · rfl
    · simp only [Pi.sub_apply, Pi.pow_apply, Function.comp_apply]
      push_cast
      ring
  have hle : E θ ≤ E θ₀ := by
    have h := image_le_of_deriv_right_le_deriv_boundary (a := θ₀) (b := θ) (f := E)
      (B := fun _ => E θ₀) (B' := fun _ => 0)
      (continuous_iff_continuousAt.mpr fun t => (hE t).continuousAt).continuousOn
      (fun t _ => (hE t).hasDerivWithinAt) le_rfl continuousOn_const
      (fun _ _ => hasDerivWithinAt_const _ _ _) (fun t ht => ?_) ⟨hθ, le_rfl⟩
    · exact h
    · have hm := hmono t (ℓ₁ t) (ℓ₂ t) (hs1 t ht.1) (hs2 t ht.1)
      rw [← turn_field_eq (hs1 t ht.1), ← turn_field_eq (hs2 t ht.1)] at hm
      have hpos := Real.exp_pos ((η / 5) * (t - θ₀))
      nlinarith [mul_le_mul_of_nonneg_right hm hpos.le]
  have hE0 : E θ₀ = (ℓ₁ θ₀ - ℓ₂ θ₀)^2 := by simp [E]
  rw [hE0] at hle
  have hsq : (ℓ₁ θ - ℓ₂ θ)^2 ≤ (Real.exp (-(η / 10) * (θ - θ₀)) * |ℓ₁ θ₀ - ℓ₂ θ₀|)^2 := by
    have he : Real.exp ((η / 5) * (θ - θ₀)) * Real.exp (-(η / 10) * (θ - θ₀))^2 = 1 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]
      congr 1
      ring
    rw [mul_pow, sq_abs]
    have hpos := Real.exp_pos ((η / 5) * (θ - θ₀))
    nlinarith [mul_le_mul_of_nonneg_right hle (sq_nonneg (Real.exp (-(η / 10) * (θ - θ₀))))]
  exact abs_le_of_sq_le_sq hsq (by positivity)

/-- The solution of dℓ/dθ = turnField η θ ℓ with value ℓ₀ at the angle θ₀. -/
def turnCurve (η θ₀ ℓ₀ : ℝ) : ℝ → ℝ :=
  Classical.epsilon fun ℓ : ℝ → ℝ => ℓ θ₀ = ℓ₀ ∧ ∀ θ, HasDerivAt ℓ (turnField η θ (ℓ θ)) θ

/-- The one-turn map: follow the scalar equation through one full clockwise turn from θ = 0. -/
def oneTurn (η ℓ₀ : ℝ) : ℝ := turnCurve η 0 ℓ₀ (2 * Real.pi)

/-- `turnCurve` solves the scalar equation with the prescribed initial value. -/
theorem turn_curve {η : ℝ} (hη : 0 < η) (hc : η ≤ cap) (θ₀ ℓ₀ : ℝ) :
    turnCurve η θ₀ ℓ₀ θ₀ = ℓ₀ ∧
    ∀ θ, HasDerivAt (turnCurve η θ₀ ℓ₀) (turnField η θ (turnCurve η θ₀ ℓ₀ θ)) θ :=
  Classical.epsilon_spec (turn_exists hη hc θ₀ ℓ₀)

/-- Uniqueness for the scalar equation: every global solution is the `turnCurve` through any of
its values. -/
theorem turn_unique {η : ℝ} (hη : 0 < η) (hc : η ≤ cap) {ℓ : ℝ → ℝ}
    (hℓ : ∀ θ, HasDerivAt ℓ (turnField η θ (ℓ θ)) θ) (θ₀ : ℝ) :
    ℓ = turnCurve η θ₀ (ℓ θ₀) := by
  obtain ⟨-, hl, -, -⟩ := turn_field hη hc
  obtain ⟨h0, h1⟩ := turn_curve hη hc θ₀ (ℓ θ₀)
  exact ODE_solution_unique_univ (v := turnField η) (s := fun _ => univ) (K := 1)
    (fun θ => (hl θ).lipschitzOnWith) (fun θ => ⟨hℓ θ, mem_univ _⟩)
    (fun θ => ⟨h1 θ, mem_univ _⟩) h0.symm

/-- Lower companion of `turn_contraction`: solutions starting in the strip keep their order, and
their gap shrinks no faster than exp(-50 η (θ - θ₀)), from ∂ℓ(η P / Q) ≥ -50 η. -/
theorem turn_order {η : ℝ} (hη : 0 < η) (hc : η ≤ cap) {ℓ₁ ℓ₂ : ℝ → ℝ}
    (h1 : ∀ θ, HasDerivAt ℓ₁ (turnField η θ (ℓ₁ θ)) θ)
    (h2 : ∀ θ, HasDerivAt ℓ₂ (turnField η θ (ℓ₂ θ)) θ) {θ₀ : ℝ}
    (h10 : ℓ₁ θ₀ ∈ Icc (-Real.log 5) 0) (h20 : ℓ₂ θ₀ ∈ Icc (-Real.log 5) 0)
    (h12 : ℓ₂ θ₀ ≤ ℓ₁ θ₀) :
    ∀ θ, θ₀ ≤ θ → Real.exp (-(50 * η) * (θ - θ₀)) * (ℓ₁ θ₀ - ℓ₂ θ₀) ≤ ℓ₁ θ - ℓ₂ θ := by
  have huniq : ∀ θ₂, ℓ₁ θ₂ = ℓ₂ θ₂ → ℓ₁ = ℓ₂ := fun θ₂ he =>
    (turn_unique hη hc h1 θ₂).trans ((congrArg (turnCurve η θ₂) he).trans
      (turn_unique hη hc h2 θ₂).symm)
  rcases h12.eq_or_lt with heq | hlt
  · intro θ _
    rw [congrFun (huniq θ₀ heq.symm) θ, heq, sub_self, sub_self, mul_zero]
  have hcont : Continuous fun t => ℓ₁ t - ℓ₂ t := continuous_iff_continuousAt.mpr fun t =>
    ((h1 t).continuousAt.sub (h2 t).continuousAt)
  have hs1 := turn_strip hη hc h1 h10
  have hs2 := turn_strip hη hc h2 h20
  have hpos : ∀ θ, θ₀ ≤ θ → 0 < ℓ₁ θ - ℓ₂ θ := by
    intro θ hθ
    by_contra hn
    obtain ⟨θ₂, -, hθ₂⟩ := intermediate_value_Icc' hθ hcont.continuousOn
      ⟨not_lt.mp hn, (sub_pos.mpr hlt).le⟩
    have := congrFun (huniq θ₂ (sub_eq_zero.mp hθ₂)) θ₀
    linarith
  intro θ hθ
  have hF : ∀ t, HasDerivAt (fun t => (ℓ₁ t - ℓ₂ t) * Real.exp (50 * η * (t - θ₀)))
      ((turnField η t (ℓ₁ t) - turnField η t (ℓ₂ t)) * Real.exp (50 * η * (t - θ₀)) +
        (ℓ₁ t - ℓ₂ t) * (Real.exp (50 * η * (t - θ₀)) * (50 * η))) t := by
    intro t
    have hx : HasDerivAt (fun t => 50 * η * (t - θ₀)) (50 * η) t := by
      simpa using ((hasDerivAt_id t).sub_const θ₀).const_mul (50 * η)
    exact ((h1 t).sub (h2 t)).mul ((Real.hasDerivAt_exp _).comp t hx)
  have hmon := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc θ₀ θ)
    (fun t _ => (hF t).continuousAt.continuousWithinAt) (fun t _ => (hF t).hasDerivWithinAt)
    (fun t ht => ?_)
  · have h := hmon ⟨le_rfl, hθ⟩ ⟨hθ, le_rfl⟩ hθ
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at h
    have he : Real.exp (-(50 * η) * (θ - θ₀)) * Real.exp (50 * η * (θ - θ₀)) = 1 := by
      rw [← Real.exp_add, ← Real.exp_zero]; ring_nf
    calc Real.exp (-(50 * η) * (θ - θ₀)) * (ℓ₁ θ₀ - ℓ₂ θ₀)
        ≤ Real.exp (-(50 * η) * (θ - θ₀)) * ((ℓ₁ θ - ℓ₂ θ) * Real.exp (50 * η * (θ - θ₀))) :=
          mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
      _ = (ℓ₁ θ - ℓ₂ θ) * (Real.exp (-(50 * η) * (θ - θ₀)) * Real.exp (50 * η * (θ - θ₀))) := by
          ring
      _ = ℓ₁ θ - ℓ₂ θ := by rw [he, mul_one]
  · rw [interior_Icc] at ht
    have ha := hs1 t ht.1.le
    have hb := hs2 t ht.1.le
    rw [turn_field_eq ha, turn_field_eq hb]
    have hsec := (turn_secant (θ := t) hη hc ha hb (sub_pos.mp (hpos t ht.1.le))).1
    have hp := Real.exp_pos (50 * η * (t - θ₀))
    nlinarith [mul_le_mul_of_nonneg_right hsec hp.le]

/-- Section 3.3: the one-turn map sends the strip into itself and is a contraction there with
rate exp(-π η / 5) < 1. -/
theorem oneTurn_contraction {η : ℝ} (hη : 0 < η) (hc : η ≤ cap) :
    MapsTo (oneTurn η) (Icc (-Real.log 5) 0) (Icc (-Real.log 5) 0) ∧
    ∀ a ∈ Icc (-Real.log 5) 0, ∀ b ∈ Icc (-Real.log 5) 0,
      |oneTurn η a - oneTurn η b| ≤ Real.exp (-(Real.pi * η / 5)) * |a - b| := by
  have h2π : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  refine ⟨fun a ha => ?_, fun a ha b hb => ?_⟩
  · obtain ⟨h0, h1⟩ := turn_curve hη hc 0 a
    exact turn_strip hη hc h1 (by rw [h0]; exact ha) _ h2π
  · obtain ⟨ha0, ha1⟩ := turn_curve hη hc 0 a
    obtain ⟨hb0, hb1⟩ := turn_curve hη hc 0 b
    have h := turn_contraction hη hc ha1 hb1 (by rw [ha0]; exact ha) (by rw [hb0]; exact hb) _
      h2π
    rw [ha0, hb0, show -(η / 10) * (2 * Real.pi - 0) = -(Real.pi * η / 5) by ring] at h
    exact h

/-- Section 3.3, hyperbolic attraction: every difference quotient of the one-turn map on the strip
lies in [exp(-100 π η), exp(-π η / 5)], a compact subinterval of (0, 1). -/
theorem hyperbolic_return {η a b : ℝ} (hη : 0 < η) (hc : η ≤ cap)
    (ha : a ∈ Icc (-Real.log 5) 0) (hb : b ∈ Icc (-Real.log 5) 0) (hab : a ≠ b) :
    Real.exp (-(100 * Real.pi * η)) ≤ (oneTurn η a - oneTurn η b) / (a - b) ∧
      (oneTurn η a - oneTurn η b) / (a - b) ≤ Real.exp (-(Real.pi * η / 5)) := by
  have key : ∀ a b, a ∈ Icc (-Real.log 5) 0 → b ∈ Icc (-Real.log 5) 0 → b < a →
      Real.exp (-(100 * Real.pi * η)) ≤ (oneTurn η a - oneTurn η b) / (a - b) ∧
        (oneTurn η a - oneTurn η b) / (a - b) ≤ Real.exp (-(Real.pi * η / 5)) := by
    intro a b ha hb h
    have hp : 0 < a - b := sub_pos.mpr h
    obtain ⟨ha0, ha1⟩ := turn_curve hη hc 0 a
    obtain ⟨hb0, hb1⟩ := turn_curve hη hc 0 b
    have hlo := turn_order hη hc ha1 hb1 (by rw [ha0]; exact ha) (by rw [hb0]; exact hb)
      (by rw [ha0, hb0]; exact h.le) _ (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    rw [ha0, hb0, show -(50 * η) * (2 * Real.pi - 0) = -(100 * Real.pi * η) by ring] at hlo
    have hhi := (oneTurn_contraction hη hc).2 a ha b hb
    rw [abs_of_pos hp] at hhi
    constructor
    · rw [le_div_iff₀ hp]
      exact hlo
    · rw [div_le_iff₀ hp]
      exact (le_abs_self _).trans hhi
  rcases hab.lt_or_gt with h | h
  · rw [show (oneTurn η a - oneTurn η b) / (a - b) = (oneTurn η b - oneTurn η a) / (b - a) by
      rw [← neg_sub, ← neg_sub b a, neg_div_neg_eq]]
    exact key b a hb ha h
  · exact key a b ha hb h

/-- Proposition 3: the one-turn map has a fixed point in the strip, obtained as in the paper from
`return_fixed_point` applied to s ↦ exp (oneTurn η (log s)) on [1/5, 1]; by the contraction it is
unique. -/
theorem oneTurn_fixed {η : ℝ} (hη : 0 < η) (hc : η ≤ cap) :
    ∃! ℓ, ℓ ∈ Icc (-Real.log 5) 0 ∧ oneTurn η ℓ = ℓ := by
  obtain ⟨hmap, hlip⟩ := oneTurn_contraction hη hc
  have hk : Real.exp (-(Real.pi * η / 5)) < 1 := Real.exp_lt_one_iff.mpr (by
    have := Real.pi_pos
    have : 0 < Real.pi * η / 5 := by positivity
    linarith)
  have hlog : ∀ s ∈ Icc (1 / 5 : ℝ) 1, Real.log s ∈ Icc (-Real.log 5) 0 := by
    intro s hs
    have hs0 : 0 < s := by linarith [hs.1]
    refine ⟨?_, Real.log_nonpos hs0.le hs.2⟩
    rw [← Real.log_inv, inv_eq_one_div]
    exact Real.log_le_log (by norm_num) hs.1
  have hcont : ContinuousOn (oneTurn η) (Icc (-Real.log 5) 0) := by
    refine Metric.continuousOn_iff.mpr fun a ha ε hε => ⟨ε, hε, fun b hb hab => ?_⟩
    rw [Real.dist_eq] at hab ⊢
    calc |oneTurn η b - oneTurn η a| ≤ Real.exp (-(Real.pi * η / 5)) * |b - a| :=
          hlip b hb a ha
      _ ≤ 1 * |b - a| := mul_le_mul_of_nonneg_right hk.le (abs_nonneg _)
      _ < ε := by linarith
  have hf : ContinuousOn (fun s => Real.exp (oneTurn η (Real.log s))) (Icc (1 / 5) 1) := by
    refine Real.continuous_exp.comp_continuousOn (hcont.comp ?_ hlog)
    exact Real.continuousOn_log.mono fun s hs => by
      simp only [mem_compl_iff, mem_singleton_iff]
      linarith [hs.1]
  have hm : MapsTo (fun s => Real.exp (oneTurn η (Real.log s))) (Icc (1 / 5) 1) (Icc (1 / 5) 1) :=
    fun s hs => turn_exp (hmap (hlog s hs))
  obtain ⟨s, hs, hfs⟩ := return_fixed_point _ hf hm
  have hfix : oneTurn η (Real.log s) = Real.log s := by
    have := congrArg Real.log hfs
    rwa [Real.log_exp] at this
  refine ⟨Real.log s, ⟨hlog s hs, hfix⟩, fun b ⟨hb, hbf⟩ => ?_⟩
  have h := hlip b hb (Real.log s) (hlog s hs)
  rw [hbf, hfix] at h
  have h0 : |b - Real.log s| = 0 := le_antisymm (by nlinarith [abs_nonneg (b - Real.log s)])
    (abs_nonneg _)
  linarith [abs_eq_zero.mp h0]

/-- The solution through a fixed point of the one-turn map is 2π-periodic in θ and stays in the
strip for all angles. -/
theorem turn_periodic {η : ℝ} (hη : 0 < η) (hc : η ≤ cap) {ℓ₀ : ℝ}
    (h0 : ℓ₀ ∈ Icc (-Real.log 5) 0) (hfix : oneTurn η ℓ₀ = ℓ₀) :
    Function.Periodic (turnCurve η 0 ℓ₀) (2 * Real.pi) ∧
    ∀ θ, turnCurve η 0 ℓ₀ θ ∈ Icc (-Real.log 5) 0 := by
  obtain ⟨-, -, -, hper⟩ := turn_field hη hc
  obtain ⟨hc0, hc1⟩ := turn_curve hη hc 0 ℓ₀
  have hshift : ∀ θ, HasDerivAt (fun t => turnCurve η 0 ℓ₀ (t + 2 * Real.pi))
      (turnField η θ (turnCurve η 0 ℓ₀ (θ + 2 * Real.pi))) θ := by
    intro θ
    have h := HasDerivAt.comp_add_const θ (2 * Real.pi) (hc1 (θ + 2 * Real.pi))
    rwa [hper θ (turnCurve η 0 ℓ₀ (θ + 2 * Real.pi))] at h
  have hp : Function.Periodic (turnCurve η 0 ℓ₀) (2 * Real.pi) := by
    intro θ
    have he := turn_unique hη hc hshift 0
    simp only [zero_add] at he
    have he2 : turnCurve η 0 (turnCurve η 0 ℓ₀ (2 * Real.pi)) = turnCurve η 0 ℓ₀ := by
      change turnCurve η 0 (oneTurn η ℓ₀) = _
      rw [hfix]
    exact congrFun (he.trans he2) θ
  refine ⟨hp, fun θ => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (-θ / (2 * Real.pi))
  have hθ : 0 ≤ θ + n * (2 * Real.pi) := by
    rw [div_le_iff₀ (by positivity)] at hn
    linarith
  rw [← hp.nat_mul n θ]
  exact turn_strip hη hc hc1 (by rw [hc0]; exact h0) _ hθ

end Clipping
