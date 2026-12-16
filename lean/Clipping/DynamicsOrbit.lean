module

public import Clipping.DynamicsTurn
public import Clipping.TenLoss
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Topology.Order.MonotoneContinuity
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
noncomputable section
namespace Clipping
open Matrix WithLp Set Filter
open scoped Topology NNReal

/-- Time change along a speed function: for a continuous speed m ≤ h ≤ M with m > 0 there is an
increasing bijection ϑ of ℝ with dϑ/dt = h(ϑ), ϑ(0) = θ₀ and ϑ(t) ≥ θ₀ + m t for t ≥ 0. If h is
2π-periodic, one full turn of ϑ takes a fixed time T > 0. -/
theorem angular_time {h : ℝ → ℝ} {m M : ℝ} (hc : Continuous h) (hm : 0 < m)
    (hlo : ∀ θ, m ≤ h θ) (hhi : ∀ θ, h θ ≤ M) (θ₀ : ℝ) :
    ∃ ϑ : ℝ → ℝ, ϑ 0 = θ₀ ∧ StrictMono ϑ ∧ Function.Surjective ϑ ∧
      (∀ t, HasDerivAt ϑ (h (ϑ t)) t) ∧
      (∀ t, 0 ≤ t → θ₀ + m * t ≤ ϑ t) ∧
      (Function.Periodic h (2 * Real.pi) → ∃ T > 0, ∀ t, ϑ (t + T) = ϑ t + 2 * Real.pi) := by
  have hpos : ∀ θ, 0 < h θ := fun θ => lt_of_lt_of_le hm (hlo θ)
  have hM : 0 < M := lt_of_lt_of_le hm ((hlo 0).trans (hhi 0))
  have hgc : Continuous fun θ => (h θ)⁻¹ := hc.inv₀ fun θ => (hpos θ).ne'
  let τ : ℝ → ℝ := fun θ => ∫ φ in θ₀..θ, (h φ)⁻¹
  have hτ : ∀ θ, HasDerivAt τ (h θ)⁻¹ θ := fun θ =>
    (hgc.integral_hasStrictDerivAt θ₀ θ).hasDerivAt
  have hτ0 : τ θ₀ = 0 := intervalIntegral.integral_same
  have hmono : StrictMono τ :=
    strictMono_of_deriv_pos fun θ => by rw [(hτ θ).deriv]; exact inv_pos.mpr (hpos θ)
  have hdiff : Differentiable ℝ τ := fun θ => (hτ θ).differentiableAt
  have hA : Monotone fun θ => τ θ - θ / M := by
    have hd : ∀ θ, HasDerivAt (fun θ => τ θ - θ / M) ((h θ)⁻¹ - 1 / M) θ := fun θ =>
      (hτ θ).sub ((hasDerivAt_id' θ).div_const M)
    refine monotone_of_deriv_nonneg (fun θ => (hd θ).differentiableAt) fun θ => ?_
    rw [(hd θ).deriv, sub_nonneg, one_div]
    exact (inv_le_inv₀ hM (hpos θ)).mpr (hhi θ)
  have hB : Monotone fun θ => θ / m - τ θ := by
    have hd : ∀ θ, HasDerivAt (fun θ => θ / m - τ θ) (1 / m - (h θ)⁻¹) θ := fun θ =>
      ((hasDerivAt_id' θ).div_const m).sub (hτ θ)
    refine monotone_of_deriv_nonneg (fun θ => (hd θ).differentiableAt) fun θ => ?_
    rw [(hd θ).deriv, sub_nonneg, one_div]
    exact (inv_le_inv₀ (hpos θ) hm).mpr (hlo θ)
  have hup : ∀ θ, θ₀ ≤ θ → (θ - θ₀) / M ≤ τ θ := fun θ hθ => by
    have := hA hθ
    simp only [hτ0] at this
    rw [sub_div]
    linarith
  have hdown : ∀ θ, θ ≤ θ₀ → τ θ ≤ (θ - θ₀) / M := fun θ hθ => by
    have := hA hθ
    simp only [hτ0] at this
    rw [sub_div]
    linarith
  have hsurj : Function.Surjective τ := by
    intro t
    have hab : θ₀ - M * |t| ≤ θ₀ + M * |t| := by nlinarith [abs_nonneg t]
    have h1 : τ (θ₀ - M * |t|) ≤ t := by
      have := hdown (θ₀ - M * |t|) (by nlinarith [abs_nonneg t])
      rw [show (θ₀ - M * |t| - θ₀) / M = -|t| by field_simp; ring] at this
      linarith [neg_abs_le t]
    have h2 : t ≤ τ (θ₀ + M * |t|) := by
      have := hup (θ₀ + M * |t|) (by nlinarith [abs_nonneg t])
      rw [show (θ₀ + M * |t| - θ₀) / M = |t| by field_simp; ring] at this
      linarith [le_abs_self t]
    obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc hab hdiff.continuous.continuousOn ⟨h1, h2⟩
    exact ⟨θ, hθ⟩
  let e := StrictMono.orderIsoOfSurjective τ hmono hsurj
  have he1 : ∀ θ, e.symm (τ θ) = θ :=
    StrictMono.orderIsoOfSurjective_symm_apply_self τ hmono hsurj
  have he2 : ∀ t, τ (e.symm t) = t :=
    StrictMono.orderIsoOfSurjective_self_symm_apply τ hmono hsurj
  refine ⟨e.symm, (congrArg e.symm hτ0).symm.trans (he1 θ₀), e.symm.strictMono,
    e.symm.surjective, fun t => ?_, fun t ht => ?_, fun hp => ?_⟩
  · have h := HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt (hτ (e.symm t))
      (inv_ne_zero (hpos _).ne') (Eventually.of_forall he2)
    rwa [inv_inv] at h
  · have h1 : τ (θ₀ + m * t) ≤ t := by
      have := hB (show θ₀ ≤ θ₀ + m * t by nlinarith)
      simp only [hτ0] at this
      rw [add_div, mul_div_cancel_left₀ _ hm.ne'] at this
      linarith
    exact hmono.le_iff_le.mp (h1.trans_eq (he2 t).symm)
  · have hg : Function.Periodic (fun θ => (h θ)⁻¹) (2 * Real.pi) := fun θ => by simp [hp θ]
    have hshift : ∀ θ, τ (θ + 2 * Real.pi) = τ θ + τ (θ₀ + 2 * Real.pi) := fun θ =>
      hg.intervalIntegral_add_eq_add θ₀ θ fun _ _ => hgc.intervalIntegrable _ _
    refine ⟨τ (θ₀ + 2 * Real.pi), ?_, fun t => ?_⟩
    · rw [← hτ0]
      exact hmono (by linarith [Real.pi_pos])
    · rw [← he2 t, ← hshift, he1, he1]

/-- The horizontal unit direction p(θ) = (cos θ, -sin θ, 0); θ increases clockwise. -/
def polarDir (θ : ℝ) : Coord := planeDir (Real.cos θ) (-Real.sin θ)

/-- dp/dθ is the clockwise quarter turn q(θ) of p(θ). -/
theorem polar_deriv (θ : ℝ) :
    HasDerivAt polarDir (planeTurn (Real.cos θ) (-Real.sin θ)) θ := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [polarDir, planeDir, planeTurn] using (Real.hasDerivAt_cos θ)
  · simpa [polarDir, planeDir, planeTurn] using (Real.hasDerivAt_sin θ).fun_neg
  · simpa [polarDir, planeDir, planeTurn] using hasDerivAt_const θ (0 : ℝ)

/-- The angular speed η Q along a curve θ ↦ (θ, ℓ(θ)), with ℓ clamped to the strip, is continuous
and lies between 2η/5 and 21η/50. -/
theorem angular_speed {η : ℝ} (hη : 0 < η) (hc : η ≤ cap) {L : ℝ → ℝ} (hL : Continuous L) :
    Continuous (fun θ => η * driftQ (Real.cos θ) (-Real.sin θ) η
      (Real.exp (max (-Real.log 5) (min (L θ) 0)))) ∧
    ∀ θ, 2 * η / 5 ≤ η * driftQ (Real.cos θ) (-Real.sin θ) η
      (Real.exp (max (-Real.log 5) (min (L θ) 0))) ∧
      η * driftQ (Real.cos θ) (-Real.sin θ) η
        (Real.exp (max (-Real.log 5) (min (L θ) 0))) ≤ 21 * η / 50 := by
  have hcl : ∀ ℓ : ℝ, max (-Real.log 5) (min ℓ 0) ∈ Icc (-Real.log 5) 0 := fun ℓ =>
    ⟨le_max_left _ _, max_le (neg_nonpos.mpr (Real.log_nonneg (by norm_num))) (min_le_right _ _)⟩
  have hω : omega < 0.415 := by rw [omega_eq]; linarith [sqrt_two_bounds.2]
  obtain ⟨-, he3, -, -⟩ := error_bounds hc
  refine ⟨continuous_iff_continuousAt.mpr fun θ => ?_, fun θ => ?_⟩
  · have hQ := (turn_continuous (θ := θ) hη hc (hcl (L θ)).2).2
    have h2 := hQ.comp₂ (g := fun θ : ℝ => θ) (h := fun θ => max (-Real.log 5) (min (L θ) 0))
      continuousAt_id (continuous_const.max (hL.min continuous_const)).continuousAt
    exact (continuousAt_const : ContinuousAt (fun _ : ℝ => η) θ).mul h2
  · obtain ⟨hs1, hs2⟩ := turn_exp (hcl (L θ))
    obtain ⟨-, -, -, hq⟩ := drift_signs hη hc (polar_unit θ) hs1 hs2
    obtain ⟨hQω, -, -⟩ := drift_angular hη hc (polar_unit θ) hs1 hs2
    have hQhi := (abs_le.mp hQω).2
    constructor <;> nlinarith

/-- Section 3.3: a solution ℓ(θ) of the scalar equation dℓ/dθ = η P / Q gives a solution of the
unit flow (doubled time) after the time change dθ/dt = η Q. The curve
t ↦ η e^{ℓ(ϑ t)} p(ϑ t) solves ẋ = F_η(x) whenever ℓ(ϑ t) lies in the strip, and the angle
advances at least at rate 2η/5. -/
theorem planar_lift {η : ℝ} (hη : 0 < η) (hc : η ≤ cap) {L : ℝ → ℝ}
    (hL : ∀ θ, HasDerivAt L (turnField η θ (L θ)) θ) (θ₀ : ℝ) :
    ∃ ϑ : ℝ → ℝ, ϑ 0 = θ₀ ∧ StrictMono ϑ ∧ Function.Surjective ϑ ∧
      (∀ t, 0 ≤ t → θ₀ + 2 * η / 5 * t ≤ ϑ t) ∧
      (∀ t, L (ϑ t) ∈ Icc (-Real.log 5) 0 →
        HasDerivAt (fun t => (η * Real.exp (L (ϑ t))) • polarDir (ϑ t))
          (unitField η ((η * Real.exp (L (ϑ t))) • polarDir (ϑ t))) t) ∧
      (Function.Periodic L (2 * Real.pi) → ∃ T > 0, ∀ t, ϑ (t + T) = ϑ t + 2 * Real.pi) := by
  have hLc : Continuous L := continuous_iff_continuousAt.mpr fun θ => (hL θ).continuousAt
  obtain ⟨hsc, hsb⟩ := angular_speed hη hc hLc
  obtain ⟨ϑ, h0, hmono, hsurj, hd, hlow, hper⟩ := angular_time hsc
    (by positivity : 0 < 2 * η / 5) (fun θ => (hsb θ).1) (fun θ => (hsb θ).2) θ₀
  refine ⟨ϑ, h0, hmono, hsurj, hlow, fun t ht => ?_, fun hp => hper fun θ => ?_⟩
  · set θ := ϑ t with hθ
    have hf : HasDerivAt (fun θ => (η * Real.exp (L θ)) • polarDir θ)
        ((η * Real.exp (L θ)) • planeTurn (Real.cos θ) (-Real.sin θ) +
          (η * (Real.exp (L θ) * turnField η θ (L θ))) • polarDir θ) θ :=
      (((Real.hasDerivAt_exp _).comp θ (hL θ)).const_mul η).smul (polar_deriv θ)
    have h := hf.scomp t (hd t)
    rw [← hθ] at h
    refine h.congr_deriv ?_
    rw [turn_field_eq ht, turnRate, min_eq_left ht.2, max_eq_right ht.1]
    obtain ⟨hs1, hs2⟩ := turn_exp ht
    obtain ⟨-, -, -, hq⟩ := drift_signs hη hc (polar_unit θ) hs1 hs2
    have hq0 : driftQ (Real.cos θ) (-Real.sin θ) η (Real.exp (L θ)) ≠ 0 := by
      intro h0; rw [h0] at hq; norm_num at hq
    rw [polarDir, polar_field (polar_unit θ) hη (Real.exp_pos _), smul_add, smul_smul,
      smul_smul]
    generalize driftP (Real.cos θ) (-Real.sin θ) η (Real.exp (L θ)) = P
    generalize driftQ (Real.cos θ) (-Real.sin θ) η (Real.exp (L θ)) = Q at hq0 ⊢
    generalize Real.exp (L θ) = e
    have e1 : η * Q * (η * (e * (η * P / Q))) = e * η^3 * P := by
      field_simp
    have e2 : η * Q * (η * e) = e * η^2 * Q := by ring
    rw [e1, e2, add_comm]
  · simp only [Real.cos_add_two_pi, Real.sin_add_two_pi, hp θ]

/-- The Euclidean length of c p(θ) is |c|. -/
theorem polar_scale (c θ : ℝ) : length3 (c • polarDir θ) = |c| := by
  have h1 : length3 ((1 : ℝ) • planeDir (Real.cos θ) (-Real.sin θ)) = 1 :=
    polar_length (polar_unit θ) zero_le_one
  rw [one_smul] at h1
  rw [length3, toLp_smul, norm_smul, Real.norm_eq_abs]
  change |c| * length3 (planeDir (Real.cos θ) (-Real.sin θ)) = |c|
  rw [h1, mul_one]

/-- Every point of the annulus has the form η e^ℓ p(θ) with ℓ in the strip [-log 5, 0]. -/
theorem polar_angle {η : ℝ} (hη : 0 < η) {x : Coord} (hx : x ∈ planarAnnulus η) :
    ∃ θ ℓ, ℓ ∈ Icc (-Real.log 5) 0 ∧ x = (η * Real.exp ℓ) • polarDir θ := by
  obtain ⟨h2, hlo, hhi⟩ := hx
  have hr : 0 < length3 x := by linarith [show 0 < η / 5 by positivity]
  obtain ⟨hu, hx'⟩ := polar_point h2 hr
  generalize x 0 / length3 x = u at hu hx'
  generalize x 1 / length3 x = v at hu hx'
  let z : ℂ := ⟨u, -v⟩
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, show u * u + -v * -v = 1 by nlinarith,
      Real.sqrt_one]
  have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hz; norm_num at hz
  have hq : 1 / 5 ≤ length3 x / η := by rw [le_div_iff₀ hη]; linarith
  have hq1 : length3 x / η ≤ 1 := by rw [div_le_iff₀ hη]; linarith
  refine ⟨Complex.arg z, Real.log (length3 x / η),
    ⟨?_, Real.log_nonpos (by positivity) hq1⟩, ?_⟩
  · rw [← Real.log_inv, inv_eq_one_div]
    exact Real.log_le_log (by norm_num) hq
  · rw [Real.exp_log (by positivity), mul_div_cancel₀ _ hη.ne', polarDir, Complex.cos_arg hz0,
      Complex.sin_arg, hz, div_one, div_one, neg_neg]
    exact hx'

/-- Section 3.3, the scalar reduction: let G be a globally Lipschitz field that equals k F_η on the
ball ‖x‖ ≤ η (k > 0). A solution of ẋ = G(x) starting in the annulus is, for all t ≥ 0, of the
form η e^{ℓ(ψ(k t))} p(ψ(k t)), where ℓ solves dℓ/dθ = η P / Q from ℓ₀ in the strip and the
angle ψ grows at least at rate 2η/5. -/
theorem polar_solution {η k : ℝ} {K : ℝ≥0} {G : Coord → Coord} (hη : 0 < η) (hc : η ≤ cap)
    (hk : 0 < k) (hGl : LipschitzWith K G) (hG : ∀ x, length3 x ≤ η → G x = k • unitField η x)
    {γ : ℝ → Coord} (hγ : ∀ t, HasDerivAt γ (G (γ t)) t) (h0 : γ 0 ∈ planarAnnulus η) :
    ∃ θ₀ ℓ₀ : ℝ, ∃ ψ : ℝ → ℝ, ℓ₀ ∈ Icc (-Real.log 5) 0 ∧ ψ 0 = θ₀ ∧
      (∀ u, 0 ≤ u → θ₀ + 2 * η / 5 * u ≤ ψ u) ∧
      ∀ t, 0 ≤ t →
        γ t = (η * Real.exp (turnCurve η θ₀ ℓ₀ (ψ (k * t)))) • polarDir (ψ (k * t)) := by
  obtain ⟨θ₀, ℓ₀, hℓ₀, hx0⟩ := polar_angle hη h0
  obtain ⟨hc0, hc1⟩ := turn_curve hη hc θ₀ ℓ₀
  obtain ⟨ψ, hψ0, hψm, -, hψlow, hψd, -⟩ := planar_lift hη hc hc1 θ₀
  refine ⟨θ₀, ℓ₀, ψ, hℓ₀, hψ0, hψlow, ?_⟩
  generalize turnCurve η θ₀ ℓ₀ = M at hc0 hc1 hψd ⊢
  have hMs : ∀ u, 0 ≤ u → M (ψ u) ∈ Icc (-Real.log 5) 0 := fun u hu =>
    turn_strip hη hc hc1 (by rw [hc0]; exact hℓ₀) _ (hψ0 ▸ hψm.monotone hu)
  have hβ : ∀ u, 0 ≤ u →
      HasDerivAt (fun u => (η * Real.exp (M (ψ (k * u)))) • polarDir (ψ (k * u)))
        (G ((η * Real.exp (M (ψ (k * u)))) • polarDir (ψ (k * u)))) u := by
    intro u hu
    have hku : 0 ≤ k * u := mul_nonneg hk.le hu
    have h1 := (hψd (k * u) (hMs _ hku)).scomp u ((hasDerivAt_id' u).const_mul k)
    refine h1.congr_deriv ?_
    obtain ⟨-, hs2⟩ := turn_exp (hMs _ hku)
    rw [mul_one, hG _ (by rw [polar_scale, abs_of_pos (by positivity)]; nlinarith)]
  intro t ht
  have hcont : ContinuousOn γ (Icc 0 t) := fun u _ => (hγ u).continuousAt.continuousWithinAt
  have heq := ODE_solution_unique (v := fun _ => G) (K := K) (fun _ => hGl) hcont
    (fun u _ => (hγ u).hasDerivWithinAt)
    (fun u hu => (hβ u hu.1).continuousAt.continuousWithinAt)
    (fun u hu => (hβ u hu.1).hasDerivWithinAt)
    (by simp only [mul_zero, hψ0, hc0]; exact hx0) ⟨ht, le_rfl⟩
  exact heq

/-- Proposition 3, forward invariance for every globally Lipschitz field G equal to k F_η on the
ball ‖x‖ ≤ η (k > 0); this covers the clipped flows at any cap c ≤ 1/2 and the flow with losses
multiplied by 2c. -/
theorem annulus_forward {η k : ℝ} {K : ℝ≥0} {G : Coord → Coord} (hη : 0 < η) (hc : η ≤ cap)
    (hk : 0 < k) (hGl : LipschitzWith K G) (hG : ∀ x, length3 x ≤ η → G x = k • unitField η x)
    {γ : ℝ → Coord} (hγ : ∀ t, HasDerivAt γ (G (γ t)) t) (h0 : γ 0 ∈ planarAnnulus η) :
    ∀ t, 0 ≤ t → γ t ∈ planarAnnulus η := by
  obtain ⟨θ₀, ℓ₀, ψ, hℓ₀, -, hψlow, hrep⟩ := polar_solution hη hc hk hGl hG hγ h0
  obtain ⟨hc0, hc1⟩ := turn_curve hη hc θ₀ ℓ₀
  intro t ht
  have hθ := hψlow _ (mul_nonneg hk.le ht)
  have hp : 0 ≤ 2 * η / 5 * (k * t) := mul_nonneg (by positivity) (mul_nonneg hk.le ht)
  have hM := turn_strip hη hc hc1 (by rw [hc0]; exact hℓ₀) (ψ (k * t)) (by linarith)
  obtain ⟨hs1, hs2⟩ := turn_exp hM
  rw [hrep t ht]
  refine ⟨by simp [polarDir, planeDir], ?_, ?_⟩
  · rw [polar_scale, abs_of_pos (by positivity)]
    nlinarith
  · rw [polar_scale, abs_of_pos (by positivity)]
    nlinarith

/-- Proposition 3, periodic orbit and hyperbolic attraction (unit flow, doubled time): the unit
flow ẋ = F_η(x) has a periodic solution in the annulus with minimal period T > 0. For every k > 0
and every globally Lipschitz field G equal to k F_η on the ball ‖x‖ ≤ η, each solution of
ẋ = G(x) starting in the annulus approaches the orbit: its distance to the orbit is at most
η log 5 exp(-η² k t / 25). -/
theorem attract_orbit {η : ℝ} (hη : 0 < η) (hc : η ≤ cap) :
    ∃ γs : ℝ → Coord, ∃ T > 0, (∀ t, HasDerivAt γs (unitField η (γs t)) t) ∧
      Function.Periodic γs T ∧ (∀ t, γs t ∈ planarAnnulus η) ∧ (∀ t ∈ Ioo 0 T, γs t ≠ γs 0) ∧
      ∀ (k : ℝ) (K : ℝ≥0) (G : Coord → Coord), 0 < k → LipschitzWith K G →
        (∀ x, length3 x ≤ η → G x = k • unitField η x) →
        ∀ γ : ℝ → Coord, (∀ t, HasDerivAt γ (G (γ t)) t) → γ 0 ∈ planarAnnulus η →
        ∀ t, 0 ≤ t → ∃ s,
          length3 (γ t - γs s) ≤ η * Real.log 5 * Real.exp (-(η ^ 2 * k * t / 25)) := by
  obtain ⟨ℓ, ⟨hs, hfix⟩, -⟩ := oneTurn_fixed hη hc
  obtain ⟨hper, hstrip⟩ := turn_periodic hη hc hs hfix
  obtain ⟨-, hL⟩ := turn_curve hη hc 0 ℓ
  generalize turnCurve η 0 ℓ = L at hper hstrip hL
  obtain ⟨ϑ, h0, hmono, hsurj, -, hd, hT⟩ := planar_lift hη hc hL 0
  obtain ⟨T, hT0, hTp⟩ := hT hper
  refine ⟨fun t => (η * Real.exp (L (ϑ t))) • polarDir (ϑ t), T, hT0,
    fun t => hd t (hstrip _), fun t => ?_, fun t => ?_, fun t ht => ?_, ?_⟩
  · simp only [hTp, hper (ϑ t), polarDir, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · obtain ⟨hs1, hs2⟩ := turn_exp (hstrip (ϑ t))
    have hlen : length3 ((η * Real.exp (L (ϑ t))) • polarDir (ϑ t)) =
        η * Real.exp (L (ϑ t)) :=
      polar_length (polar_unit (ϑ t)) (by positivity)
    refine ⟨by simp [polarDir, planeDir], ?_, ?_⟩
    · show η / 5 ≤ length3 ((η * Real.exp (L (ϑ t))) • polarDir (ϑ t))
      rw [hlen]; nlinarith
    · show length3 ((η * Real.exp (L (ϑ t))) • polarDir (ϑ t)) ≤ η
      rw [hlen]; nlinarith
  · intro he
    have hϑT : ϑ T = 2 * Real.pi := by rw [← zero_add T, hTp, h0, zero_add]
    have h1 : 0 < ϑ t := h0 ▸ hmono ht.1
    have h2 : ϑ t < 2 * Real.pi := hϑT ▸ hmono ht.2
    have e0 : ((η * Real.exp (L (ϑ t))) • polarDir (ϑ t)) 0 =
        ((η * Real.exp (L (ϑ 0))) • polarDir (ϑ 0)) 0 := congrFun he 0
    have e1 : ((η * Real.exp (L (ϑ t))) • polarDir (ϑ t)) 1 =
        ((η * Real.exp (L (ϑ 0))) • polarDir (ϑ 0)) 1 := congrFun he 1
    simp only [Pi.smul_apply, smul_eq_mul, polarDir, planeDir, Matrix.cons_val_zero,
      Matrix.cons_val_one, h0, Real.cos_zero, Real.sin_zero, neg_zero, mul_zero,
      mul_one] at e0 e1
    have hr : 0 < η * Real.exp (L (ϑ t)) := by positivity
    have hr0 : 0 < η * Real.exp (L 0) := by positivity
    have hsin : Real.sin (ϑ t) = 0 := by
      rcases mul_eq_zero.mp e1 with h | h
      · linarith
      · linarith
    have hcos : 0 < Real.cos (ϑ t) := by
      by_contra hn
      nlinarith [not_lt.mp hn]
    have hc1 : Real.cos (ϑ t) = 1 := by
      have := Real.cos_sq_add_sin_sq (ϑ t)
      rw [hsin] at this
      nlinarith
    have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) h2).mp hc1
    linarith
  · intro k K G hk hGl hG γ hγ hγ0 t ht
    obtain ⟨θ₀, ℓ₀, ψ, hℓ₀, hψ0, hψlow, hrep⟩ := polar_solution hη hc hk hGl hG hγ hγ0
    obtain ⟨hc0, hc1⟩ := turn_curve hη hc θ₀ ℓ₀
    generalize turnCurve η θ₀ ℓ₀ = M at hc0 hc1 hrep
    have hkt : 0 ≤ k * t := mul_nonneg hk.le ht
    have hθ := hψlow _ hkt
    obtain ⟨s, hs⟩ := hsurj (ψ (k * t))
    refine ⟨s, ?_⟩
    rw [hrep t ht]
    show length3 (_ - (η * Real.exp (L (ϑ s))) • polarDir (ϑ s)) ≤ _
    have hθ₀ : θ₀ ≤ ψ (k * t) := by nlinarith
    have hM := turn_strip hη hc hc1 (by rw [hc0]; exact hℓ₀) _ hθ₀
    have hcon := turn_contraction hη hc hc1 hL (by rw [hc0]; exact hℓ₀) (hstrip θ₀) _ hθ₀
    generalize ψ (k * t) = θ at hs hθ hθ₀ hM hcon ⊢
    rw [hs, ← sub_smul, polar_scale, ← mul_sub, abs_mul, abs_of_pos hη, mul_assoc]
    have hexp : ∀ a b : ℝ, a ≤ b → b ≤ 0 → Real.exp b - Real.exp a ≤ b - a := by
      intro a b hab hb
      have h1 := Real.add_one_le_exp (a - b)
      have h2 : Real.exp a = Real.exp b * Real.exp (a - b) := by
        rw [← Real.exp_add]; ring_nf
      have h3 : Real.exp b ≤ 1 := Real.exp_le_one_iff.mpr hb
      have h4 : Real.exp (a - b) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      rw [h2]
      nlinarith [Real.exp_pos b]
    have hlip : |Real.exp (M θ) - Real.exp (L θ)| ≤ |M θ - L θ| := by
      rcases le_total (M θ) (L θ) with h | h
      · have := hexp _ _ h (hstrip θ).2
        have hm := Real.exp_le_exp.mpr h
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
      · have := hexp _ _ h hM.2
        have hm := Real.exp_le_exp.mpr h
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
    have hd0 : |M θ₀ - L θ₀| ≤ Real.log 5 := by
      rw [hc0, abs_le]
      constructor <;> linarith [hℓ₀.1, hℓ₀.2, (hstrip θ₀).1, (hstrip θ₀).2]
    have hrate : Real.exp (-(η / 10) * (θ - θ₀)) ≤ Real.exp (-(η ^ 2 * k * t / 25)) := by
      apply Real.exp_le_exp.mpr
      have : 2 * η / 5 * (k * t) ≤ θ - θ₀ := by linarith
      nlinarith
    have hfin : |M θ - L θ| ≤ Real.log 5 * Real.exp (-(η ^ 2 * k * t / 25)) := by
      calc |M θ - L θ| ≤ Real.exp (-(η / 10) * (θ - θ₀)) * |M θ₀ - L θ₀| := hcon
        _ ≤ Real.exp (-(η ^ 2 * k * t / 25)) * Real.log 5 :=
          mul_le_mul hrate hd0 (abs_nonneg _) (Real.exp_pos _).le
        _ = _ := mul_comm _ _
    exact mul_le_mul_of_nonneg_left (hlip.trans hfin) hη.le

/-- A periodic curve δ that approaches the closed orbit of a continuous periodic curve γs at an
exponential rate lies on that orbit. -/
theorem attract_closed {γs δ : ℝ → Coord} {T T' C a : ℝ} (hT : 0 < T) (hT' : 0 < T')
    (ha : 0 < a) (hc : Continuous γs) (hp : Function.Periodic γs T)
    (hδ : Function.Periodic δ T')
    (hb : ∀ t, 0 ≤ t → ∃ s, length3 (δ t - γs s) ≤ C * Real.exp (-(a * t))) :
    ∀ t, δ t ∈ range γs := by
  have hclosed : IsClosed (range γs) := by
    rw [← hp.image_Icc hT 0]
    exact (isCompact_Icc.image hc).isClosed
  intro t
  rw [← hclosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have h1 : Tendsto (fun n : ℕ => t + (n : ℝ) * T') atTop atTop :=
    tendsto_atTop_add_const_left _ t (tendsto_natCast_atTop_atTop.atTop_mul_const hT')
  have h2 : Tendsto (fun n : ℕ => -(a * (t + (n : ℝ) * T'))) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (h1.const_mul_atTop ha)
  have hlim : Tendsto (fun n : ℕ => C * Real.exp (-(a * (t + (n : ℝ) * T')))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp h2).const_mul C
  obtain ⟨n, hn0, hnε⟩ :=
    ((h1.eventually_ge_atTop 0).and (hlim.eventually (gt_mem_nhds hε))).exists
  obtain ⟨s, hs⟩ := hb _ hn0
  refine ⟨γs s, mem_range_self s, ?_⟩
  rw [dist_eq_norm, ← hδ.nat_mul n t]
  have hnorm : ‖δ (t + n * T') - γs s‖ ≤ length3 (δ (t + n * T') - γs s) :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      PiLp.norm_apply_le (toLp 2 (δ (t + n * T') - γs s)) i
  linarith

/-- On the ball ‖x‖ ≤ η every gradient is saturated at any cap c ≤ 1/2, so the clipped field is
c times the unit field. -/
theorem planar_saturated {η c : ℝ} (hη : 0 ≤ η) (hc : η ≤ cap) (hc1 : c ≤ 1 / 2)
    (x : Coord) (hx : length3 x ≤ η) : clippedField c η x = c • unitField η x := by
  symm
  unfold clippedField unitField descent
  rw [smul_comm c, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  dsimp only
  rw [max_eq_right (hc1.trans (all_saturated hη hc x hx p).le), smul_smul, div_eq_mul_inv]

/-- The descent field -G of equation (1) for the eight losses multiplied by 2c, with equal
weights 1/8 and cap c. -/
def flowCapField (c η : ℝ) (x : Coord) : Coord :=
  -(weightedField (fun _ : Frame => (1 / 8 : ℝ)) c
    (fun p (v : V ℝ) => (2 * c) • toLp 2 (sampleGrad η p (ofLp v))) (toLp 2 x)).ofLp

/-- Section 3.4, cap: multiplying the eight losses by 2c turns the cap-1/2 field into the cap-c
field, C_c(2c g) = 2c C_{1/2}(g), so the flow at cap c is the flow at cap 1/2 run 2c times as
fast. -/
theorem flow_cap_scale {c : ℝ} (hc : 0 < c) (η : ℝ) (x : Coord) :
    flowCapField c η x = (2 * c) • clippedField (1 / 2) η x := by
  simp only [flowCapField, weightedField, cap_scale hc]
  simp only [clippedField, descent, clip, length3, ofLp_sum, ofLp_smul, ← Finset.smul_sum]
  module

/-- Proposition 3 at any cap c > 0: the flow of equation (1) for the eight losses multiplied by
2c has a nonconstant periodic solution γ with minimal period T inside the annulus. For c ≤ 1/2
the same curve also solves the flow of the unscaled eight losses at cap c. The orbit attracts:
every solution of either flow starting in the annulus comes within
η log 5 exp(-η² c t / 25) of it at time t ≥ 0, and every periodic solution starting in the
annulus runs along it. -/
theorem orbit_exists {η c : ℝ} (hη : 0 < η) (hc : η ≤ cap) (hc0 : 0 < c) :
    ∃ γ : ℝ → Coord, ∃ T > 0, (∀ t, HasDerivAt γ (flowCapField c η (γ t)) t) ∧
      (c ≤ 1 / 2 → ∀ t, HasDerivAt γ (clippedField c η (γ t)) t) ∧
      Function.Periodic γ T ∧ (∀ t, γ t ∈ planarAnnulus η) ∧ (∀ t ∈ Ioo 0 T, γ t ≠ γ 0) ∧
      ∀ δ : ℝ → Coord, ((∀ t, HasDerivAt δ (flowCapField c η (δ t)) t) ∨
          (c ≤ 1 / 2 ∧ ∀ t, HasDerivAt δ (clippedField c η (δ t)) t)) →
        δ 0 ∈ planarAnnulus η →
        (∀ t, 0 ≤ t → ∃ s,
          length3 (δ t - γ s) ≤ η * Real.log 5 * Real.exp (-(η ^ 2 * c * t / 25))) ∧
        ∀ T' > 0, Function.Periodic δ T' → ∀ t, δ t ∈ range γ := by
  obtain ⟨γ, T, hT, hd, hp, hA, hmin, hatt⟩ := attract_orbit hη hc
  have hd' := flow_rescale hd c
  have hlen : ∀ t, length3 (γ (c * t)) ≤ η := fun t => (hA _).2.2
  have hcap : ∀ x, length3 x ≤ η → flowCapField c η x = c • unitField η x := fun x hx => by
    rw [flow_cap_scale hc0, ← saturated_rescaling hη.le hc x hx, smul_smul, mul_comm c 2]
  refine ⟨fun t => γ (c * t), T / c, div_pos hT hc0, fun t => (hd' t).congr_deriv ?_,
    fun h1 t => (hd' t).congr_deriv ?_, fun t => ?_, fun t => hA _, fun t ht => ?_,
    fun δ hδ h0 => ?_⟩
  · rw [hcap _ (hlen t)]
  · rw [planar_saturated hη.le hc h1 _ (hlen t)]
  · simp only [mul_add, mul_div_cancel₀ _ hc0.ne', hp _]
  · have h2 := ht.2
    rw [lt_div_iff₀ hc0] at h2
    show γ (c * t) ≠ γ (c * 0)
    rw [mul_zero]
    exact hmin (c * t) ⟨mul_pos hc0 ht.1, by linarith⟩
  obtain ⟨K, G, hGl, hG, hδG⟩ : ∃ (K : ℝ≥0) (G : Coord → Coord), LipschitzWith K G ∧
      (∀ x, length3 x ≤ η → G x = c • unitField η x) ∧ ∀ t, HasDerivAt δ (G (δ t)) t := by
    rcases hδ with h | ⟨h1, h⟩
    · obtain ⟨K, hK⟩ := (flow_eight_lipschitz (c := 1 / 2) (by norm_num) η).1
      have he : flowCapField c η = fun x => (2 * c) • clippedField (1 / 2) η x :=
        funext (flow_cap_scale hc0 η)
      have hl : LipschitzWith (‖2 * c‖₊ * K) (flowCapField c η) := by
        rw [he]
        exact (lipschitzWith_smul (2 * c)).comp hK
      exact ⟨_, flowCapField c η, hl, hcap, h⟩
    · obtain ⟨K, hK⟩ := (flow_eight_lipschitz hc0 η).1
      exact ⟨K, clippedField c η, hK, planar_saturated hη.le hc h1, h⟩
  have hb := hatt c K G hc0 hGl hG δ hδG h0
  have hγc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  refine ⟨fun t ht => ?_, fun T' hT' hper t => ?_⟩
  · obtain ⟨s, hs⟩ := hb t ht
    refine ⟨s / c, ?_⟩
    show length3 (δ t - γ (c * (s / c))) ≤ _
    rw [mul_div_cancel₀ _ hc0.ne']
    exact hs
  · have hb' : ∀ t, 0 ≤ t → ∃ s, length3 (δ t - γ s) ≤
        η * Real.log 5 * Real.exp (-(η ^ 2 * c / 25 * t)) := fun t ht => by
      obtain ⟨s, hs⟩ := hb t ht
      exact ⟨s, by rw [show η ^ 2 * c / 25 * t = η ^ 2 * c * t / 25 by ring]; exact hs⟩
    obtain ⟨s, hs⟩ := attract_closed hT hT' (by positivity) hγc hp hper hb' t
    refine ⟨s / c, ?_⟩
    show γ (c * (s / c)) = δ t
    rw [mul_div_cancel₀ _ hc0.ne']
    exact hs

/-- Section 3.3, multiplier formula: at every ℓ₀ of the strip the one-turn map has derivative
(within the strip) exp(∫₀^{2π} ∂ℓ(η P / Q)(θ, ℓ(θ)) dθ) along the solution ℓ through ℓ₀, and the
exponent lies in [-100 π η, -π η / 5], so the multiplier lies in (0, 1). -/
theorem hyperbolic_multiplier {η ℓ₀ : ℝ} (hη : 0 < η) (hc : η ≤ cap)
    (h0 : ℓ₀ ∈ Icc (-Real.log 5) 0) :
    HasDerivWithinAt (oneTurn η)
      (Real.exp (∫ θ in (0)..(2 * Real.pi), deriv (turnRate η θ) (turnCurve η 0 ℓ₀ θ)))
      (Icc (-Real.log 5) 0) ℓ₀ ∧
    -(100 * Real.pi * η) ≤
      ∫ θ in (0)..(2 * Real.pi), deriv (turnRate η θ) (turnCurve η 0 ℓ₀ θ) ∧
    ∫ θ in (0)..(2 * Real.pi), deriv (turnRate η θ) (turnCurve η 0 ℓ₀ θ) ≤
      -(Real.pi * η / 5) := by
  obtain ⟨hL0, hL⟩ := turn_curve hη hc 0 ℓ₀
  obtain ⟨-, -, hcont2, -⟩ := turn_field hη hc
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hcv : ∀ b, Continuous (turnCurve η 0 b) := fun b =>
    continuous_iff_continuousAt.mpr fun θ => ((turn_curve hη hc 0 b).2 θ).continuousAt
  have hne : ∀ b, b ≠ ℓ₀ → ∀ θ, turnCurve η 0 b θ ≠ turnCurve η 0 ℓ₀ θ := by
    intro b hb θ he
    have h1 := turn_unique hη hc (turn_curve hη hc 0 b).2 θ
    have h2 := turn_unique hη hc hL θ
    rw [he] at h1
    have := congrFun (h1.trans h2.symm) 0
    rw [(turn_curve hη hc 0 b).1, hL0] at this
    exact hb this
  have hsec : ∀ θ a b, a ∈ Icc (-Real.log 5) 0 → b ∈ Icc (-Real.log 5) 0 → a ≠ b →
      -(50 * η) ≤ (turnRate η θ a - turnRate η θ b) / (a - b) ∧
        (turnRate η θ a - turnRate η θ b) / (a - b) ≤ -(η / 10) := by
    have key : ∀ θ a b, a ∈ Icc (-Real.log 5) 0 → b ∈ Icc (-Real.log 5) 0 → b < a →
        -(50 * η) ≤ (turnRate η θ a - turnRate η θ b) / (a - b) ∧
          (turnRate η θ a - turnRate η θ b) / (a - b) ≤ -(η / 10) := by
      intro θ a b ha hb h
      obtain ⟨h1, h2⟩ := turn_secant (θ := θ) hη hc ha hb h
      have hp : 0 < a - b := sub_pos.mpr h
      exact ⟨(le_div_iff₀ hp).mpr h1, (div_le_iff₀ hp).mpr h2⟩
    intro θ a b ha hb hab
    rcases hab.lt_or_gt with h | h
    · rw [show (turnRate η θ a - turnRate η θ b) / (a - b) =
        (turnRate η θ b - turnRate η θ a) / (b - a) by
          rw [← neg_sub, ← neg_sub b a, neg_div_neg_eq]]
      exact key θ b a hb ha h
    · exact key θ a b ha hb h
  let A : ℝ → ℝ → ℝ := fun b θ =>
    (turnField η θ (turnCurve η 0 b θ) - turnField η θ (turnCurve η 0 ℓ₀ θ)) /
      (turnCurve η 0 b θ - turnCurve η 0 ℓ₀ θ)
  have hAc : ∀ b, b ≠ ℓ₀ → Continuous (A b) := by
    intro b hb
    have hf : ∀ c, Continuous fun θ => turnField η θ (turnCurve η 0 c θ) := fun c =>
      hcont2.comp₂ continuous_id' (hcv c)
    exact ((hf b).sub (hf ℓ₀)).div ((hcv b).sub (hcv ℓ₀)) fun θ =>
      sub_ne_zero.mpr (hne b hb θ)
  have hslope : ∀ b ∈ Icc (-Real.log 5) 0, b ≠ ℓ₀ →
      slope (oneTurn η) ℓ₀ b = Real.exp (∫ θ in (0)..(2 * Real.pi), A b θ) := by
    intro b hbS hb
    obtain ⟨hb0, hb1⟩ := turn_curve hη hc 0 b
    have hD : ∀ θ, HasDerivAt (fun θ => Real.log (turnCurve η 0 b θ - turnCurve η 0 ℓ₀ θ))
        (A b θ) θ := fun θ => ((hb1 θ).sub (hL θ)).log (sub_ne_zero.mpr (hne b hb θ))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hD θ)
      ((hAc b hb).intervalIntegrable 0 (2 * Real.pi)), Real.exp_sub,
      Real.exp_log_eq_abs (sub_ne_zero.mpr (hne b hb _)),
      Real.exp_log_eq_abs (sub_ne_zero.mpr (hne b hb _)), hb0, hL0, slope_def_field]
    unfold oneTurn
    rcases hb.lt_or_gt with h | h
    · have ho := turn_order hη hc hL hb1 (by rw [hL0]; exact h0) (by rw [hb0]; exact hbS)
        (by rw [hL0, hb0]; exact h.le) _ hpi
      rw [hL0, hb0] at ho
      have hpos : 0 < turnCurve η 0 ℓ₀ (2 * Real.pi) - turnCurve η 0 b (2 * Real.pi) :=
        lt_of_lt_of_le (mul_pos (Real.exp_pos _) (sub_pos.mpr h)) ho
      rw [abs_of_neg (by linarith), abs_of_neg (sub_neg.mpr h), neg_div_neg_eq]
    · have ho := turn_order hη hc hb1 hL (by rw [hb0]; exact hbS) (by rw [hL0]; exact h0)
        (by rw [hL0, hb0]; exact h.le) _ hpi
      rw [hL0, hb0] at ho
      have hpos : 0 < turnCurve η 0 b (2 * Real.pi) - turnCurve η 0 ℓ₀ (2 * Real.pi) :=
        lt_of_lt_of_le (mul_pos (Real.exp_pos _) (sub_pos.mpr h)) ho
      rw [abs_of_pos hpos, abs_of_pos (sub_pos.mpr h)]
  have hev : ∀ᶠ b in 𝓝[Icc (-Real.log 5) 0 \ {ℓ₀}] ℓ₀, b ∈ Icc (-Real.log 5) 0 \ {ℓ₀} :=
    self_mem_nhdsWithin
  have hDCT : Tendsto (fun b => ∫ θ in (0)..(2 * Real.pi), A b θ)
      (𝓝[Icc (-Real.log 5) 0 \ {ℓ₀}] ℓ₀)
      (𝓝 (∫ θ in (0)..(2 * Real.pi), deriv (turnRate η θ) (turnCurve η 0 ℓ₀ θ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => 50 * η) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [hev] with b hb
      exact (hAc b hb.2).aestronglyMeasurable
    · filter_upwards [hev] with b hb
      refine Eventually.of_forall fun θ hθ => ?_
      rw [uIoc_of_le hpi] at hθ
      obtain ⟨hb0, hb1⟩ := turn_curve hη hc 0 b
      have ha := turn_strip hη hc hb1 (by rw [hb0]; exact hb.1) θ hθ.1.le
      have hl := turn_strip hη hc hL (by rw [hL0]; exact h0) θ hθ.1.le
      show ‖(turnField η θ (turnCurve η 0 b θ) - turnField η θ (turnCurve η 0 ℓ₀ θ)) /
        (turnCurve η 0 b θ - turnCurve η 0 ℓ₀ θ)‖ ≤ 50 * η
      rw [turn_field_eq ha, turn_field_eq hl, Real.norm_eq_abs, abs_le]
      obtain ⟨h1, h2⟩ := hsec θ _ _ ha hl (hne b hb.2 θ)
      constructor <;> linarith
    · refine Eventually.of_forall fun θ hθ => ?_
      rw [uIoc_of_le hpi] at hθ
      have hl := turn_strip hη hc hL (by rw [hL0]; exact h0) θ hθ.1.le
      obtain ⟨d, hd, -⟩ := turn_slope (θ := θ) hη hc hl
      rw [hd.deriv]
      have hg : Tendsto (fun b => turnCurve η 0 b θ) (𝓝[Icc (-Real.log 5) 0 \ {ℓ₀}] ℓ₀)
          (𝓝[≠] (turnCurve η 0 ℓ₀ θ)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · rw [Metric.tendsto_nhds]
          intro ε hε
          filter_upwards [hev, nhdsWithin_le_nhds (Metric.ball_mem_nhds ℓ₀ hε)] with b hb hbε
          obtain ⟨hb0, hb1⟩ := turn_curve hη hc 0 b
          have hcon := turn_contraction hη hc hb1 hL (by rw [hb0]; exact hb.1)
            (by rw [hL0]; exact h0) θ hθ.1.le
          rw [hb0, hL0] at hcon
          rw [Real.dist_eq]
          have he1 : Real.exp (-(η / 10) * (θ - 0)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [hθ.1])
          calc |turnCurve η 0 b θ - turnCurve η 0 ℓ₀ θ|
              ≤ Real.exp (-(η / 10) * (θ - 0)) * |b - ℓ₀| := hcon
            _ ≤ 1 * |b - ℓ₀| := mul_le_mul_of_nonneg_right he1 (abs_nonneg _)
            _ < ε := by rw [one_mul, ← Real.dist_eq]; exact hbε
        · filter_upwards [hev] with b hb
          exact hne b hb.2 θ
      refine (hd.tendsto_slope.comp hg).congr' ?_
      filter_upwards [hev] with b hb
      obtain ⟨hb0, hb1⟩ := turn_curve hη hc 0 b
      have ha := turn_strip hη hc hb1 (by rw [hb0]; exact hb.1) θ hθ.1.le
      show slope (turnRate η θ) (turnCurve η 0 ℓ₀ θ) (turnCurve η 0 b θ) =
        (turnField η θ (turnCurve η 0 b θ) - turnField η θ (turnCurve η 0 ℓ₀ θ)) /
          (turnCurve η 0 b θ - turnCurve η 0 ℓ₀ θ)
      rw [slope_def_field, turn_field_eq ha, turn_field_eq hl]
  have hderiv : HasDerivWithinAt (oneTurn η)
      (Real.exp (∫ θ in (0)..(2 * Real.pi), deriv (turnRate η θ) (turnCurve η 0 ℓ₀ θ)))
      (Icc (-Real.log 5) 0) ℓ₀ := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    refine ((Real.continuous_exp.tendsto _).comp hDCT).congr' ?_
    filter_upwards [hev] with b hb
    exact (hslope b hb.1 hb.2).symm
  have hNe : (𝓝[Icc (-Real.log 5) 0 \ {ℓ₀}] ℓ₀).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    have hl5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
    rcases h0.2.lt_or_eq with hlt | heq
    · have hsub : Ioc ℓ₀ 0 ⊆ Icc (-Real.log 5) 0 \ {ℓ₀} := fun x hx =>
        ⟨⟨by linarith [h0.1, hx.1], hx.2⟩, ne_of_gt hx.1⟩
      refine closure_mono hsub ?_
      rw [closure_Ioc hlt.ne]
      exact ⟨le_rfl, hlt.le⟩
    · have hsub : Ico (-Real.log 5) 0 ⊆ Icc (-Real.log 5) 0 \ {ℓ₀} := fun x hx =>
        ⟨⟨hx.1, hx.2.le⟩, by rw [heq]; exact ne_of_lt hx.2⟩
      refine closure_mono hsub ?_
      rw [closure_Ico (by linarith), heq]
      exact ⟨by linarith, le_rfl⟩
  have hbd : ∀ᶠ b in 𝓝[Icc (-Real.log 5) 0 \ {ℓ₀}] ℓ₀,
      -(100 * Real.pi * η) ≤ ∫ θ in (0)..(2 * Real.pi), A b θ ∧
        ∫ θ in (0)..(2 * Real.pi), A b θ ≤ -(Real.pi * η / 5) := by
    filter_upwards [hev] with b hb
    have hr := hyperbolic_return hη hc hb.1 h0 hb.2
    rw [← slope_def_field, hslope b hb.1 hb.2, Real.exp_le_exp, Real.exp_le_exp] at hr
    exact hr
  exact ⟨hderiv, ge_of_tendsto hDCT (hbd.mono fun _ h => h.1),
    le_of_tendsto hDCT (hbd.mono fun _ h => h.2)⟩

end Clipping
