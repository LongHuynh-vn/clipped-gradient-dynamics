module

public import Clipping.Hyperbolic

@[expose] public section
noncomputable section
namespace Clipping
open Matrix WithLp Set Filter Polynomial
open scoped Topology NNReal

/-!
# Return map in the plane and the spectrum of the time-T map

For a field G that equals k (F_η - η² κ x) on the annulus (k > 0, κ a small shift; κ = 0 is the
eight-loss field), the solution through η e^ℓ p(0) returns to the positive first axis after the
explicit time `returnTime k η κ ℓ` = (1/k) ∫₀^{2π} dθ / (η Q), at the point η e^{ℓ'} p(0) with
ℓ' the value of the shifted one-turn map at ℓ. The return time is Lipschitz in ℓ on the strip.
Combined with the joint derivative of the flow, this gives the planar eigenvalue of the time-T map
at a fixed point of the one-turn map: it is the derivative of the one-turn map.
-/

/-- The angular speed η Q(θ, e^{ℓ(θ)}) along the solution ℓ of the shifted scalar equation with
ℓ(0) = ℓ₀, with ℓ clamped to the strip. -/
def shiftSpeed (η : ℝ) (κ : ℝ → ℝ) (ℓ₀ θ : ℝ) : ℝ :=
  η * driftQ (Real.cos θ) (-Real.sin θ) η
    (Real.exp (max (-Real.log 5) (min (shiftCurve η κ 0 ℓ₀ θ) 0)))

/-- The return time (1/k) ∫₀^{2π} dθ / (η Q(θ, e^{ℓ(θ)})) of one full turn for the field
k (F_η - η² κ x), along the solution ℓ of the shifted scalar equation with ℓ(0) = ℓ₀. -/
def returnTime (k η : ℝ) (κ : ℝ → ℝ) (ℓ₀ : ℝ) : ℝ :=
  (∫ θ in (0)..(2 * Real.pi), (shiftSpeed η κ ℓ₀ θ)⁻¹) / k

/-- The point η e^ℓ p(0) = (η e^ℓ, 0, 0) on the positive first axis. -/
def polarPoint (η ℓ : ℝ) : Coord := (η * Real.exp ℓ) • polarDir 0

/-- The zero shift satisfies the smallness condition. -/
theorem smallShift_zero : smallShift fun _ => 0 :=
  fun ℓ _ => ⟨0, hasDerivAt_const ℓ 0, by norm_num, by norm_num⟩

/-- With the zero shift, the shifted unit field is the unit field. -/
theorem shiftUnit_zero (η : ℝ) (x : Coord) : shiftUnit η (fun _ => 0) x = unitField η x := by
  simp [shiftUnit]

/-- With the zero shift, the shifted scalar equation, its solutions and its one-turn map are
those of the unshifted equation. -/
theorem shiftTurn_zero (η : ℝ) : shiftTurn η (fun _ => 0) = oneTurn η := by
  have hf : shiftField η (fun _ => 0) = fun θ ℓ => turnField η θ ℓ := by
    funext θ ℓ
    simp [shiftField, shiftRate, turnField, turnRate]
  have hc : shiftCurve η (fun _ => 0) = turnCurve η := by
    funext θ₀ ℓ₀
    simp only [shiftCurve, turnCurve, hf]
  funext ℓ₀
  simp only [shiftTurn, oneTurn, hc]

/-- The time change of the shifted planar flow from ℓ₀ in the strip: an increasing angle ϑ with
ϑ(0) = 0 reaching 2π exactly at the time ∫₀^{2π} dθ / (η Q), such that
u ↦ η e^{ℓ(ϑ u)} p(ϑ u) solves ẋ = F_η(x) - η² κ x for u ≥ 0. -/
theorem shift_angle {η : ℝ} {κ : ℝ → ℝ} (hη : 0 < η) (hc : η ≤ cap) (hκ : smallShift κ)
    {ℓ₀ : ℝ} (h0 : ℓ₀ ∈ Icc (-Real.log 5) 0) :
    ∃ ϑ : ℝ → ℝ, ϑ 0 = 0 ∧ StrictMono ϑ ∧
      ϑ (∫ θ in (0)..(2 * Real.pi), (shiftSpeed η κ ℓ₀ θ)⁻¹) = 2 * Real.pi ∧
      ∀ u, 0 ≤ u →
        HasDerivAt (fun u => (η * Real.exp (shiftCurve η κ 0 ℓ₀ (ϑ u))) • polarDir (ϑ u))
          (shiftUnit η κ ((η * Real.exp (shiftCurve η κ 0 ℓ₀ (ϑ u))) • polarDir (ϑ u))) u := by
  obtain ⟨hL0, hL⟩ := shift_curve hη hc hκ 0 ℓ₀
  have hLc : Continuous (shiftCurve η κ 0 ℓ₀) :=
    continuous_iff_continuousAt.mpr fun θ => (hL θ).continuousAt
  obtain ⟨hsc, hsb⟩ := angular_speed hη hc hLc
  obtain ⟨ϑ, hϑ0, hmono, hsurj, hd, -, -⟩ := angular_time hsc
    (by positivity : 0 < 2 * η / 5) (fun θ => (hsb θ).1) (fun θ => (hsb θ).2) 0
  have hpos : ∀ θ, 0 < shiftSpeed η κ ℓ₀ θ := fun θ =>
    lt_of_lt_of_le (by positivity) (hsb θ).1
  have hgc : Continuous fun θ => (shiftSpeed η κ ℓ₀ θ)⁻¹ :=
    hsc.inv₀ fun θ => (hpos θ).ne'
  set S : ℝ → ℝ := fun θ => ∫ φ in (0)..θ, (shiftSpeed η κ ℓ₀ φ)⁻¹ with hS
  have hSd : ∀ θ, HasDerivAt S (shiftSpeed η κ ℓ₀ θ)⁻¹ θ := fun θ =>
    (hgc.integral_hasStrictDerivAt 0 θ).hasDerivAt
  have hSϑ : ∀ t, S (ϑ t) = t := by
    have hz : ∀ t, HasDerivAt (fun t => S (ϑ t) - t) 0 t := fun t => by
      have h := ((hSd (ϑ t)).comp t (hd t)).sub (hasDerivAt_id t)
      convert h using 1
      · rfl
      · show (0 : ℝ) = (shiftSpeed η κ ℓ₀ (ϑ t))⁻¹ * shiftSpeed η κ ℓ₀ (ϑ t) - 1
        rw [inv_mul_cancel₀ (hpos (ϑ t)).ne', sub_self]
    intro t
    have hconst := is_const_of_deriv_eq_zero (fun t => (hz t).differentiableAt)
      (fun t => (hz t).deriv) t 0
    simp only [hϑ0, hS, intervalIntegral.integral_same, sub_zero] at hconst
    linarith
  obtain ⟨t₁, ht₁⟩ := hsurj (2 * Real.pi)
  refine ⟨ϑ, hϑ0, hmono, ?_, fun t ht => ?_⟩
  · have h : S (2 * Real.pi) = t₁ := by rw [← ht₁, hSϑ]
    change ϑ (S (2 * Real.pi)) = _
    rw [h, ht₁]
  · have hstrip : shiftCurve η κ 0 ℓ₀ (ϑ t) ∈ Icc (-Real.log 5) 0 :=
      shift_strip hη hc hκ hL (by rw [hL0]; exact h0) _ (hϑ0 ▸ hmono.monotone ht)
    generalize shiftCurve η κ 0 ℓ₀ = L at hL hstrip hd ⊢
    set θ := ϑ t with hθ
    have hf : HasDerivAt (fun θ => (η * Real.exp (L θ)) • polarDir θ)
        ((η * Real.exp (L θ)) • planeTurn (Real.cos θ) (-Real.sin θ) +
          (η * (Real.exp (L θ) * shiftField η κ θ (L θ))) • polarDir θ) θ :=
      (((Real.hasDerivAt_exp _).comp θ (hL θ)).const_mul η).smul (polar_deriv θ)
    have h := hf.scomp t (hd t)
    rw [← hθ] at h
    refine h.congr_deriv ?_
    rw [shift_field_eq hstrip, shiftRate, min_eq_left hstrip.2, max_eq_right hstrip.1]
    obtain ⟨hs1, hs2⟩ := turn_exp hstrip
    obtain ⟨-, -, -, hq⟩ := drift_signs hη hc (polar_unit θ) hs1 hs2
    have hq0 : driftQ (Real.cos θ) (-Real.sin θ) η (Real.exp (L θ)) ≠ 0 := by
      intro h0; rw [h0] at hq; norm_num at hq
    have hlen : length3 ((η * Real.exp (L θ)) • polarDir θ) = η * Real.exp (L θ) :=
      polar_length (polar_unit θ) (by positivity)
    have hlog : Real.log (length3 ((η * Real.exp (L θ)) • polarDir θ) / η) = L θ := by
      rw [hlen, mul_div_cancel_left₀ _ hη.ne', Real.log_exp]
    rw [shiftUnit, hlog, polarDir, polar_field (polar_unit θ) hη (Real.exp_pos _), smul_add,
      smul_smul, smul_smul]
    generalize driftP (Real.cos θ) (-Real.sin θ) η (Real.exp (L θ)) = P
    generalize driftQ (Real.cos θ) (-Real.sin θ) η (Real.exp (L θ)) = Q at hq0 ⊢
    generalize κ (L θ) = K
    generalize Real.exp (L θ) = e
    have e1 : η * Q * (η * (e * (η * (P - K) / Q))) = e * η ^ 3 * P - η ^ 2 * K * (η * e) := by
      field_simp
    have e2 : η * Q * (η * e) = e * η ^ 2 * Q := by ring
    rw [e1, e2, sub_smul, smul_smul]
    abel

/-- Return to the positive first axis: let G be globally Lipschitz with
G = k (F_η - η² κ x) on the annulus (k > 0) and let δ solve ẋ = G(x) with
δ(0) = η e^ℓ p(0), ℓ in the strip. Then the return time is positive, δ returns to
η e^{ℓ'} p(0) at the return time, where ℓ' is the shifted one-turn map at ℓ, and δ(t) ≠ δ(0)
strictly between. -/
theorem polar_return {η k : ℝ} {κ : ℝ → ℝ} {K : ℝ≥0} {G : Coord → Coord} (hη : 0 < η)
    (hc : η ≤ cap) (hκ : smallShift κ) (hk : 0 < k) (hGl : LipschitzWith K G)
    (hG : ∀ x ∈ planarAnnulus η, G x = k • shiftUnit η κ x) {ℓ : ℝ}
    (hℓ : ℓ ∈ Icc (-Real.log 5) 0) {δ : ℝ → Coord} (hδ : ∀ t, HasDerivAt δ (G (δ t)) t)
    (hδ0 : δ 0 = polarPoint η ℓ) :
    0 < returnTime k η κ ℓ ∧ δ (returnTime k η κ ℓ) = polarPoint η (shiftTurn η κ ℓ) ∧
      ∀ t ∈ Ioo 0 (returnTime k η κ ℓ), δ t ≠ δ 0 := by
  obtain ⟨ϑ, hϑ0, hmono, hϑT, hβd⟩ := shift_angle hη hc hκ hℓ
  obtain ⟨hL0, hL⟩ := shift_curve hη hc hκ 0 ℓ
  have hret : returnTime k η κ ℓ =
      (∫ θ in (0)..(2 * Real.pi), (shiftSpeed η κ ℓ θ)⁻¹) / k := rfl
  generalize (∫ θ in (0)..(2 * Real.pi), (shiftSpeed η κ ℓ θ)⁻¹) = I at hϑT hret
  have hI0 : 0 < I := hmono.lt_iff_lt.mp (by rw [hϑ0, hϑT]; positivity)
  unfold shiftTurn
  generalize shiftCurve η κ 0 ℓ = L at hL0 hL hβd ⊢
  have hMs : ∀ u, 0 ≤ u → L (ϑ u) ∈ Icc (-Real.log 5) 0 := fun u hu =>
    shift_strip hη hc hκ hL (by rw [hL0]; exact hℓ) _ (hϑ0 ▸ hmono.monotone hu)
  have hβ : ∀ u, 0 ≤ u →
      HasDerivAt (fun u => (η * Real.exp (L (ϑ (k * u)))) • polarDir (ϑ (k * u)))
        (G ((η * Real.exp (L (ϑ (k * u)))) • polarDir (ϑ (k * u)))) u := by
    intro u hu
    have hku : 0 ≤ k * u := mul_nonneg hk.le hu
    have h1 := (hβd (k * u) hku).scomp u ((hasDerivAt_id' u).const_mul k)
    refine h1.congr_deriv ?_
    rw [mul_one, hG _ (polar_mem hη (hMs _ hku) _)]
  have hrep : ∀ t, 0 ≤ t → δ t = (η * Real.exp (L (ϑ (k * t)))) • polarDir (ϑ (k * t)) := by
    intro t ht
    have hcont : ContinuousOn δ (Icc 0 t) := fun u _ => (hδ u).continuousAt.continuousWithinAt
    exact ODE_solution_unique (v := fun _ => G) (K := K) (fun _ => hGl) hcont
      (fun u _ => (hδ u).hasDerivWithinAt)
      (fun u hu => (hβ u hu.1).continuousAt.continuousWithinAt)
      (fun u hu => (hβ u hu.1).hasDerivWithinAt)
      (by simp only [mul_zero, hϑ0, hL0]; exact hδ0) ⟨ht, le_rfl⟩
  have hT : 0 < returnTime k η κ ℓ := by rw [hret]; exact div_pos hI0 hk
  refine ⟨hT, ?_, fun t ht he => ?_⟩
  · rw [hrep _ hT.le, hret, mul_div_cancel₀ _ hk.ne', hϑT, polarPoint]
    simp [polarDir]
  · have hkt : 0 < k * t := mul_pos hk ht.1
    have hkI : k * t < I := by
      have h2 := ht.2
      rw [hret, lt_div_iff₀ hk] at h2
      linarith
    have h1 : 0 < ϑ (k * t) := hϑ0 ▸ hmono hkt
    have h2 : ϑ (k * t) < 2 * Real.pi := hϑT ▸ hmono hkI
    rw [hrep t ht.1.le, hδ0, polarPoint] at he
    have e0 := congrFun he 0
    have e1 := congrFun he 1
    simp only [Pi.smul_apply, smul_eq_mul, polarDir, planeDir, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.cos_zero, Real.sin_zero, neg_zero, mul_zero,
      mul_one] at e0 e1
    have hr : 0 < η * Real.exp (L (ϑ (k * t))) := by positivity
    have hr0 : 0 < η * Real.exp ℓ := by positivity
    have hsin : Real.sin (ϑ (k * t)) = 0 := by
      rcases mul_eq_zero.mp e1 with h | h
      · linarith
      · linarith
    have hcos : 0 < Real.cos (ϑ (k * t)) := by
      by_contra hn
      nlinarith [not_lt.mp hn]
    have hc1 : Real.cos (ϑ (k * t)) = 1 := by
      have := Real.cos_sq_add_sin_sq (ϑ (k * t))
      rw [hsin] at this
      nlinarith
    have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) h2).mp hc1
    linarith

/-- On the scaled annulus 1/5 ≤ s ≤ 1 the angular drift Q is Lipschitz in s with constant
50 err₃(η). -/
theorem driftQ_lipschitz {x y η a b : ℝ} (hη : 0 < η) (hc : η ≤ cap) (hu : x ^ 2 + y ^ 2 = 1)
    (ha : a ∈ Icc (1 / 5 : ℝ) 1) (hb : b ∈ Icc (1 / 5 : ℝ) 1) :
    |driftQ x y η a - driftQ x y η b| ≤ 50 * err 3 η * |a - b| := by
  have hbound : ∀ z ∈ Icc (1 / 5 : ℝ) 1, ‖deriv (driftQ x y η) z‖ ≤ 50 * err 3 η := by
    intro z hz
    obtain ⟨-, -, h⟩ := drift_angular hη hc hu hz.1 hz.2
    have hz0 : 0 < z := by linarith [hz.1]
    rw [abs_mul, abs_of_pos hz0] at h
    rw [Real.norm_eq_abs]
    nlinarith [mul_nonneg (sub_nonneg.mpr hz.1) (abs_nonneg (deriv (driftQ x y η) z))]
  have h := (convex_Icc (1 / 5 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun z (hz : z ∈ Icc (1 / 5 : ℝ) 1) => (drift_angular hη hc hu hz.1 hz.2).2.1) hbound hb ha
  simpa only [Real.norm_eq_abs] using h

/-- The exponential is 1-Lipschitz on (-∞, 0]. -/
theorem exp_lipschitz_nonpos {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    |Real.exp a - Real.exp b| ≤ |a - b| := by
  have h := (convex_Iic (0 : ℝ)).norm_image_sub_le_of_norm_deriv_le (f := Real.exp) (C := 1)
    (fun z _ => Real.differentiable_exp.differentiableAt) (fun z hz => by
      rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos z)]
      exact Real.exp_le_one_iff.mpr hz) hb ha
  simpa only [Real.norm_eq_abs, one_mul] using h

/-- The return time is Lipschitz in ℓ on the strip, with constant 625 π err₃(η) / (η k). -/
theorem returnTime_lipschitz {η k : ℝ} {κ : ℝ → ℝ} (hη : 0 < η) (hc : η ≤ cap)
    (hκ : smallShift κ) (hk : 0 < k) {a b : ℝ} (ha : a ∈ Icc (-Real.log 5) 0)
    (hb : b ∈ Icc (-Real.log 5) 0) :
    |returnTime k η κ a - returnTime k η κ b| ≤
      625 * Real.pi * err 3 η / (η * k) * |a - b| := by
  obtain ⟨hLa0, hLa⟩ := shift_curve hη hc hκ 0 a
  obtain ⟨hLb0, hLb⟩ := shift_curve hη hc hκ 0 b
  have hcont : ∀ ℓ, Continuous (shiftSpeed η κ ℓ) ∧ ∀ θ, 2 * η / 5 ≤ shiftSpeed η κ ℓ θ := by
    intro ℓ
    obtain ⟨-, hL⟩ := shift_curve hη hc hκ 0 ℓ
    obtain ⟨hsc, hsb⟩ := angular_speed hη hc
      (continuous_iff_continuousAt.mpr fun θ => (hL θ).continuousAt)
    exact ⟨hsc, fun θ => (hsb θ).1⟩
  have hpos : ∀ ℓ θ, 0 < shiftSpeed η κ ℓ θ := fun ℓ θ =>
    lt_of_lt_of_le (by positivity) ((hcont ℓ).2 θ)
  have hint : ∀ ℓ, IntervalIntegrable (fun θ => (shiftSpeed η κ ℓ θ)⁻¹) MeasureTheory.volume 0
      (2 * Real.pi) := fun ℓ =>
    ((hcont ℓ).1.inv₀ fun θ => (hpos ℓ θ).ne').intervalIntegrable _ _
  have herr : 0 ≤ err 3 η := by
    have h := (drift_angular hη hc (polar_unit 0) (s := 1) (by norm_num) le_rfl).1
    linarith [abs_nonneg (driftQ (Real.cos 0) (-Real.sin 0) η 1 - omega)]
  have hpt : ∀ θ, 0 ≤ θ → |(shiftSpeed η κ a θ)⁻¹ - (shiftSpeed η κ b θ)⁻¹| ≤
      625 * err 3 η / (2 * η) * |a - b| := by
    intro θ hθ
    have hsa := shift_strip hη hc hκ hLa (by rw [hLa0]; exact ha) θ hθ
    have hsb := shift_strip hη hc hκ hLb (by rw [hLb0]; exact hb) θ hθ
    have hcon := shift_contraction hη hc hκ hLa hLb (by rw [hLa0]; exact ha)
      (by rw [hLb0]; exact hb) θ hθ
    rw [hLa0, hLb0, sub_zero] at hcon
    have hfac : Real.exp (-(η / 10) * θ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hd : |shiftCurve η κ 0 a θ - shiftCurve η κ 0 b θ| ≤ |a - b| :=
      hcon.trans (by nlinarith [abs_nonneg (a - b)])
    have he := exp_lipschitz_nonpos hsa.2 hsb.2
    obtain ⟨hs1a, hs2a⟩ := turn_exp hsa
    obtain ⟨hs1b, hs2b⟩ := turn_exp hsb
    have hQ := driftQ_lipschitz hη hc (polar_unit θ) ⟨hs1a, hs2a⟩ ⟨hs1b, hs2b⟩
    have hA : shiftSpeed η κ a θ = η * driftQ (Real.cos θ) (-Real.sin θ) η
        (Real.exp (shiftCurve η κ 0 a θ)) := by
      rw [shiftSpeed, min_eq_left hsa.2, max_eq_right hsa.1]
    have hB : shiftSpeed η κ b θ = η * driftQ (Real.cos θ) (-Real.sin θ) η
        (Real.exp (shiftCurve η κ 0 b θ)) := by
      rw [shiftSpeed, min_eq_left hsb.2, max_eq_right hsb.1]
    have hpa := hpos a θ
    have hpb := hpos b θ
    have hla := (hcont a).2 θ
    have hlb := (hcont b).2 θ
    have hdiff : |shiftSpeed η κ b θ - shiftSpeed η κ a θ| ≤ η * (50 * err 3 η * |a - b|) := by
      rw [hA, hB, ← mul_sub, abs_mul, abs_of_pos hη, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left
        (hQ.trans (mul_le_mul_of_nonneg_left (he.trans hd) (by positivity))) hη.le
    have hprod : 4 * η ^ 2 / 25 ≤ shiftSpeed η κ a θ * shiftSpeed η κ b θ := by nlinarith
    have hC : 0 ≤ 625 * err 3 η / (2 * η) * |a - b| := by positivity
    have hCe : 625 * err 3 η / (2 * η) * |a - b| * (4 * η ^ 2 / 25) =
        η * (50 * err 3 η * |a - b|) := by
      field_simp
      ring
    rw [inv_sub_inv hpa.ne' hpb.ne', abs_div, abs_of_pos (mul_pos hpa hpb),
      div_le_iff₀ (mul_pos hpa hpb)]
    calc |shiftSpeed η κ b θ - shiftSpeed η κ a θ| ≤ η * (50 * err 3 η * |a - b|) := hdiff
      _ = 625 * err 3 η / (2 * η) * |a - b| * (4 * η ^ 2 / 25) := hCe.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hprod hC
  have hsub : returnTime k η κ a - returnTime k η κ b =
      (∫ θ in (0)..(2 * Real.pi), ((shiftSpeed η κ a θ)⁻¹ - (shiftSpeed η κ b θ)⁻¹)) / k := by
    rw [returnTime, returnTime, intervalIntegral.integral_sub (hint a) (hint b), sub_div]
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi)
    (C := 625 * err 3 η / (2 * η) * |a - b|)
    (f := fun θ => (shiftSpeed η κ a θ)⁻¹ - (shiftSpeed η κ b θ)⁻¹) fun θ hθ => by
      rw [Set.uIoc_of_le (by positivity)] at hθ
      rw [Real.norm_eq_abs]
      exact hpt θ hθ.1.le
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hI
  rw [hsub, abs_div, abs_of_pos hk, div_le_iff₀ hk]
  calc _ ≤ 625 * err 3 η / (2 * η) * |a - b| * (2 * Real.pi) := hI
    _ = 625 * Real.pi * err 3 η / (η * k) * |a - b| * k := by
      field_simp

/-- The map ℓ ↦ η e^ℓ p(0) is its own derivative. -/
theorem polarPoint_deriv (η ℓ : ℝ) : HasDerivAt (polarPoint η) (polarPoint η ℓ) ℓ := by
  exact ((Real.hasDerivAt_exp ℓ).const_mul η).smul_const (polarDir 0)

/-- Spectrum of the time-T map at a fixed point of the one-turn map. Let G be globally Lipschitz
with G = k (F_η - η² κ x) on the annulus (k > 0), with flow Φ; let ℓ₀ be a fixed point of the
shifted one-turn map strictly inside the strip, with derivative μ there; let T be the return
time from x₀ = η e^{ℓ₀} p(0) and D the derivative of Φ T at x₀, given together with the joint
derivative (s, w) ↦ s G(Φ T x₀) + D w of Φ at (T, x₀); and let (D v)₃ = ν v₃ for every v. Then
D G(x₀) = G(x₀), D x₀ = μ x₀ + β G(x₀) for some β, and in the basis (G(x₀), x₀, e₃) the map D is
upper triangular, so its characteristic polynomial is (X - 1)(X - μ)(X - ν). -/
theorem shift_spectrum {η k : ℝ} {κ : ℝ → ℝ} {K : ℝ≥0} {G : Coord → Coord} (hη : 0 < η)
    (hc : η ≤ cap) (hκ : smallShift κ) (hk : 0 < k) (hGl : LipschitzWith K G)
    (hG : ∀ x ∈ planarAnnulus η, G x = k • shiftUnit η κ x) {Φ : ℝ → Coord → Coord}
    (hΦ : ∀ t x, HasDerivAt (fun s => Φ s x) (G (Φ t x)) t) (hΦ0 : ∀ x, Φ 0 x = x)
    {ℓ₀ μ ν : ℝ} (hℓ₀ : ℓ₀ ∈ Ioo (-Real.log 5) 0) (hfix : shiftTurn η κ ℓ₀ = ℓ₀)
    (hμ : HasDerivAt (shiftTurn η κ) μ ℓ₀) {D : Coord →L[ℝ] Coord}
    (hJ : HasFDerivAt (fun q : ℝ × Coord => Φ q.1 q.2)
      ((ContinuousLinearMap.fst ℝ ℝ Coord).smulRight
          (G (Φ (returnTime k η κ ℓ₀) (polarPoint η ℓ₀))) +
        D ∘L ContinuousLinearMap.snd ℝ ℝ Coord) (returnTime k η κ ℓ₀, polarPoint η ℓ₀))
    (hD : HasFDerivAt (Φ (returnTime k η κ ℓ₀)) D (polarPoint η ℓ₀))
    (hν : ∀ v, D v 2 = v 2 * ν) :
    D (G (polarPoint η ℓ₀)) = G (polarPoint η ℓ₀) ∧
    (∃ β : ℝ, D (polarPoint η ℓ₀) = μ • polarPoint η ℓ₀ + β • G (polarPoint η ℓ₀)) ∧
    LinearMap.charpoly (D : Coord →ₗ[ℝ] Coord) = (X - C 1) * ((X - C μ) * (X - C ν)) := by
  have hS : ℓ₀ ∈ Icc (-Real.log 5) 0 := Ioo_subset_Icc_self hℓ₀
  have hret : ∀ ℓ ∈ Icc (-Real.log 5) 0,
      Φ (returnTime k η κ ℓ) (polarPoint η ℓ) = polarPoint η (shiftTurn η κ ℓ) := fun ℓ hℓ =>
    (polar_return hη hc hκ hk hGl hG hℓ (fun t => hΦ t (polarPoint η ℓ)) (hΦ0 _)).2.1
  have hT : Φ (returnTime k η κ ℓ₀) (polarPoint η ℓ₀) = polarPoint η ℓ₀ := by
    rw [hret ℓ₀ hS, hfix]
  rw [hT] at hJ
  have hDG : D (G (polarPoint η ℓ₀)) = G (polarPoint η ℓ₀) := by
    have h := flow_fderiv_field hGl hΦ hΦ0 hD
    rwa [hT] at h
  have hx0 : polarPoint η ℓ₀ 0 = η * Real.exp ℓ₀ ∧ polarPoint η ℓ₀ 1 = 0 ∧
      polarPoint η ℓ₀ 2 = 0 := by
    simp [polarPoint, polarDir, planeDir]
  have hr0 : 0 < η * Real.exp ℓ₀ := by positivity
  obtain ⟨hs1, hs2⟩ := turn_exp hS
  obtain ⟨-, -, -, hq⟩ := drift_signs hη hc (polar_unit 0) hs1 hs2
  have hGx : G (polarPoint η ℓ₀) 1 < 0 ∧ G (polarPoint η ℓ₀) 2 = 0 := by
    have hu := polar_field (polar_unit 0) hη (Real.exp_pos ℓ₀)
    unfold polarPoint
    rw [hG _ (polar_mem hη hS 0), shiftUnit, polarDir, hu]
    have hq' : 0 < driftQ 1 0 η (Real.exp ℓ₀) := by
      simp only [Real.cos_zero, Real.sin_zero, neg_zero] at hq
      linarith
    simp [planeDir, planeTurn]
    exact mul_pos hk (mul_pos (mul_pos (Real.exp_pos _) (pow_pos hη 2)) hq')
  generalize hx : polarPoint η ℓ₀ = x₀ at hx0 hGx hDG hJ hD ⊢
  generalize hg : G x₀ = g at hGx hDG hJ ⊢
  set φ : Coord →L[ℝ] ℝ := (-g 1) • ContinuousLinearMap.proj 0 +
    g 0 • ContinuousLinearMap.proj 1 with hφ
  have hφx : ∀ x : Coord, φ x = -g 1 * x 0 + g 0 * x 1 := fun x => by simp [hφ]
  have hφg : φ g = 0 := by rw [hφx]; ring
  have hτ : ∀ᶠ ℓ in 𝓝 ℓ₀, |returnTime k η κ ℓ - returnTime k η κ ℓ₀| ≤
      625 * Real.pi * err 3 η / (η * k) * |ℓ - ℓ₀| :=
    Filter.eventually_of_mem (Icc_mem_nhds hℓ₀.1 hℓ₀.2) fun ℓ hℓ =>
      returnTime_lipschitz hη hc hκ hk hℓ hS
  have hΨ := φ.hasFDerivAt.comp (returnTime k η κ ℓ₀, x₀) hJ
  have hJ0 : ∀ a : ℝ, (φ ∘L ((ContinuousLinearMap.fst ℝ ℝ Coord).smulRight g +
      D ∘L ContinuousLinearMap.snd ℝ ℝ Coord)) (a, 0) = 0 := fun a => by
    simp [hφg]
  have h1 := hasDerivAt_lipschitz_fst hΨ hJ0 rfl hx (polarPoint_deriv η ℓ₀) hτ
  have h2 : HasDerivAt (fun ℓ => φ (polarPoint η (shiftTurn η κ ℓ))) (φ (μ • x₀)) ℓ₀ := by
    have h := (polarPoint_deriv η (shiftTurn η κ ℓ₀)).scomp ℓ₀ hμ
    rw [hfix, hx] at h
    exact φ.hasFDerivAt.comp_hasDerivAt ℓ₀ h
  have heq : (fun ℓ => (φ ∘ fun q : ℝ × Coord => Φ q.1 q.2)
      (returnTime k η κ ℓ, polarPoint η ℓ)) =ᶠ[𝓝 ℓ₀]
      fun ℓ => φ (polarPoint η (shiftTurn η κ ℓ)) :=
    Filter.eventually_of_mem (Icc_mem_nhds hℓ₀.1 hℓ₀.2) fun ℓ hℓ => by simp [hret ℓ hℓ]
  have hplan : φ (D x₀) = μ * φ x₀ := by
    have h := (h2.congr_of_eventuallyEq heq).unique h1
    rw [hx] at h
    have hJx : (φ ∘L ((ContinuousLinearMap.fst ℝ ℝ Coord).smulRight g +
        D ∘L ContinuousLinearMap.snd ℝ ℝ Coord)) (0, x₀) = φ (D x₀) := by simp
    rw [hJx, map_smul, smul_eq_mul] at h
    exact h.symm
  obtain ⟨h00, h01, h02⟩ := hx0
  rw [hφx, hφx, h00, h01] at hplan
  have hli : LinearIndependent ℝ ![g, x₀, verticalDir] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have e0 := congrFun hc 0
    have e1 := congrFun hc 1
    have e2 := congrFun hc 2
    simp [Fin.sum_univ_three, verticalDir, h00, h01, h02, hGx.2] at e0 e1 e2
    have hc0 : c 0 = 0 := by
      rcases e1 with h | h
      · exact h
      · linarith [hGx.1]
    rw [hc0, zero_mul, zero_add] at e0
    have hc1 : c 1 = 0 := by
      rcases mul_eq_zero.mp e0 with h | h
      · exact h
      · linarith
    intro i
    fin_cases i
    · exact hc0
    · exact hc1
    · exact e2
  obtain ⟨b, hb'⟩ : ∃ b : Module.Basis (Fin 3) ℝ Coord, ∀ i, b i = ![g, x₀, verticalDir] i :=
    ⟨basisOfLinearIndependentOfCardEqFinrank hli (by simp), fun i => by
      simp [coe_basisOfLinearIndependentOfCardEqFinrank]⟩
  have hg1 : g 1 ≠ 0 := hGx.1.ne
  have hβ : D x₀ = μ • x₀ + (D x₀ 1 / g 1) • g := by
    ext i
    fin_cases i
    · simp [h00]
      field_simp
      linear_combination (-1 : ℝ) * hplan
    · simp [h01]
      field_simp
    · simp [h02, hGx.2, hν x₀]
  refine ⟨hDG, ⟨_, hβ⟩, charpoly_triangular b (D : Coord →ₗ[ℝ] Coord) (μ := μ) (ν := ν)
    (β := D x₀ 1 / g 1) (α₀ := D verticalDir 1 / g 1)
    (α₁ := (D verticalDir 0 - D verticalDir 1 / g 1 * g 0) / (η * Real.exp ℓ₀)) ?_ ?_ ?_⟩
  · simp only [hb']
    simpa using hDG
  · simp only [hb']
    simpa using hβ
  · simp only [hb']
    show D verticalDir = _
    have hv : verticalDir 0 = 0 ∧ verticalDir 1 = 0 ∧ verticalDir 2 = 1 := by
      simp [verticalDir]
    ext i
    fin_cases i
    · simp [hv.1, h00]
      field_simp
      ring
    · simp [hv.2.1, h01]
      field_simp
    · simp [hv.2.2, h02, hGx.2, hν verticalDir]

end Clipping
