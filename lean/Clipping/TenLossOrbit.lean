module

public import Clipping.TenLossTurn

@[expose] public section
noncomputable section
namespace Clipping
open Matrix WithLp Set Filter
open scoped Topology NNReal

/-- The unit field with a radial shift: F_η(x) - η² κ(log(‖x‖/η)) x. In the coordinates
x = η e^ℓ p(θ) its radial drift is P - κ(ℓ) and its angular drift is Q. -/
def shiftUnit (η : ℝ) (κ : ℝ → ℝ) (x : Coord) : Coord :=
  unitField η x - (η ^ 2 * κ (Real.log (length3 x / η))) • x

/-- The point η e^ℓ p(θ) lies in the annulus when ℓ lies in the strip. -/
theorem polar_mem {η ℓ : ℝ} (hη : 0 < η) (hl : ℓ ∈ Icc (-Real.log 5) 0) (θ : ℝ) :
    (η * Real.exp ℓ) • polarDir θ ∈ planarAnnulus η := by
  obtain ⟨hs1, hs2⟩ := turn_exp hl
  refine ⟨by simp [polarDir, planeDir], ?_, ?_⟩
  · rw [polar_scale, abs_of_pos (by positivity)]
    nlinarith
  · rw [polar_scale, abs_of_pos (by positivity)]
    nlinarith

/-- A solution ℓ(θ) of the shifted scalar equation gives a solution of ẋ = F_η(x) - η² κ x after
the time change dθ/dt = η Q, as long as ℓ stays in the strip; the angle advances at least at
rate 2η/5. -/
theorem shift_lift {η : ℝ} {κ : ℝ → ℝ} (hη : 0 < η) (hc : η ≤ cap) {L : ℝ → ℝ}
    (hL : ∀ θ, HasDerivAt L (shiftField η κ θ (L θ)) θ) (θ₀ : ℝ) :
    ∃ ϑ : ℝ → ℝ, ϑ 0 = θ₀ ∧ StrictMono ϑ ∧ Function.Surjective ϑ ∧
      (∀ t, 0 ≤ t → θ₀ + 2 * η / 5 * t ≤ ϑ t) ∧
      (∀ t, L (ϑ t) ∈ Icc (-Real.log 5) 0 →
        HasDerivAt (fun t => (η * Real.exp (L (ϑ t))) • polarDir (ϑ t))
          (shiftUnit η κ ((η * Real.exp (L (ϑ t))) • polarDir (ϑ t))) t) ∧
      (Function.Periodic L (2 * Real.pi) → ∃ T > 0, ∀ t, ϑ (t + T) = ϑ t + 2 * Real.pi) := by
  have hLc : Continuous L := continuous_iff_continuousAt.mpr fun θ => (hL θ).continuousAt
  obtain ⟨hsc, hsb⟩ := angular_speed hη hc hLc
  obtain ⟨ϑ, h0, hmono, hsurj, hd, hlow, hper⟩ := angular_time hsc
    (by positivity : 0 < 2 * η / 5) (fun θ => (hsb θ).1) (fun θ => (hsb θ).2) θ₀
  refine ⟨ϑ, h0, hmono, hsurj, hlow, fun t ht => ?_, fun hp => hper fun θ => ?_⟩
  · set θ := ϑ t with hθ
    have hf : HasDerivAt (fun θ => (η * Real.exp (L θ)) • polarDir θ)
        ((η * Real.exp (L θ)) • planeTurn (Real.cos θ) (-Real.sin θ) +
          (η * (Real.exp (L θ) * shiftField η κ θ (L θ))) • polarDir θ) θ :=
      (((Real.hasDerivAt_exp _).comp θ (hL θ)).const_mul η).smul (polar_deriv θ)
    have h := hf.scomp t (hd t)
    rw [← hθ] at h
    refine h.congr_deriv ?_
    rw [shift_field_eq ht, shiftRate, min_eq_left ht.2, max_eq_right ht.1]
    obtain ⟨hs1, hs2⟩ := turn_exp ht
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
  · simp only [Real.cos_add_two_pi, Real.sin_add_two_pi, hp θ]

/-- The scalar reduction for the shifted field: let G be globally Lipschitz with
G = k (F_η - η² κ x) on the annulus (k > 0). A solution of ẋ = G(x) starting in the annulus is,
for all t ≥ 0, of the form η e^{ℓ(ψ(k t))} p(ψ(k t)), where ℓ solves the shifted scalar equation
from ℓ₀ in the strip and the angle ψ grows at least at rate 2η/5. -/
theorem shift_solution {η k : ℝ} {κ : ℝ → ℝ} {K : ℝ≥0} {G : Coord → Coord} (hη : 0 < η)
    (hc : η ≤ cap) (hκ : smallShift κ) (hk : 0 < k) (hGl : LipschitzWith K G)
    (hG : ∀ x ∈ planarAnnulus η, G x = k • shiftUnit η κ x)
    {γ : ℝ → Coord} (hγ : ∀ t, HasDerivAt γ (G (γ t)) t) (h0 : γ 0 ∈ planarAnnulus η) :
    ∃ θ₀ ℓ₀ : ℝ, ∃ ψ : ℝ → ℝ, ℓ₀ ∈ Icc (-Real.log 5) 0 ∧ ψ 0 = θ₀ ∧
      (∀ u, 0 ≤ u → θ₀ + 2 * η / 5 * u ≤ ψ u) ∧
      ∀ t, 0 ≤ t →
        γ t = (η * Real.exp (shiftCurve η κ θ₀ ℓ₀ (ψ (k * t)))) • polarDir (ψ (k * t)) := by
  obtain ⟨θ₀, ℓ₀, hℓ₀, hx0⟩ := polar_angle hη h0
  obtain ⟨hc0, hc1⟩ := shift_curve hη hc hκ θ₀ ℓ₀
  obtain ⟨ψ, hψ0, hψm, -, hψlow, hψd, -⟩ := shift_lift hη hc hc1 θ₀
  refine ⟨θ₀, ℓ₀, ψ, hℓ₀, hψ0, hψlow, ?_⟩
  generalize shiftCurve η κ θ₀ ℓ₀ = M at hc0 hc1 hψd ⊢
  have hMs : ∀ u, 0 ≤ u → M (ψ u) ∈ Icc (-Real.log 5) 0 := fun u hu =>
    shift_strip hη hc hκ hc1 (by rw [hc0]; exact hℓ₀) _ (hψ0 ▸ hψm.monotone hu)
  have hβ : ∀ u, 0 ≤ u →
      HasDerivAt (fun u => (η * Real.exp (M (ψ (k * u)))) • polarDir (ψ (k * u)))
        (G ((η * Real.exp (M (ψ (k * u)))) • polarDir (ψ (k * u)))) u := by
    intro u hu
    have hku : 0 ≤ k * u := mul_nonneg hk.le hu
    have h1 := (hψd (k * u) (hMs _ hku)).scomp u ((hasDerivAt_id' u).const_mul k)
    refine h1.congr_deriv ?_
    rw [mul_one, hG _ (polar_mem hη (hMs _ hku) _)]
  intro t ht
  have hcont : ContinuousOn γ (Icc 0 t) := fun u _ => (hγ u).continuousAt.continuousWithinAt
  have heq := ODE_solution_unique (v := fun _ => G) (K := K) (fun _ => hGl) hcont
    (fun u _ => (hγ u).hasDerivWithinAt)
    (fun u hu => (hβ u hu.1).continuousAt.continuousWithinAt)
    (fun u hu => (hβ u hu.1).hasDerivWithinAt)
    (by simp only [mul_zero, hψ0, hc0]; exact hx0) ⟨ht, le_rfl⟩
  exact heq

/-- Forward invariance of the annulus for every globally Lipschitz field G equal to
k (F_η - η² κ x) on the annulus (k > 0). -/
theorem shift_forward {η k : ℝ} {κ : ℝ → ℝ} {K : ℝ≥0} {G : Coord → Coord} (hη : 0 < η)
    (hc : η ≤ cap) (hκ : smallShift κ) (hk : 0 < k) (hGl : LipschitzWith K G)
    (hG : ∀ x ∈ planarAnnulus η, G x = k • shiftUnit η κ x)
    {γ : ℝ → Coord} (hγ : ∀ t, HasDerivAt γ (G (γ t)) t) (h0 : γ 0 ∈ planarAnnulus η) :
    ∀ t, 0 ≤ t → γ t ∈ planarAnnulus η := by
  obtain ⟨θ₀, ℓ₀, ψ, hℓ₀, -, hψlow, hrep⟩ := shift_solution hη hc hκ hk hGl hG hγ h0
  obtain ⟨hc0, hc1⟩ := shift_curve hη hc hκ θ₀ ℓ₀
  intro t ht
  have hθ := hψlow _ (mul_nonneg hk.le ht)
  have hp : 0 ≤ 2 * η / 5 * (k * t) := mul_nonneg (by positivity) (mul_nonneg hk.le ht)
  have hM := shift_strip hη hc hκ hc1 (by rw [hc0]; exact hℓ₀) (ψ (k * t)) (by linarith)
  rw [hrep t ht]
  exact polar_mem hη hM _

/-- Periodic orbit and attraction in the plane for the shifted field: ẋ = F_η(x) - η² κ x has a
periodic solution in the annulus with minimal period T > 0, passing through η e^{ℓ₀} p(0) where
ℓ₀ is the fixed point of the shifted one-turn map. For every k > 0 and every globally Lipschitz
G equal to k (F_η - η² κ x) on the annulus, each solution of ẋ = G(x) starting in the annulus
comes within η log 5 exp(-η² k t / 25) of the orbit at time t ≥ 0. -/
theorem shift_orbit {η : ℝ} {κ : ℝ → ℝ} (hη : 0 < η) (hc : η ≤ cap) (hκ : smallShift κ) :
    ∃ γs : ℝ → Coord, ∃ T > 0, (∀ t, HasDerivAt γs (shiftUnit η κ (γs t)) t) ∧
      Function.Periodic γs T ∧ (∀ t, γs t ∈ planarAnnulus η) ∧ (∀ t ∈ Ioo 0 T, γs t ≠ γs 0) ∧
      (∃ ℓ₀ ∈ Icc (-Real.log 5) 0, shiftTurn η κ ℓ₀ = ℓ₀ ∧
        γs 0 = (η * Real.exp ℓ₀) • polarDir 0) ∧
      ∀ (k : ℝ) (K : ℝ≥0) (G : Coord → Coord), 0 < k → LipschitzWith K G →
        (∀ x ∈ planarAnnulus η, G x = k • shiftUnit η κ x) →
        ∀ γ : ℝ → Coord, (∀ t, HasDerivAt γ (G (γ t)) t) → γ 0 ∈ planarAnnulus η →
        ∀ t, 0 ≤ t → ∃ s,
          length3 (γ t - γs s) ≤ η * Real.log 5 * Real.exp (-(η ^ 2 * k * t / 25)) := by
  obtain ⟨ℓ, ⟨hs, hfix⟩, -⟩ := shiftTurn_fixed hη hc hκ
  obtain ⟨hper, hstrip⟩ := shift_periodic hη hc hκ hs hfix
  obtain ⟨hL0, hL⟩ := shift_curve hη hc hκ 0 ℓ
  generalize shiftCurve η κ 0 ℓ = L at hper hstrip hL hL0
  obtain ⟨ϑ, h0, hmono, hsurj, -, hd, hT⟩ := shift_lift hη hc hL 0
  obtain ⟨T, hT0, hTp⟩ := hT hper
  refine ⟨fun t => (η * Real.exp (L (ϑ t))) • polarDir (ϑ t), T, hT0,
    fun t => hd t (hstrip _), fun t => ?_, fun t => polar_mem hη (hstrip _) _, fun t ht => ?_,
    ⟨ℓ, hs, hfix, by simp only [h0, hL0]⟩, ?_⟩
  · simp only [hTp, hper (ϑ t), polarDir, Real.cos_add_two_pi, Real.sin_add_two_pi]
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
    obtain ⟨θ₀, ℓ₀, ψ, hℓ₀, hψ0, hψlow, hrep⟩ := shift_solution hη hc hκ hk hGl hG hγ hγ0
    obtain ⟨hc0, hc1⟩ := shift_curve hη hc hκ θ₀ ℓ₀
    generalize shiftCurve η κ θ₀ ℓ₀ = M at hc0 hc1 hrep
    have hkt : 0 ≤ k * t := mul_nonneg hk.le ht
    have hθ := hψlow _ hkt
    obtain ⟨s, hs⟩ := hsurj (ψ (k * t))
    refine ⟨s, ?_⟩
    rw [hrep t ht]
    show length3 (_ - (η * Real.exp (L (ϑ s))) • polarDir (ϑ s)) ≤ _
    have hθ₀ : θ₀ ≤ ψ (k * t) := by nlinarith
    have hM := shift_strip hη hc hκ hc1 (by rw [hc0]; exact hℓ₀) _ hθ₀
    have hcon := shift_contraction hη hc hκ hc1 hL (by rw [hc0]; exact hℓ₀) (hstrip θ₀) _ hθ₀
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

/-- Multiplier formula for the shifted equation: at every ℓ₀ of the strip the shifted one-turn
map has derivative (within the strip) exp(∫₀^{2π} ∂ℓ(η (P - κ) / Q)(θ, ℓ(θ)) dθ) along the
solution ℓ through ℓ₀, and the exponent lies in [-100 π η, -π η / 5], so the multiplier lies
in (0, 1). -/
theorem shift_multiplier {η ℓ₀ : ℝ} {κ : ℝ → ℝ} (hη : 0 < η) (hc : η ≤ cap)
    (hκ : smallShift κ) (h0 : ℓ₀ ∈ Icc (-Real.log 5) 0) :
    HasDerivWithinAt (shiftTurn η κ)
      (Real.exp (∫ θ in (0)..(2 * Real.pi), deriv (shiftRate η κ θ) (shiftCurve η κ 0 ℓ₀ θ)))
      (Icc (-Real.log 5) 0) ℓ₀ ∧
    -(100 * Real.pi * η) ≤
      ∫ θ in (0)..(2 * Real.pi), deriv (shiftRate η κ θ) (shiftCurve η κ 0 ℓ₀ θ) ∧
    ∫ θ in (0)..(2 * Real.pi), deriv (shiftRate η κ θ) (shiftCurve η κ 0 ℓ₀ θ) ≤
      -(Real.pi * η / 5) := by
  obtain ⟨hL0, hL⟩ := shift_curve hη hc hκ 0 ℓ₀
  obtain ⟨-, -, hcont2, -⟩ := shift_field hη hc hκ
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hcv : ∀ b, Continuous (shiftCurve η κ 0 b) := fun b =>
    continuous_iff_continuousAt.mpr fun θ => ((shift_curve hη hc hκ 0 b).2 θ).continuousAt
  have hne : ∀ b, b ≠ ℓ₀ → ∀ θ, shiftCurve η κ 0 b θ ≠ shiftCurve η κ 0 ℓ₀ θ := by
    intro b hb θ he
    have h1 := shift_unique hη hc hκ (shift_curve hη hc hκ 0 b).2 θ
    have h2 := shift_unique hη hc hκ hL θ
    rw [he] at h1
    have := congrFun (h1.trans h2.symm) 0
    rw [(shift_curve hη hc hκ 0 b).1, hL0] at this
    exact hb this
  have hsec : ∀ θ a b, a ∈ Icc (-Real.log 5) 0 → b ∈ Icc (-Real.log 5) 0 → a ≠ b →
      -(50 * η) ≤ (shiftRate η κ θ a - shiftRate η κ θ b) / (a - b) ∧
        (shiftRate η κ θ a - shiftRate η κ θ b) / (a - b) ≤ -(η / 10) := by
    have key : ∀ θ a b, a ∈ Icc (-Real.log 5) 0 → b ∈ Icc (-Real.log 5) 0 → b < a →
        -(50 * η) ≤ (shiftRate η κ θ a - shiftRate η κ θ b) / (a - b) ∧
          (shiftRate η κ θ a - shiftRate η κ θ b) / (a - b) ≤ -(η / 10) := by
      intro θ a b ha hb h
      obtain ⟨h1, h2⟩ := shift_secant (θ := θ) hη hc hκ ha hb h
      have hp : 0 < a - b := sub_pos.mpr h
      exact ⟨(le_div_iff₀ hp).mpr h1, (div_le_iff₀ hp).mpr h2⟩
    intro θ a b ha hb hab
    rcases hab.lt_or_gt with h | h
    · rw [show (shiftRate η κ θ a - shiftRate η κ θ b) / (a - b) =
        (shiftRate η κ θ b - shiftRate η κ θ a) / (b - a) by
          rw [← neg_sub, ← neg_sub b a, neg_div_neg_eq]]
      exact key θ b a hb ha h
    · exact key θ a b ha hb h
  let A : ℝ → ℝ → ℝ := fun b θ =>
    (shiftField η κ θ (shiftCurve η κ 0 b θ) - shiftField η κ θ (shiftCurve η κ 0 ℓ₀ θ)) /
      (shiftCurve η κ 0 b θ - shiftCurve η κ 0 ℓ₀ θ)
  have hAc : ∀ b, b ≠ ℓ₀ → Continuous (A b) := by
    intro b hb
    have hf : ∀ c, Continuous fun θ => shiftField η κ θ (shiftCurve η κ 0 c θ) := fun c =>
      hcont2.comp₂ continuous_id' (hcv c)
    exact ((hf b).sub (hf ℓ₀)).div ((hcv b).sub (hcv ℓ₀)) fun θ =>
      sub_ne_zero.mpr (hne b hb θ)
  have hslope : ∀ b ∈ Icc (-Real.log 5) 0, b ≠ ℓ₀ →
      slope (shiftTurn η κ) ℓ₀ b = Real.exp (∫ θ in (0)..(2 * Real.pi), A b θ) := by
    intro b hbS hb
    obtain ⟨hb0, hb1⟩ := shift_curve hη hc hκ 0 b
    have hD : ∀ θ, HasDerivAt
        (fun θ => Real.log (shiftCurve η κ 0 b θ - shiftCurve η κ 0 ℓ₀ θ)) (A b θ) θ :=
      fun θ => ((hb1 θ).sub (hL θ)).log (sub_ne_zero.mpr (hne b hb θ))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hD θ)
      ((hAc b hb).intervalIntegrable 0 (2 * Real.pi)), Real.exp_sub,
      Real.exp_log_eq_abs (sub_ne_zero.mpr (hne b hb _)),
      Real.exp_log_eq_abs (sub_ne_zero.mpr (hne b hb _)), hb0, hL0, slope_def_field]
    unfold shiftTurn
    rcases hb.lt_or_gt with h | h
    · have ho := shift_order hη hc hκ hL hb1 (by rw [hL0]; exact h0) (by rw [hb0]; exact hbS)
        (by rw [hL0, hb0]; exact h.le) _ hpi
      rw [hL0, hb0] at ho
      have hpos : 0 < shiftCurve η κ 0 ℓ₀ (2 * Real.pi) - shiftCurve η κ 0 b (2 * Real.pi) :=
        lt_of_lt_of_le (mul_pos (Real.exp_pos _) (sub_pos.mpr h)) ho
      rw [abs_of_neg (by linarith), abs_of_neg (sub_neg.mpr h), neg_div_neg_eq]
    · have ho := shift_order hη hc hκ hb1 hL (by rw [hb0]; exact hbS) (by rw [hL0]; exact h0)
        (by rw [hL0, hb0]; exact h.le) _ hpi
      rw [hL0, hb0] at ho
      have hpos : 0 < shiftCurve η κ 0 b (2 * Real.pi) - shiftCurve η κ 0 ℓ₀ (2 * Real.pi) :=
        lt_of_lt_of_le (mul_pos (Real.exp_pos _) (sub_pos.mpr h)) ho
      rw [abs_of_pos hpos, abs_of_pos (sub_pos.mpr h)]
  have hev : ∀ᶠ b in 𝓝[Icc (-Real.log 5) 0 \ {ℓ₀}] ℓ₀, b ∈ Icc (-Real.log 5) 0 \ {ℓ₀} :=
    self_mem_nhdsWithin
  have hDCT : Tendsto (fun b => ∫ θ in (0)..(2 * Real.pi), A b θ)
      (𝓝[Icc (-Real.log 5) 0 \ {ℓ₀}] ℓ₀)
      (𝓝 (∫ θ in (0)..(2 * Real.pi), deriv (shiftRate η κ θ) (shiftCurve η κ 0 ℓ₀ θ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => 50 * η) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [hev] with b hb
      exact (hAc b hb.2).aestronglyMeasurable
    · filter_upwards [hev] with b hb
      refine Eventually.of_forall fun θ hθ => ?_
      rw [uIoc_of_le hpi] at hθ
      obtain ⟨hb0, hb1⟩ := shift_curve hη hc hκ 0 b
      have ha := shift_strip hη hc hκ hb1 (by rw [hb0]; exact hb.1) θ hθ.1.le
      have hl := shift_strip hη hc hκ hL (by rw [hL0]; exact h0) θ hθ.1.le
      show ‖(shiftField η κ θ (shiftCurve η κ 0 b θ) -
        shiftField η κ θ (shiftCurve η κ 0 ℓ₀ θ)) /
        (shiftCurve η κ 0 b θ - shiftCurve η κ 0 ℓ₀ θ)‖ ≤ 50 * η
      rw [shift_field_eq ha, shift_field_eq hl, Real.norm_eq_abs, abs_le]
      obtain ⟨h1, h2⟩ := hsec θ _ _ ha hl (hne b hb.2 θ)
      constructor <;> linarith
    · refine Eventually.of_forall fun θ hθ => ?_
      rw [uIoc_of_le hpi] at hθ
      have hl := shift_strip hη hc hκ hL (by rw [hL0]; exact h0) θ hθ.1.le
      obtain ⟨d, hd, -⟩ := shift_slope (θ := θ) hη hc hκ hl
      rw [hd.deriv]
      have hg : Tendsto (fun b => shiftCurve η κ 0 b θ) (𝓝[Icc (-Real.log 5) 0 \ {ℓ₀}] ℓ₀)
          (𝓝[≠] (shiftCurve η κ 0 ℓ₀ θ)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · rw [Metric.tendsto_nhds]
          intro ε hε
          filter_upwards [hev, nhdsWithin_le_nhds (Metric.ball_mem_nhds ℓ₀ hε)] with b hb hbε
          obtain ⟨hb0, hb1⟩ := shift_curve hη hc hκ 0 b
          have hcon := shift_contraction hη hc hκ hb1 hL (by rw [hb0]; exact hb.1)
            (by rw [hL0]; exact h0) θ hθ.1.le
          rw [hb0, hL0] at hcon
          rw [Real.dist_eq]
          have he1 : Real.exp (-(η / 10) * (θ - 0)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [hθ.1])
          calc |shiftCurve η κ 0 b θ - shiftCurve η κ 0 ℓ₀ θ|
              ≤ Real.exp (-(η / 10) * (θ - 0)) * |b - ℓ₀| := hcon
            _ ≤ 1 * |b - ℓ₀| := mul_le_mul_of_nonneg_right he1 (abs_nonneg _)
            _ < ε := by rw [one_mul, ← Real.dist_eq]; exact hbε
        · filter_upwards [hev] with b hb
          exact hne b hb.2 θ
      refine (hd.tendsto_slope.comp hg).congr' ?_
      filter_upwards [hev] with b hb
      obtain ⟨hb0, hb1⟩ := shift_curve hη hc hκ 0 b
      have ha := shift_strip hη hc hκ hb1 (by rw [hb0]; exact hb.1) θ hθ.1.le
      show slope (shiftRate η κ θ) (shiftCurve η κ 0 ℓ₀ θ) (shiftCurve η κ 0 b θ) =
        (shiftField η κ θ (shiftCurve η κ 0 b θ) - shiftField η κ θ (shiftCurve η κ 0 ℓ₀ θ)) /
          (shiftCurve η κ 0 b θ - shiftCurve η κ 0 ℓ₀ θ)
      rw [slope_def_field, shift_field_eq ha, shift_field_eq hl]
  have hderiv : HasDerivWithinAt (shiftTurn η κ)
      (Real.exp (∫ θ in (0)..(2 * Real.pi), deriv (shiftRate η κ θ) (shiftCurve η κ 0 ℓ₀ θ)))
      (Icc (-Real.log 5) 0) ℓ₀ := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    refine ((Real.continuous_exp.tendsto _).comp hDCT).congr' ?_
    filter_upwards [hev] with b hb
    exact (hslope b hb.1 hb.2).symm
  have hbd : ∀ᶠ b in 𝓝[Icc (-Real.log 5) 0 \ {ℓ₀}] ℓ₀,
      -(100 * Real.pi * η) ≤ ∫ θ in (0)..(2 * Real.pi), A b θ ∧
        ∫ θ in (0)..(2 * Real.pi), A b θ ≤ -(Real.pi * η / 5) := by
    filter_upwards [hev] with b hb
    have hr := shift_return hη hc hκ hb.1 h0 hb.2
    rw [← slope_def_field, hslope b hb.1 hb.2, Real.exp_le_exp, Real.exp_le_exp] at hr
    exact hr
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
  exact ⟨hderiv, ge_of_tendsto hDCT (hbd.mono fun _ h => h.1),
    le_of_tendsto hDCT (hbd.mono fun _ h => h.2)⟩

end Clipping
