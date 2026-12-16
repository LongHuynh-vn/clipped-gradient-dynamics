module

public import Clipping.HyperbolicTurn

@[expose] public section
noncomputable section
namespace Clipping
open Matrix WithLp Set Filter Polynomial
open scoped Topology NNReal

/-!
# Hyperbolicity of the periodic orbit for the eight losses

The flow of the eight losses multiplied by 2c (cap c) has an attracting periodic orbit through
η e^{ℓ₀} p(0), where ℓ₀ is the fixed point of the one-turn map, with period the return time. The
derivative D of the time-T map at that point has characteristic polynomial (X - 1)(X - μ)(X - ν),
where μ is the derivative of the one-turn map at ℓ₀ and ν is the vertical multiplier, both in
(0, 1).
-/

/-- The field of the eight losses multiplied by 2c is globally Lipschitz. -/
theorem flowCap_lipschitz {c : ℝ} (hc0 : 0 < c) (η : ℝ) :
    ∃ K, LipschitzWith K (flowCapField c η) := by
  obtain ⟨K, hK⟩ := (flow_eight_lipschitz (c := 1 / 2) (by norm_num) η).1
  have he : flowCapField c η = fun x => (2 * c) • clippedField (1 / 2) η x :=
    funext (flow_cap_scale hc0 η)
  rw [he]
  exact ⟨_, (lipschitzWith_smul (2 * c)).comp hK⟩

/-- The flow of the eight-loss field: Φ 0 = id and every t ↦ Φ t x is a solution on ℝ. -/
theorem flowCap_flow {c : ℝ} (hc0 : 0 < c) (η : ℝ) :
    ∃ Φ : ℝ → Coord → Coord, (∀ x, Φ 0 x = x) ∧
      ∀ t x, HasDerivAt (fun s => Φ s x) (flowCapField c η (Φ t x)) t := by
  obtain ⟨K, hK⟩ := flowCap_lipschitz hc0 η
  choose Φ hΦ using fun x => (ode_lipschitz_existsUnique hK x).exists
  exact ⟨fun t x => Φ x t, fun x => (hΦ x).1, fun t x => (hΦ x).2 t⟩

/-- The eight-loss field is smooth (here C¹) on the Euclidean ball ‖x‖ < 2η, where all gradients
are saturated and the field is c F_η. -/
theorem flowCap_contDiffAt {c η : ℝ} (hc0 : 0 < c) (hη : 0 ≤ η) (hc : η ≤ cap) {x : Coord}
    (hx : length3 x < 2 * η) : ContDiffAt ℝ 1 (flowCapField c η) x := by
  have hsat : ∀ p, length3 (sampleGrad η p x) ≠ 0 := fun p =>
    (lt_trans (by norm_num) (wide_saturated hη hc x hx.le p)).ne'
  refine ((unit_contDiffAt (n := 1) hsat).const_smul c).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt length3_continuous continuous_const).mem_nhds hx] with y hy
  exact cap_wide hη hc hc0 y hy.le

/-- On the annulus the eight-loss field is c times the unshifted field F_η. -/
theorem flowCap_annulus {c η : ℝ} (hc0 : 0 < c) (hη : 0 ≤ η) (hc : η ≤ cap) :
    ∀ x ∈ planarAnnulus η, flowCapField c η x = c • shiftUnit η (fun _ => 0) x := fun x hx => by
  rw [shiftUnit_zero, cap_wide hη hc hc0 x (by linarith [hx.2.2])]

/-- The time-T map of the eight-loss flow at η e^{ℓ₀} p(0), for a fixed point ℓ₀ of the
one-turn map strictly inside the strip with derivative μ there and T the return time: for every
flow Φ the time-T map is differentiable there, and every derivative D fixes the field vector,
maps η e^{ℓ₀} p(0) to μ times itself plus a multiple of the field vector, multiplies the vertical
component by the vertical multiplier ν = exp(-c ∫₀ᵀ λ(Φ t x₀) dt), and has characteristic
polynomial (X - 1)(X - μ)(X - ν). -/
theorem eight_time_map {η c : ℝ} (hη : 0 < η) (hc : η ≤ cap) (hc0 : 0 < c) {ℓ₀ μ : ℝ}
    (hℓ₀ : ℓ₀ ∈ Ioo (-Real.log 5) 0) (hfix : oneTurn η ℓ₀ = ℓ₀)
    (hμ : HasDerivAt (oneTurn η) μ ℓ₀) {Φ : ℝ → Coord → Coord} (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦ : ∀ t x, HasDerivAt (fun s => Φ s x) (flowCapField c η (Φ t x)) t) :
    (∃ D : Coord →L[ℝ] Coord,
      HasFDerivAt (Φ (returnTime c η (fun _ => 0) ℓ₀)) D (polarPoint η ℓ₀)) ∧
    ∀ D : Coord →L[ℝ] Coord,
      HasFDerivAt (Φ (returnTime c η (fun _ => 0) ℓ₀)) D (polarPoint η ℓ₀) →
      D (flowCapField c η (polarPoint η ℓ₀)) = flowCapField c η (polarPoint η ℓ₀) ∧
      (∃ β : ℝ, D (polarPoint η ℓ₀) =
        μ • polarPoint η ℓ₀ + β • flowCapField c η (polarPoint η ℓ₀)) ∧
      (∀ v, D v 2 = v 2 * Real.exp (-(c * ∫ t in (0)..(returnTime c η (fun _ => 0) ℓ₀),
        verticalRate η (Φ t (polarPoint η ℓ₀))))) ∧
      LinearMap.charpoly (D : Coord →ₗ[ℝ] Coord) = (X - C 1) * ((X - C μ) *
        (X - C (Real.exp (-(c * ∫ t in (0)..(returnTime c η (fun _ => 0) ℓ₀),
          verticalRate η (Φ t (polarPoint η ℓ₀))))))) := by
  obtain ⟨K, hK⟩ := flowCap_lipschitz hc0 η
  have hS : ℓ₀ ∈ Icc (-Real.log 5) 0 := Ioo_subset_Icc_self hℓ₀
  have hG := flowCap_annulus hc0 hη.le hc
  have hfix' : shiftTurn η (fun _ => 0) ℓ₀ = ℓ₀ := by rw [shiftTurn_zero]; exact hfix
  have hμ' : HasDerivAt (shiftTurn η (fun _ => 0)) μ ℓ₀ := by rw [shiftTurn_zero]; exact hμ
  obtain ⟨hT0, hret, -⟩ := polar_return hη hc smallShift_zero hc0 hK hG hS
    (fun t => hΦ t (polarPoint η ℓ₀)) (hΦ0 _)
  rw [hfix'] at hret
  set T := returnTime c η (fun _ => 0) ℓ₀ with hTdef
  have hγ : ∀ t, HasDerivAt (fun s => Φ s (polarPoint η ℓ₀))
      (flowCapField c η (Φ t (polarPoint η ℓ₀))) t := fun t => hΦ t _
  have hper : Function.Periodic (fun t => Φ t (polarPoint η ℓ₀)) T := fun t => by
    show Φ (t + T) (polarPoint η ℓ₀) = Φ t (polarPoint η ℓ₀)
    rw [lipschitz_flow_add hK hΦ hΦ0 t T, hret]
  have hA : ∀ t, Φ t (polarPoint η ℓ₀) ∈ planarAnnulus η := by
    have hfw := shift_forward hη hc smallShift_zero hc0 hK hG hγ
      (by rw [hΦ0]; exact polar_mem hη hS 0)
    intro t
    obtain ⟨n, hn⟩ := exists_nat_ge (-t / T)
    have htn : 0 ≤ t + n * T := by rw [div_le_iff₀ hT0] at hn; linarith
    have h : Φ (t + n * T) (polarPoint η ℓ₀) = Φ t (polarPoint η ℓ₀) := hper.nat_mul n t
    rw [← h]
    exact hfw _ htn
  obtain ⟨D₁, hJ, hD₁, hvar⟩ := coord_flow_hasFDerivAt hK hΦ hΦ0 (R := 2 * η)
    (fun x hx => flowCap_contDiffAt hc0 hη.le hc hx) (by linarith) hT0.le
    (fun t _ => (hA t).2.2)
  refine ⟨⟨D₁, hD₁⟩, fun D hD => ?_⟩
  obtain rfl : D = D₁ := hD.unique hD₁
  obtain ⟨-, hvert, -⟩ := orbit_vertical hη hc hc0 hT0 hγ hA
  have hγc : Continuous fun t => Φ t (polarPoint η ℓ₀) :=
    continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  have hAc : Continuous fun t => fderiv ℝ (flowCapField c η) (Φ t (polarPoint η ℓ₀)) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have h1 : ContinuousAt (fderiv ℝ (flowCapField c η)) (Φ t (polarPoint η ℓ₀)) :=
      ((flowCap_contDiffAt hc0 hη.le hc (lt_of_le_of_lt (hA t).2.2 (by linarith))).fderiv_right
        (m := 0) (by norm_num)).continuousAt
    exact ContinuousAt.comp (f := fun s => Φ s (polarPoint η ℓ₀)) (x := t) h1
      hγc.continuousAt
  have hν : ∀ v, D v 2 = v 2 * Real.exp (-(c * ∫ t in (0)..T,
      verticalRate η (Φ t (polarPoint η ℓ₀)))) := by
    intro v
    obtain ⟨y, hy0, hy⟩ := ode_linear_vector_exists hAc 0 v
    have h1 := hvar y fun t _ => hy t
    rw [hy0] at h1
    rw [h1, ← hy0]
    exact (hvert y hy T hT0.le).1
  obtain ⟨h1, h2, h3⟩ := shift_spectrum hη hc smallShift_zero hc0 hK hG hΦ hΦ0 hℓ₀ hfix' hμ'
    hJ hD hν
  exact ⟨h1, h2, hν, h3⟩

/-- Proposition 3 with hyperbolicity in the spectrum form, for the flow of the eight losses
multiplied by 2c at any cap c > 0. There is a periodic solution γ in the annulus with minimal
period T, passing through γ(0) = η e^{ℓ₀} p(0), where ℓ₀ is the fixed point of the one-turn map,
strictly inside the strip, and T is the return time. A neighbourhood of the orbit containing a
tube around it is attracted exponentially. The orbit is a hyperbolic attracting periodic orbit in
the spectrum form: for every flow Φ of the field, every derivative D of the time-T map at γ(0)
fixes the field vector at γ(0), maps γ(0) to μ γ(0) plus a multiple of the field vector, multiplies
the vertical component by ν = exp(-c ∫₀ᵀ λ(γ t) dt), and has characteristic polynomial
(X - 1)(X - μ)(X - ν), where μ is the derivative of the one-turn map at ℓ₀; both μ and ν lie in
(0, 1). -/
theorem eight_hyperbolic {η c : ℝ} (hη : 0 < η) (hc : η ≤ cap) (hc0 : 0 < c) :
    ∃ γ : ℝ → Coord, ∃ T > 0, HyperbolicAttractingOrbit (flowCapField c η) γ T ∧
      (∀ t, γ t ∈ planarAnnulus η) ∧
      (∃ ρ > 0, ∀ x : Coord, (∃ s, length3 (x - γ s) ≤ ρ) → x ∈ nearAnnulus η) ∧
      (∀ δ : ℝ → Coord, (∀ t, HasDerivAt δ (flowCapField c η (δ t)) t) →
        δ 0 ∈ nearAnnulus η → ∀ t, 0 ≤ t → ∃ s, length3 (δ t - γ s) ≤
          (η * Real.log 5 + 2 * |δ 0 2|) * Real.exp (-(η ^ 2 * c * t / 600))) ∧
      ∃ ℓ₀ ∈ Ioo (-Real.log 5) 0, oneTurn η ℓ₀ = ℓ₀ ∧ γ 0 = polarPoint η ℓ₀ ∧
        T = returnTime c η (fun _ => 0) ℓ₀ ∧ ∃ μ : ℝ, HasDerivAt (oneTurn η) μ ℓ₀ ∧
        0 < μ ∧ μ < 1 ∧ 0 < Real.exp (-(c * ∫ t in (0)..T, verticalRate η (γ t))) ∧
        Real.exp (-(c * ∫ t in (0)..T, verticalRate η (γ t))) < 1 ∧
        ∀ Φ : ℝ → Coord → Coord, (∀ x, Φ 0 x = x) →
          (∀ t x, HasDerivAt (fun s => Φ s x) (flowCapField c η (Φ t x)) t) →
          ∀ D : Coord →L[ℝ] Coord, HasFDerivAt (Φ T) D (γ 0) →
            D (flowCapField c η (γ 0)) = flowCapField c η (γ 0) ∧
            (∃ β : ℝ, D (γ 0) = μ • γ 0 + β • flowCapField c η (γ 0)) ∧
            (∀ v, D v 2 = v 2 * Real.exp (-(c * ∫ t in (0)..T, verticalRate η (γ t)))) ∧
            LinearMap.charpoly (D : Coord →ₗ[ℝ] Coord) = (X - C 1) * ((X - C μ) *
              (X - C (Real.exp (-(c * ∫ t in (0)..T, verticalRate η (γ t)))))) := by
  obtain ⟨K, hK⟩ := flowCap_lipschitz hc0 η
  obtain ⟨Φ₀, hΦ00, hΦ0⟩ := flowCap_flow hc0 η
  obtain ⟨ℓ₀, ⟨hS, hfix⟩, -⟩ := oneTurn_fixed hη hc
  have hG := flowCap_annulus hc0 hη.le hc
  have hfix' : shiftTurn η (fun _ => 0) ℓ₀ = ℓ₀ := by rw [shiftTurn_zero]; exact hfix
  set T := returnTime c η (fun _ => 0) ℓ₀ with hTdef
  set γ : ℝ → Coord := fun t => Φ₀ t (polarPoint η ℓ₀) with hγdef
  obtain ⟨hT0, hret, hmin⟩ := polar_return hη hc smallShift_zero hc0 hK hG hS
    (fun t => hΦ0 t (polarPoint η ℓ₀)) (hΦ00 _)
  rw [hfix'] at hret
  have hγ : ∀ t, HasDerivAt γ (flowCapField c η (γ t)) t := fun t => hΦ0 t _
  have hγ0 : γ 0 = polarPoint η ℓ₀ := hΦ00 _
  have hper : Function.Periodic γ T := fun t => by
    show Φ₀ (t + T) (polarPoint η ℓ₀) = Φ₀ t (polarPoint η ℓ₀)
    rw [lipschitz_flow_add hK hΦ0 hΦ00 t T, hret]
  have hA : ∀ t, γ t ∈ planarAnnulus η := by
    have hfw := shift_forward hη hc smallShift_zero hc0 hK hG hγ
      (by rw [hγ0]; exact polar_mem hη hS 0)
    intro t
    obtain ⟨n, hn⟩ := exists_nat_ge (-t / T)
    have htn : 0 ≤ t + n * T := by rw [div_le_iff₀ hT0] at hn; linarith
    rw [← hper.nat_mul n t]
    exact hfw _ htn
  obtain ⟨m, M, hm, hM, hmM⟩ := orbit_interior hη hc hc0
    (fun x hx => cap_wide hη.le hc hc0 x (by linarith)) hT0 hγ hper hA
  have hℓ₀ : ℓ₀ ∈ Ioo (-Real.log 5) 0 := by
    have h0 := hmM 0
    have hlen : length3 (γ 0) = η * Real.exp ℓ₀ := by
      rw [hγ0, polarPoint, polar_scale, abs_of_pos (by positivity)]
    rw [hlen] at h0
    have he1 : 1 / 5 < Real.exp ℓ₀ := by nlinarith
    have he2 : Real.exp ℓ₀ < 1 := by nlinarith
    refine ⟨?_, Real.exp_lt_one_iff.mp he2⟩
    have h := Real.log_lt_log (by norm_num) he1
    rwa [Real.log_exp, one_div, Real.log_inv] at h
  obtain ⟨hder, hlo, hhi⟩ := hyperbolic_multiplier hη hc hS
  have hμ := hder.hasDerivAt (Icc_mem_nhds hℓ₀.1 hℓ₀.2)
  set μ := Real.exp (∫ θ in (0)..(2 * Real.pi), deriv (turnRate η θ) (turnCurve η 0 ℓ₀ θ))
    with hμdef
  have hμ0 : 0 < μ := Real.exp_pos _
  have hμ1 : μ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  obtain ⟨-, -, hν0, hν1, hν2⟩ := orbit_vertical hη hc hc0 hT0 hγ hA
  set ν := Real.exp (-(c * ∫ t in (0)..T, verticalRate η (γ t))) with hνdef
  have hlip : ∀ T : ℝ, ∃ K' : ℝ≥0, ∀ t ∈ Icc (-T) T,
      LipschitzWith K' ((fun _ : ℝ => flowCapField c η) t) := fun _ => ⟨K, fun _ _ => hK⟩
  have hflow : ∀ Φ : ℝ → Coord → Coord, (∀ x, Φ 0 x = x) →
      (∀ t x, HasDerivAt (fun s => Φ s x) (flowCapField c η (Φ t x)) t) →
      ∀ t, Φ t (polarPoint η ℓ₀) = γ t := fun Φ hΦ0' hΦ' t =>
    congrFun (ode_unique (f := fun _ => flowCapField c η) hlip (fun s => hΦ' s _) hγ
      (t₀ := 0) (by rw [hΦ0', hγ0])) t
  have hmain : ∀ Φ : ℝ → Coord → Coord, (∀ x, Φ 0 x = x) →
      (∀ t x, HasDerivAt (fun s => Φ s x) (flowCapField c η (Φ t x)) t) →
      (∃ D : Coord →L[ℝ] Coord, HasFDerivAt (Φ T) D (γ 0)) ∧
      ∀ D : Coord →L[ℝ] Coord, HasFDerivAt (Φ T) D (γ 0) →
        D (flowCapField c η (γ 0)) = flowCapField c η (γ 0) ∧
        (∃ β : ℝ, D (γ 0) = μ • γ 0 + β • flowCapField c η (γ 0)) ∧
        (∀ v, D v 2 = v 2 * ν) ∧
        LinearMap.charpoly (D : Coord →ₗ[ℝ] Coord) = (X - C 1) * ((X - C μ) * (X - C ν)) := by
    intro Φ hΦ0' hΦ'
    obtain ⟨hex, hall⟩ := eight_time_map hη hc hc0 hℓ₀ hfix hμ hΦ0' hΦ'
    have hrate : (fun t => verticalRate η (Φ t (polarPoint η ℓ₀))) =
        fun t => verticalRate η (γ t) := funext fun t => by rw [hflow Φ hΦ0' hΦ' t]
    simp only [hrate] at hall
    rw [hγ0]
    exact ⟨hex, hall⟩
  obtain ⟨⟨D₀, hD₀⟩, -⟩ := hmain Φ₀ hΦ00 hΦ0
  -- attraction, transferred from the orbit of `orbit_near`
  obtain ⟨γ₁, T₁, hT₁, hd₁, -, hp₁, -, -, -, -, -, -, hatt₁, ρ, hρ, htube₁⟩ :=
    orbit_near hη hc hc0
  have hγ₁c : Continuous γ₁ := continuous_iff_continuousAt.mpr fun t => (hd₁ t).continuousAt
  have hsub : ∀ t, γ t ∈ range γ₁ := by
    have hb : ∀ t, 0 ≤ t → ∃ s, length3 (γ t - γ₁ s) ≤
        (η * Real.log 5 + 2 * |γ 0 2|) * Real.exp (-(η ^ 2 * c / 600 * t)) := fun t ht => by
      obtain ⟨-, -, s, hs⟩ := hatt₁ γ (Or.inl hγ) (planar_near hη.le (hA 0)) t ht
      exact ⟨s, by rw [show η ^ 2 * c / 600 * t = η ^ 2 * c * t / 600 by ring]; exact hs⟩
    exact attract_closed hT₁ hT0 (by positivity) hγ₁c hp₁ hper hb
  obtain ⟨s₀, hs₀⟩ := hsub 0
  have hshift : ∀ s, γ₁ s = γ (s - s₀) := by
    have h := ode_unique (f := fun _ => flowCapField c η) hlip (γ := fun u => γ₁ (u + s₀))
      (δ := γ) (fun u => (hd₁ (u + s₀)).comp_add_const u s₀) hγ (t₀ := 0) (by simp [hs₀])
    intro s
    have h' := congrFun h (s - s₀)
    simpa using h'
  obtain ⟨hD₀a, -, -, hD₀c⟩ := (hmain Φ₀ hΦ00 hΦ0).2 D₀ hD₀
  have hroots := roots_in_disc (abs_lt.mpr ⟨by linarith, hμ1⟩)
    (abs_lt.mpr ⟨by linarith, lt_of_le_of_lt hν1 hν2⟩)
  refine ⟨γ, T, hT0, ⟨hT0, hγ, hper, fun t ht => hmin t ht, Φ₀, hΦ00, hΦ0, D₀, hD₀, _, hD₀c,
    hroots⟩, hA, ⟨ρ, hρ, fun x ⟨s, hs⟩ => htube₁ x ⟨s + s₀, ?_⟩⟩, fun δ hδ h0 t ht => ?_,
    ℓ₀, hℓ₀, hfix, hγ0, rfl, μ, hμ, hμ0, hμ1, hν0, lt_of_le_of_lt hν1 hν2,
    fun Φ hΦ0' hΦ' => (hmain Φ hΦ0' hΦ').2⟩
  · rw [hshift, add_sub_cancel_right]
    exact hs
  · obtain ⟨-, -, s, hs⟩ := hatt₁ δ (Or.inl hδ) h0 t ht
    exact ⟨s - s₀, by rw [← hshift]; exact hs⟩

/-- The eight losses `eightU`, `eightA` (cap c > 0, 0 < η ≤ cap): the field of equation (1) with
equal weights 1/8 has a periodic orbit γ with minimal period T that is both an attracting
periodic orbit and a hyperbolic attracting periodic orbit in the spectrum form. Explicitly,
γ(0) = η e^{ℓ₀} p(0) with ℓ₀ the fixed point of the one-turn map, and for every flow Φ of the
field every derivative D of the time-T map at γ(0) has characteristic polynomial
(X - 1)(X - μ)(X - ν), where μ ∈ (0, 1) is the derivative of the one-turn map at ℓ₀ and
ν = exp(-c ∫₀ᵀ λ(γ t) dt) ∈ (0, 1) is the vertical multiplier. -/
theorem eight_orbit_hyperbolic {c η : ℝ} (hc : 0 < c) (hη : 0 < η) (hcap : η ≤ cap) :
    ∃ γ T, AttractingPeriodicOrbit
        (clippedFlow c fun i => quadraticLoss (eightU c i) (eightA c η i)) γ T ∧
      HyperbolicAttractingOrbit
        (clippedFlow c fun i => quadraticLoss (eightU c i) (eightA c η i)) γ T ∧
      ∃ ℓ₀ μ ν : ℝ, oneTurn η ℓ₀ = ℓ₀ ∧ γ 0 = toLp 2 (polarPoint η ℓ₀) ∧
        HasDerivAt (oneTurn η) μ ℓ₀ ∧ 0 < μ ∧ μ < 1 ∧
        ν = Real.exp (-(c * ∫ t in (0)..T, verticalRate η (ofLp (γ t)))) ∧ 0 < ν ∧ ν < 1 ∧
        ∀ Φ : ℝ → V ℝ → V ℝ, (∀ x, Φ 0 x = x) →
          (∀ t x, HasDerivAt (fun s => Φ s x)
            (clippedFlow c (fun i => quadraticLoss (eightU c i) (eightA c η i)) (Φ t x)) t) →
          ∀ D : V ℝ →L[ℝ] V ℝ, HasFDerivAt (Φ T) D (γ 0) →
            LinearMap.charpoly (D : V ℝ →ₗ[ℝ] V ℝ) = (X - C 1) * ((X - C μ) * (X - C ν)) := by
  obtain ⟨γ, T, hT, hhyp, -, ⟨ρ, hρ, htube⟩, hatt, ℓ₀, -, hfix, hγ0, -, μ, hμ, hμ0, hμ1, hν0,
    hν1, hall⟩ := eight_hyperbolic hη hcap hc
  obtain ⟨L, hL⟩ : ∃ L : Coord ≃L[ℝ] V ℝ, ⇑L = toLp 2 :=
    ⟨(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm, rfl⟩
  have hhyp' := hyperbolic_map L (fun x => by rw [hL]; exact eight_flow c η x) hhyp
  rw [hL] at hhyp'
  obtain ⟨-, hd, hp, hmin, -⟩ := hhyp
  refine ⟨fun t => toLp 2 (γ t), T, attracting_of_coord (eight_flow c η) hT hd hp hmin hρ htube
    (C := η * Real.log 5 + 2 * (η ^ 3 / 1000)) (r := η ^ 2 * c / 600) (by positivity)
    fun δ hδ hN t ht => ?_, hhyp', ℓ₀, μ, _, hfix, by simp only [hγ0], hμ, hμ0, hμ1, by simp,
    hν0, hν1,
    charpoly_of_coord (eight_flow c η) fun Φ hΦ0 hΦ D hD => (hall Φ hΦ0 hΦ D hD).2.2.2⟩
  obtain ⟨s, hs⟩ := hatt δ hδ hN t ht
  refine ⟨s, hs.trans ?_⟩
  have h3 : |δ 0 2| ≤ η ^ 3 / 1000 := hN.2.2
  rw [show η ^ 2 * c / 600 * t = η ^ 2 * c * t / 600 by ring]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-- Theorem 1(2) in dimension three with hyperbolicity in the spectrum form. For every
B > K = 5 + 4√2 and every cap c > 0 there are eight quadratic losses fᵢ(v) = ⟪uᵢ, v⟫ + ½ ⟪v, Aᵢ v⟫
on ℝ³ with all the properties of `sharpness_three` (self-adjoint Hessians, strong convexity,
positive eigenvalues with condition numbers below B, equilibrium at the strict minimizer of the
mean loss), such that the field of equation (1) with equal weights 1/8 has a periodic orbit γ
with minimal period T that is both an attracting periodic orbit and a hyperbolic attracting
periodic orbit in the spectrum form: for every flow Φ of the field every derivative D of the
time-T map at γ(0) has characteristic polynomial (X - 1)(X - μ)(X - ν), where μ ∈ (0, 1) is the
derivative at its fixed point ℓ₀ of the one-turn map for η = `etaFor B`, γ(0) = η e^{ℓ₀} p(0),
and ν = exp(-c ∫₀ᵀ λ(γ t) dt) ∈ (0, 1) is the vertical multiplier. -/
theorem sharpness_three_hyperbolic {B c : ℝ} (hB : K < B) (hc : 0 < c) :
    ∃ (u : Fin 8 → V ℝ) (A : Fin 8 → V ℝ →L[ℝ] V ℝ),
      (∀ i, IsSelfAdjoint (A i) ∧
        ∀ x, fderiv ℝ (_root_.gradient (quadraticLoss (u i) (A i))) x = A i) ∧
      (∃ m > 0, ∀ i, StrongConvexOn univ m (quadraticLoss (u i) (A i))) ∧
      (∀ i μ, Module.End.HasEigenvalue (A i : V ℝ →ₗ[ℝ] V ℝ) μ → 0 < μ) ∧
      (∀ i μ ν, Module.End.HasEigenvalue (A i : V ℝ →ₗ[ℝ] V ℝ) μ →
        Module.End.HasEigenvalue (A i : V ℝ →ₗ[ℝ] V ℝ) ν → μ < B * ν) ∧
      (∃ γ T, AttractingPeriodicOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T ∧
        HyperbolicAttractingOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T ∧
        ∃ ℓ₀ μ ν : ℝ, oneTurn (etaFor B) ℓ₀ = ℓ₀ ∧ γ 0 = toLp 2 (polarPoint (etaFor B) ℓ₀) ∧
          HasDerivAt (oneTurn (etaFor B)) μ ℓ₀ ∧ 0 < μ ∧ μ < 1 ∧
          ν = Real.exp (-(c * ∫ t in (0)..T, verticalRate (etaFor B) (ofLp (γ t)))) ∧
          0 < ν ∧ ν < 1 ∧
          ∀ Φ : ℝ → V ℝ → V ℝ, (∀ x, Φ 0 x = x) →
            (∀ t x, HasDerivAt (fun s => Φ s x)
              (clippedFlow c (fun i => quadraticLoss (u i) (A i)) (Φ t x)) t) →
            ∀ D : V ℝ →L[ℝ] V ℝ, HasFDerivAt (Φ T) D (γ 0) →
              LinearMap.charpoly (D : V ℝ →ₗ[ℝ] V ℝ) = (X - C 1) * ((X - C μ) * (X - C ν))) ∧
      ∃ x₀, (∀ x, x ≠ x₀ → (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x₀ <
          (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x) ∧
        clippedFlow c (fun i => quadraticLoss (u i) (A i)) x₀ = 0 := by
  obtain ⟨hη, hcap, -, -, -⟩ := condition_budget hB
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := eight_losses hB hc
  exact ⟨eightU c, eightA c (etaFor B), h1, h2, h3, h4, eight_orbit_hyperbolic hc hη hcap, h6⟩

end Clipping
