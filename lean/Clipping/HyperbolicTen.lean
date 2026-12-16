module

public import Clipping.HyperbolicEight

@[expose] public section
noncomputable section
namespace Clipping
open Matrix WithLp Set Filter Polynomial
open scoped Topology NNReal RealInnerProductSpace

/-!
# Hyperbolicity of the periodic orbit for the ten losses

For M above `tenThreshold`, the ten-loss flow has an attracting periodic orbit through
η e^{ℓ₀} p(0), where ℓ₀ is the fixed point of the one-turn map of the shifted polar equation,
with period the return time. The derivative D of the time-T map at that point has characteristic
polynomial (X - 1)(X - μ)(X - ν), where μ is the derivative of the shifted one-turn map at ℓ₀ and
ν is the vertical multiplier, both in (0, 1).
-/

/-- The time-T map of the ten-loss flow at η e^{ℓ₀} p(0), for M above the threshold, a fixed
point ℓ₀ of the shifted one-turn map strictly inside the strip with derivative μ there, and T the
return time: for every flow Φ the time-T map is differentiable there, and every derivative D
fixes the field vector, maps η e^{ℓ₀} p(0) to μ times itself plus a multiple of the field
vector, multiplies the vertical component by the vertical multiplier
ν = exp(∫₀ᵀ (DG(Φ t x₀) e₃)₃ dt), and has characteristic polynomial (X - 1)(X - μ)(X - ν). -/
theorem ten_time_map {c η l M : ℝ} (hc0 : 0 < c) (hη : 0 < η) (hc : η ≤ cap)
    (hM : tenThreshold c η l ≤ M) {ℓ₀ μ : ℝ} (hℓ₀ : ℓ₀ ∈ Ioo (-Real.log 5) 0)
    (hfix : shiftTurn η (tenShift c η l M) ℓ₀ = ℓ₀)
    (hμ : HasDerivAt (shiftTurn η (tenShift c η l M)) μ ℓ₀) {Φ : ℝ → Coord → Coord}
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦ : ∀ t x, HasDerivAt (fun s => Φ s x) (tenFlow c η l M (Φ t x)) t) :
    (∃ D : Coord →L[ℝ] Coord, HasFDerivAt
      (Φ (returnTime (8 / 10 * c) η (tenShift c η l M) ℓ₀)) D (polarPoint η ℓ₀)) ∧
    ∀ D : Coord →L[ℝ] Coord,
      HasFDerivAt (Φ (returnTime (8 / 10 * c) η (tenShift c η l M) ℓ₀)) D (polarPoint η ℓ₀) →
      D (tenFlow c η l M (polarPoint η ℓ₀)) = tenFlow c η l M (polarPoint η ℓ₀) ∧
      (∃ β : ℝ, D (polarPoint η ℓ₀) =
        μ • polarPoint η ℓ₀ + β • tenFlow c η l M (polarPoint η ℓ₀)) ∧
      (∀ v, D v 2 = v 2 * Real.exp
        (∫ t in (0)..(returnTime (8 / 10 * c) η (tenShift c η l M) ℓ₀),
          fderiv ℝ (tenFlow c η l M) (Φ t (polarPoint η ℓ₀)) verticalDir 2)) ∧
      LinearMap.charpoly (D : Coord →ₗ[ℝ] Coord) = (X - C 1) * ((X - C μ) *
        (X - C (Real.exp (∫ t in (0)..(returnTime (8 / 10 * c) η (tenShift c η l M) ℓ₀),
          fderiv ℝ (tenFlow c η l M) (Φ t (polarPoint η ℓ₀)) verticalDir 2)))) := by
  obtain ⟨hκ, hρM, hε, hR0, hR1, hR2, hG, K, hK⟩ := tenloss_setup (l := l) hc0 hη hc hM
  have hk : (0 : ℝ) < 8 / 10 * c := by positivity
  have hGA := shift_on_annulus hR1 hG
  have hS : ℓ₀ ∈ Icc (-Real.log 5) 0 := Ioo_subset_Icc_self hℓ₀
  obtain ⟨hT0, hret, -⟩ := polar_return hη hc hκ hk hK hGA hS
    (fun t => hΦ t (polarPoint η ℓ₀)) (hΦ0 _)
  rw [hfix] at hret
  set T := returnTime (8 / 10 * c) η (tenShift c η l M) ℓ₀ with hTdef
  have hγ : ∀ t, HasDerivAt (fun s => Φ s (polarPoint η ℓ₀))
      (tenFlow c η l M (Φ t (polarPoint η ℓ₀))) t := fun t => hΦ t _
  have hper : Function.Periodic (fun t => Φ t (polarPoint η ℓ₀)) T := fun t => by
    show Φ (t + T) (polarPoint η ℓ₀) = Φ t (polarPoint η ℓ₀)
    rw [lipschitz_flow_add hK hΦ hΦ0 t T, hret]
  have hA : ∀ t, Φ t (polarPoint η ℓ₀) ∈ planarAnnulus η := by
    have hfw := shift_forward hη hc hκ hk hK hGA hγ (by rw [hΦ0]; exact polar_mem hη hS 0)
    intro t
    obtain ⟨n, hn⟩ := exists_nat_ge (-t / T)
    have htn : 0 ≤ t + n * T := by rw [div_le_iff₀ hT0] at hn; linarith
    have h : Φ (t + n * T) (polarPoint η ℓ₀) = Φ t (polarPoint η ℓ₀) := hper.nat_mul n t
    rw [← h]
    exact hfw _ htn
  obtain ⟨m, M', -, hM', hmM⟩ := shift_interior hη hc hκ hε hk hR0 hR1 hR2 hG hT0 hγ hper hA
  have he : ‖tenAxis‖ = 1 := by simp [tenAxis]
  have hsm : ∀ x, length3 x < η → ContDiffAt ℝ 1 (tenFlow c η l M) x := fun x hx =>
    tenloss_contDiffAt hc0 hη.le hc (tenB c η l) he hρM hx
  obtain ⟨D₁, hJ, hD₁, hvar⟩ := coord_flow_hasFDerivAt hK hΦ hΦ0 hsm hM' hT0.le
    (fun t _ => (hmM t).2)
  refine ⟨⟨D₁, hD₁⟩, fun D hD => ?_⟩
  obtain rfl : D = D₁ := hD.unique hD₁
  obtain ⟨-, hvert, -⟩ := tenloss_vertical hc0 hη hc hM hT0 hγ hper hA
  have hγc : Continuous fun t => Φ t (polarPoint η ℓ₀) :=
    continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  have hAc : Continuous fun t => fderiv ℝ (tenFlow c η l M) (Φ t (polarPoint η ℓ₀)) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have h1 : ContinuousAt (fderiv ℝ (tenFlow c η l M)) (Φ t (polarPoint η ℓ₀)) :=
      ((hsm _ ((hmM t).2.trans_lt hM')).fderiv_right (m := 0) (by norm_num)).continuousAt
    exact ContinuousAt.comp (f := fun s => Φ s (polarPoint η ℓ₀)) (x := t) h1
      hγc.continuousAt
  have hν : ∀ v, D v 2 = v 2 * Real.exp (∫ t in (0)..T,
      fderiv ℝ (tenFlow c η l M) (Φ t (polarPoint η ℓ₀)) verticalDir 2) := by
    intro v
    obtain ⟨y, hy0, hy⟩ := ode_linear_vector_exists hAc 0 v
    have h1 := hvar y fun t _ => hy t
    rw [hy0] at h1
    rw [h1, ← hy0]
    exact hvert y hy T
  obtain ⟨h1, h2, h3⟩ := shift_spectrum hη hc hκ hk hK hGA hΦ hΦ0 hℓ₀ hfix hμ hJ hD hν
  exact ⟨h1, h2, hν, h3⟩

/-- Theorem 1(3), the ten-loss orbit with hyperbolicity in the spectrum form, for M above the
threshold. There is a periodic solution γ of the ten-loss flow in the annulus with minimal period
T, passing through γ(0) = η e^{ℓ₀} p(0), where ℓ₀ is the fixed point of the shifted one-turn map,
strictly inside the strip, and T is the return time. A neighbourhood of the orbit containing a
tube around it is attracted exponentially. The orbit is a hyperbolic attracting periodic orbit in
the spectrum form: for every flow Φ of the field, every derivative D of the time-T map at γ(0)
fixes the field vector at γ(0), maps γ(0) to μ γ(0) plus a multiple of the field vector,
multiplies the vertical component by ν = exp(∫₀ᵀ (DG(γ t) e₃)₃ dt), and has characteristic
polynomial (X - 1)(X - μ)(X - ν), where μ is the derivative of the shifted one-turn map at ℓ₀;
both μ and ν lie in (0, 1). -/
theorem tenloss_hyperbolic {c η l M : ℝ} (hc0 : 0 < c) (hη : 0 < η) (hc : η ≤ cap)
    (hM : tenThreshold c η l ≤ M) :
    ∃ γ : ℝ → Coord, ∃ T > 0, HyperbolicAttractingOrbit (tenFlow c η l M) γ T ∧
      (∀ t, γ t ∈ planarAnnulus η) ∧
      (∃ ρ > 0, ∀ x : Coord, (∃ s, length3 (x - γ s) ≤ ρ) → x ∈ nearAnnulus η) ∧
      (∀ δ : ℝ → Coord, (∀ t, HasDerivAt δ (tenFlow c η l M (δ t)) t) →
        δ 0 ∈ nearAnnulus η → ∀ t, 0 ≤ t → ∃ s, length3 (δ t - γ s) ≤
          (η * Real.log 5 + 2 * |δ 0 2|) * Real.exp (-(η ^ 2 * (8 / 10 * c) * t / 600))) ∧
      ∃ ℓ₀ ∈ Ioo (-Real.log 5) 0, shiftTurn η (tenShift c η l M) ℓ₀ = ℓ₀ ∧
        γ 0 = polarPoint η ℓ₀ ∧ T = returnTime (8 / 10 * c) η (tenShift c η l M) ℓ₀ ∧
        ∃ μ : ℝ, HasDerivAt (shiftTurn η (tenShift c η l M)) μ ℓ₀ ∧ 0 < μ ∧ μ < 1 ∧
        0 < Real.exp (∫ t in (0)..T, fderiv ℝ (tenFlow c η l M) (γ t) verticalDir 2) ∧
        Real.exp (∫ t in (0)..T, fderiv ℝ (tenFlow c η l M) (γ t) verticalDir 2) < 1 ∧
        ∀ Φ : ℝ → Coord → Coord, (∀ x, Φ 0 x = x) →
          (∀ t x, HasDerivAt (fun s => Φ s x) (tenFlow c η l M (Φ t x)) t) →
          ∀ D : Coord →L[ℝ] Coord, HasFDerivAt (Φ T) D (γ 0) →
            D (tenFlow c η l M (γ 0)) = tenFlow c η l M (γ 0) ∧
            (∃ β : ℝ, D (γ 0) = μ • γ 0 + β • tenFlow c η l M (γ 0)) ∧
            (∀ v, D v 2 = v 2 *
              Real.exp (∫ t in (0)..T, fderiv ℝ (tenFlow c η l M) (γ t) verticalDir 2)) ∧
            LinearMap.charpoly (D : Coord →ₗ[ℝ] Coord) = (X - C 1) * ((X - C μ) * (X - C
              (Real.exp (∫ t in (0)..T, fderiv ℝ (tenFlow c η l M) (γ t) verticalDir 2)))) := by
  obtain ⟨hκ, -, hε, hR0, hR1, hR2, hG, K, hK⟩ := tenloss_setup (l := l) hc0 hη hc hM
  have hk : (0 : ℝ) < 8 / 10 * c := by positivity
  have hGA := shift_on_annulus hR1 hG
  obtain ⟨Φ₀, hΦ00, hΦ0⟩ : ∃ Φ : ℝ → Coord → Coord, (∀ x, Φ 0 x = x) ∧
      ∀ t x, HasDerivAt (fun s => Φ s x) (tenFlow c η l M (Φ t x)) t := by
    choose Φ hΦ using fun x => (ode_lipschitz_existsUnique hK x).exists
    exact ⟨fun t x => Φ x t, fun x => (hΦ x).1, fun t x => (hΦ x).2 t⟩
  obtain ⟨ℓ₀, ⟨hS, hfix⟩, -⟩ := shiftTurn_fixed hη hc hκ
  set T := returnTime (8 / 10 * c) η (tenShift c η l M) ℓ₀ with hTdef
  set γ : ℝ → Coord := fun t => Φ₀ t (polarPoint η ℓ₀) with hγdef
  obtain ⟨hT0, hret, hmin⟩ := polar_return hη hc hκ hk hK hGA hS
    (fun t => hΦ0 t (polarPoint η ℓ₀)) (hΦ00 _)
  rw [hfix] at hret
  have hγ : ∀ t, HasDerivAt γ (tenFlow c η l M (γ t)) t := fun t => hΦ0 t _
  have hγ0 : γ 0 = polarPoint η ℓ₀ := hΦ00 _
  have hper : Function.Periodic γ T := fun t => by
    show Φ₀ (t + T) (polarPoint η ℓ₀) = Φ₀ t (polarPoint η ℓ₀)
    rw [lipschitz_flow_add hK hΦ0 hΦ00 t T, hret]
  have hA : ∀ t, γ t ∈ planarAnnulus η := by
    have hfw := shift_forward hη hc hκ hk hK hGA hγ (by rw [hγ0]; exact polar_mem hη hS 0)
    intro t
    obtain ⟨n, hn⟩ := exists_nat_ge (-t / T)
    have htn : 0 ≤ t + n * T := by rw [hTdef]; rw [div_le_iff₀ hT0] at hn; linarith
    rw [← hper.nat_mul n t]
    exact hfw _ htn
  obtain ⟨m, M', hm, hM', hmM⟩ := shift_interior hη hc hκ hε hk hR0 hR1 hR2 hG hT0 hγ hper hA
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
  obtain ⟨hder, hlo, hhi⟩ := shift_multiplier hη hc hκ hS
  have hμ := hder.hasDerivAt (Icc_mem_nhds hℓ₀.1 hℓ₀.2)
  set μ := Real.exp (∫ θ in (0)..(2 * Real.pi),
    deriv (shiftRate η (tenShift c η l M) θ) (shiftCurve η (tenShift c η l M) 0 ℓ₀ θ))
    with hμdef
  have hμ0 : 0 < μ := Real.exp_pos _
  have hμ1 : μ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  obtain ⟨-, -, hν0, hν1, hν2⟩ := tenloss_vertical hc0 hη hc hM hT0 hγ hper hA
  set ν := Real.exp (∫ t in (0)..T, fderiv ℝ (tenFlow c η l M) (γ t) verticalDir 2)
    with hνdef
  have hlip : ∀ T : ℝ, ∃ K' : ℝ≥0, ∀ t ∈ Icc (-T) T,
      LipschitzWith K' ((fun _ : ℝ => tenFlow c η l M) t) := fun _ => ⟨K, fun _ _ => hK⟩
  have hflow : ∀ Φ : ℝ → Coord → Coord, (∀ x, Φ 0 x = x) →
      (∀ t x, HasDerivAt (fun s => Φ s x) (tenFlow c η l M (Φ t x)) t) →
      ∀ t, Φ t (polarPoint η ℓ₀) = γ t := fun Φ hΦ0' hΦ' t =>
    congrFun (ode_unique (f := fun _ => tenFlow c η l M) hlip (fun s => hΦ' s _) hγ
      (t₀ := 0) (by rw [hΦ0', hγ0])) t
  have hmain : ∀ Φ : ℝ → Coord → Coord, (∀ x, Φ 0 x = x) →
      (∀ t x, HasDerivAt (fun s => Φ s x) (tenFlow c η l M (Φ t x)) t) →
      (∃ D : Coord →L[ℝ] Coord, HasFDerivAt (Φ T) D (γ 0)) ∧
      ∀ D : Coord →L[ℝ] Coord, HasFDerivAt (Φ T) D (γ 0) →
        D (tenFlow c η l M (γ 0)) = tenFlow c η l M (γ 0) ∧
        (∃ β : ℝ, D (γ 0) = μ • γ 0 + β • tenFlow c η l M (γ 0)) ∧
        (∀ v, D v 2 = v 2 * ν) ∧
        LinearMap.charpoly (D : Coord →ₗ[ℝ] Coord) = (X - C 1) * ((X - C μ) * (X - C ν)) := by
    intro Φ hΦ0' hΦ'
    obtain ⟨hex, hall⟩ := ten_time_map hc0 hη hc hM hℓ₀ hfix hμ hΦ0' hΦ'
    have hrate : (fun t => fderiv ℝ (tenFlow c η l M) (Φ t (polarPoint η ℓ₀)) verticalDir 2) =
        fun t => fderiv ℝ (tenFlow c η l M) (γ t) verticalDir 2 :=
      funext fun t => by rw [hflow Φ hΦ0' hΦ' t]
    simp only [hrate] at hall
    rw [hγ0]
    exact ⟨hex, hall⟩
  obtain ⟨⟨D₀, hD₀⟩, -⟩ := hmain Φ₀ hΦ00 hΦ0
  obtain ⟨γ₁, T₁, hT₁, hd₁, hp₁, -, -, -, -, -, -, -, -, hatt₁, ρ, hρ, htube₁⟩ :=
    tenloss_orbit hc0 hη hc hM
  have hγ₁c : Continuous γ₁ := continuous_iff_continuousAt.mpr fun t => (hd₁ t).continuousAt
  have hsub : ∀ t, γ t ∈ range γ₁ := by
    have hb : ∀ t, 0 ≤ t → ∃ s, length3 (γ t - γ₁ s) ≤ (η * Real.log 5 + 2 * |γ 0 2|) *
        Real.exp (-(η ^ 2 * (8 / 10 * c) / 600 * t)) := fun t ht => by
      obtain ⟨-, -, s, hs⟩ := hatt₁ γ hγ (planar_near hη.le (hA 0)) t ht
      exact ⟨s, by
        rw [show η ^ 2 * (8 / 10 * c) / 600 * t = η ^ 2 * (8 / 10 * c) * t / 600 by ring]
        exact hs⟩
    exact attract_closed hT₁ hT0 (by positivity) hγ₁c hp₁ hper hb
  obtain ⟨s₀, hs₀⟩ := hsub 0
  have hshift : ∀ s, γ₁ s = γ (s - s₀) := by
    have h := ode_unique (f := fun _ => tenFlow c η l M) hlip (γ := fun u => γ₁ (u + s₀))
      (δ := γ) (fun u => (hd₁ (u + s₀)).comp_add_const u s₀) hγ (t₀ := 0) (by simp [hs₀])
    intro s
    have h' := congrFun h (s - s₀)
    simpa using h'
  obtain ⟨-, -, -, hD₀c⟩ := (hmain Φ₀ hΦ00 hΦ0).2 D₀ hD₀
  have hroots := roots_in_disc (abs_lt.mpr ⟨by linarith, hμ1⟩)
    (abs_lt.mpr ⟨by linarith, lt_of_le_of_lt hν1 hν2⟩)
  refine ⟨γ, T, hT0, ⟨hT0, hγ, hper, fun t ht => hmin t ht, Φ₀, hΦ00, hΦ0, D₀, hD₀, _, hD₀c,
    hroots⟩, hA, ⟨ρ, hρ, fun x ⟨s, hs⟩ => htube₁ x ⟨s + s₀, ?_⟩⟩, fun δ hδ h0 t ht => ?_,
    ℓ₀, hℓ₀, hfix, hγ0, rfl, μ, hμ, hμ0, hμ1, hν0, lt_of_le_of_lt hν1 hν2,
    fun Φ hΦ0' hΦ' => (hmain Φ hΦ0' hΦ').2⟩
  · rw [hshift, add_sub_cancel_right]
    exact hs
  · obtain ⟨-, -, s, hs⟩ := hatt₁ δ hδ h0 t ht
    exact ⟨s - s₀, by rw [← hshift]; exact hs⟩

/-- The ten losses (the eight losses `eightU`, `eightA` and the pair ½ vᵀ B_bal v ± M v₃ with
B_bal = `tenB c η l`), for M above `tenThreshold`: the field of equation (1) with equal weights
1/10 has a periodic orbit γ with minimal period T that is both an attracting periodic orbit and a
hyperbolic attracting periodic orbit in the spectrum form. Explicitly, γ(0) = η e^{ℓ₀} p(0)
with ℓ₀ the fixed point of the shifted one-turn map, and for every flow Φ of the field every
derivative D of the time-T map at γ(0) has characteristic polynomial (X - 1)(X - μ)(X - ν),
where μ ∈ (0, 1) is the derivative of the shifted one-turn map at ℓ₀ and
ν = exp(∫₀ᵀ (DG(γ t) e₃)₃ dt) ∈ (0, 1) is the vertical multiplier. -/
theorem ten_orbit_hyperbolic {c η l M : ℝ} (hc : 0 < c) (hη : 0 < η) (hcap : η ≤ cap)
    (hM : tenThreshold c η l ≤ M) :
    ∃ γ T, AttractingPeriodicOrbit (clippedFlow c
        (Sum.elim (fun i => quadraticLoss (eightU c i) (eightA c η i))
          (fun j => quadraticLoss (![M, -M] j • EuclideanSpace.single 2 1) (tenB c η l)))) γ T ∧
      HyperbolicAttractingOrbit (clippedFlow c
        (Sum.elim (fun i => quadraticLoss (eightU c i) (eightA c η i))
          (fun j => quadraticLoss (![M, -M] j • EuclideanSpace.single 2 1) (tenB c η l)))) γ T ∧
      ∃ ℓ₀ μ ν : ℝ, shiftTurn η (tenShift c η l M) ℓ₀ = ℓ₀ ∧ γ 0 = toLp 2 (polarPoint η ℓ₀) ∧
        HasDerivAt (shiftTurn η (tenShift c η l M)) μ ℓ₀ ∧ 0 < μ ∧ μ < 1 ∧
        ν = Real.exp (∫ t in (0)..T, fderiv ℝ (tenFlow c η l M) (ofLp (γ t)) verticalDir 2) ∧
        0 < ν ∧ ν < 1 ∧
        ∀ Φ : ℝ → V ℝ → V ℝ, (∀ x, Φ 0 x = x) →
          (∀ t x, HasDerivAt (fun s => Φ s x) (clippedFlow c
            (Sum.elim (fun i => quadraticLoss (eightU c i) (eightA c η i))
              (fun j => quadraticLoss (![M, -M] j • EuclideanSpace.single 2 1) (tenB c η l)))
                (Φ t x)) t) →
          ∀ D : V ℝ →L[ℝ] V ℝ, HasFDerivAt (Φ T) D (γ 0) →
            LinearMap.charpoly (D : V ℝ →ₗ[ℝ] V ℝ) = (X - C 1) * ((X - C μ) * (X - C ν)) := by
  obtain ⟨γ, T, hT, hhyp, -, ⟨ρ, hρ, htube⟩, hatt, ℓ₀, -, hfix, hγ0, -, μ, hμ, hμ0, hμ1, hν0,
    hν1, hall⟩ := tenloss_hyperbolic hc hη hcap hM
  obtain ⟨L, hL⟩ : ∃ L : Coord ≃L[ℝ] V ℝ, ⇑L = toLp 2 :=
    ⟨(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm, rfl⟩
  have hhyp' := hyperbolic_map L (fun x => by rw [hL]; exact ten_flow c η l M x) hhyp
  rw [hL] at hhyp'
  obtain ⟨-, hd, hp, hmin, -⟩ := hhyp
  refine ⟨fun t => toLp 2 (γ t), T, attracting_of_coord (ten_flow c η l M) hT hd hp hmin hρ
    htube (C := η * Real.log 5 + 2 * (η ^ 3 / 1000)) (r := η ^ 2 * (8 / 10 * c) / 600)
    (by positivity) fun δ hδ hN t ht => ?_, hhyp', ℓ₀, μ, _, hfix, by simp only [hγ0], hμ, hμ0,
    hμ1, by simp, hν0, hν1,
    charpoly_of_coord (ten_flow c η l M) fun Φ hΦ0 hΦ D hD => (hall Φ hΦ0 hΦ D hD).2.2.2⟩
  obtain ⟨s, hs⟩ := hatt δ hδ hN t ht
  refine ⟨s, hs.trans ?_⟩
  have h3 : |δ 0 2| ≤ η ^ 3 / 1000 := hN.2.2
  rw [show η ^ 2 * (8 / 10 * c) / 600 * t = η ^ 2 * (8 / 10 * c) * t / 600 by ring]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-- Theorem 1(3) in dimension three with hyperbolicity in the spectrum form. For every B > K and
every cap c > 0 take the eight losses of `sharpness_three_hyperbolic`, with their hyperbolic
attracting periodic orbit. There is λ₀ such that for every λ > λ₀, with H̄ = (1/8) ∑ᵢ Aᵢ and
B_bal = 5λ I - 4 H̄, there is M for which the ten losses (the eight fᵢ and
v ↦ ±M v₃ + ½ ⟪v, B_bal v⟫) have all the properties of `mean_isotropy_three`, and the field of
equation (1) with equal weights 1/10 has a periodic orbit γ with minimal period T that is both an
attracting periodic orbit and a hyperbolic attracting periodic orbit in the spectrum form:
γ(0) = η e^{ℓ₀} p(0) with η = `etaFor B` and ℓ₀ the fixed point of the shifted one-turn map
(for the eight losses, of the one-turn map), and for every flow Φ of the field
every derivative D of the time-T map at γ(0) has characteristic polynomial (X - 1)(X - μ)(X - ν),
where μ ∈ (0, 1) is the derivative of the shifted one-turn map at ℓ₀ and ν ∈ (0, 1) is the
vertical multiplier. -/
theorem mean_isotropy_three_hyperbolic {B c : ℝ} (hB : K < B) (hc : 0 < c) :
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
      (∃ x₀, (∀ x, x ≠ x₀ → (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x₀ <
          (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x) ∧
        clippedFlow c (fun i => quadraticLoss (u i) (A i)) x₀ = 0) ∧
      ∃ l₀ : ℝ, ∀ l, l₀ < l → ∃ Bbal : V ℝ →L[ℝ] V ℝ,
        Bbal = balanceOp ((1 / 8 : ℝ) • ∑ i, A i) l ∧
        ∃ (M : ℝ) (f : Fin 8 ⊕ Fin 2 → V ℝ → ℝ),
          f = Sum.elim (fun i => quadraticLoss (u i) (A i))
            (fun j => quadraticLoss (![M, -M] j • EuclideanSpace.single 2 1) Bbal) ∧
          IsSelfAdjoint Bbal ∧
          (∀ k x, fderiv ℝ (_root_.gradient (f k)) x = Sum.elim A (fun _ => Bbal) k) ∧
          (∃ m > 0, ∀ k, StrongConvexOn univ m (f k)) ∧
          (∀ μ, Module.End.HasEigenvalue (Bbal : V ℝ →ₗ[ℝ] V ℝ) μ → 0 < μ) ∧
          (∀ μ ν, Module.End.HasEigenvalue (Bbal : V ℝ →ₗ[ℝ] V ℝ) μ →
            Module.End.HasEigenvalue (Bbal : V ℝ →ₗ[ℝ] V ℝ) ν → μ < B * ν) ∧
          (1 / 10 : ℝ) • (∑ i, A i + (2 : ℝ) • Bbal) = l • ContinuousLinearMap.id ℝ (V ℝ) ∧
          (∃ γ T, AttractingPeriodicOrbit (clippedFlow c f) γ T ∧
            HyperbolicAttractingOrbit (clippedFlow c f) γ T ∧
            ∃ ℓ₀ μ ν : ℝ, shiftTurn (etaFor B) (tenShift c (etaFor B) l M) ℓ₀ = ℓ₀ ∧
              γ 0 = toLp 2 (polarPoint (etaFor B) ℓ₀) ∧
              HasDerivAt (shiftTurn (etaFor B) (tenShift c (etaFor B) l M)) μ ℓ₀ ∧
              0 < μ ∧ μ < 1 ∧
              ν = Real.exp (∫ t in (0)..T,
                fderiv ℝ (tenFlow c (etaFor B) l M) (ofLp (γ t)) verticalDir 2) ∧
              0 < ν ∧ ν < 1 ∧
              ∀ Φ : ℝ → V ℝ → V ℝ, (∀ x, Φ 0 x = x) →
                (∀ t x, HasDerivAt (fun s => Φ s x) (clippedFlow c f (Φ t x)) t) →
                ∀ D : V ℝ →L[ℝ] V ℝ, HasFDerivAt (Φ T) D (γ 0) →
                  LinearMap.charpoly (D : V ℝ →ₗ[ℝ] V ℝ) =
                    (X - C 1) * ((X - C μ) * (X - C ν))) ∧
          ∃ x₀, (∀ x, x ≠ x₀ → (1 / 10 : ℝ) * ∑ k, f k x₀ < (1 / 10 : ℝ) * ∑ k, f k x) ∧
            clippedFlow c f x₀ = 0 := by
  obtain ⟨hη, hcap, -, -, -⟩ := condition_budget hB
  have hB1 : 1 < B := lt_trans (by unfold K; linarith [Real.sqrt_nonneg 2]) hB
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := eight_losses hB hc
  refine ⟨eightU c, eightA c (etaFor B), h1, h2, h3, h4, eight_orbit_hyperbolic hc hη hcap, h6,
    4 * (B * (2 * c * (a ^ 2 + 3)) - c * (a ^ 2 - etaFor B ^ 2)) / (5 * (B - 1)),
    fun l hl => ⟨_, rfl, tenThreshold c (etaFor B) l, _, rfl, ?_⟩⟩
  have hmean := balanceOp_mean (∑ i, eightA c (etaFor B) i) l
  rw [eightA_balance] at hmean ⊢
  have hm : c * (a ^ 2 - etaFor B ^ 2) ≤ 2 * c * (a ^ 2 + 3) := by
    nlinarith [mul_nonneg hc.le (sq_nonneg a), mul_nonneg hc.le (sq_nonneg (etaFor B))]
  have hβ := (balance_margin hm hB1 hl).1
  have hb := (eig_range hη hcap 0).1
  obtain ⟨hpos, hcond⟩ := tenB_eigenvalues hc hB1 hl
  set m := min (2 * c * botEig (etaFor B)) (5 * l - 4 * (2 * c * (a ^ 2 + 3))) with hmdef
  have hm0 : 0 < m := lt_min (by positivity) hβ
  have h8 (i : Fin 8) (v : V ℝ) : m * ‖v‖ ^ 2 ≤ ⟪v, eightA c (etaFor B) i v⟫ :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
      (eight_inner_lower hc hη hcap i v)
  have h9 (v : V ℝ) : m * ‖v‖ ^ 2 ≤ ⟪v, tenB c (etaFor B) l v⟫ :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans (tenB_inner_lower hc v)
  refine ⟨tenB_selfAdjoint c _ l, fun k x => ?_, ⟨m, hm0, fun k => ?_⟩, hpos, hcond, hmean,
    ten_orbit_hyperbolic hc hη hcap le_rfl, ten_equilibrium hc hm0 h8 h9⟩
  · rcases k with i | j
    · exact quadraticLoss_hessian (eightA_selfAdjoint c _ i) _ x
    · exact quadraticLoss_hessian (tenB_selfAdjoint c _ l) _ x
  · rcases k with i | j
    · exact quadraticLoss_strongConvexOn (eightA_selfAdjoint c _ i) (h8 i) _
    · exact quadraticLoss_strongConvexOn (tenB_selfAdjoint c _ l) h9 _

end Clipping
