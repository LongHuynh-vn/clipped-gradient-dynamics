module

public import Clipping.ReturnTimes
public import Clipping.PaperOrbit
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Algebra.Field.Periodic

@[expose] public section
noncomputable section
namespace Clipping
open WithLp Set Filter Polynomial
open scoped Topology NNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → E} {γ : ℝ → E} {T : ℝ} {K : ℝ≥0} {Φ : ℝ → E → E}

/-- Convert geometric decay per turn to an exponential in physical time. -/
theorem geometric_clock {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (hT : 0 < T) :
    ∃ r > 0, ∀ t ≥ 0, ∃ n : ℕ, n * T ≤ t ∧ t < n * T + T ∧
      q ^ n ≤ Real.exp (r * T) * Real.exp (-(r * t)) := by
  let r := -Real.log q / T
  have hr : 0 < r := div_pos (neg_pos.mpr (Real.log_neg hq.1 hq.2)) hT
  have he : ∀ n : ℕ, q ^ n = Real.exp (-(r * (n * T))) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hr' : r * T = -Real.log q := div_mul_cancel₀ _ hT.ne'
      rw [pow_succ, ih, Nat.cast_add, Nat.cast_one, show -(r * ((n + 1) * T)) =
        -(r * (n * T)) + Real.log q by linarith, Real.exp_add, Real.exp_log hq.1]
  refine ⟨r, hr, fun t ht => ⟨⌊t / T⌋₊, (le_div_iff₀ hT).mp
    (Nat.floor_le (div_nonneg ht hT.le)), ?_⟩⟩
  have hh := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t / T))
  refine ⟨by linarith, ?_⟩
  rw [he, ← Real.exp_add, Real.exp_le_exp]
  nlinarith only [mul_lt_mul_of_pos_left hh hr]

/-- Comparison from any crossing, forward or backward for a bounded time. -/
theorem compare_crossing (hK : LipschitzWith K F)
    (hd : ∀ t x, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t)
    (hg : ∀ t, HasDerivAt γ (F (γ t)) t) {s t a H : ℝ} (y : E) (hw : |t - s| ≤ H) :
    ‖Φ t y - γ (t - a)‖ ≤ ‖Φ s y - γ (s - a)‖ * Real.exp (K * H) := by
  have h := lipschitz_flow_dist_le hK (γ := fun u => Φ (u + s) y)
    (δ := fun u => γ (u + (s - a))) (fun u => (hd (u + s) y).comp_add_const u s)
    (fun u => (hg (u + (s - a))).comp_add_const u (s - a)) hw
  rwa [show t - s + (s - a) = t - a by ring, sub_add_cancel, zero_add, zero_add] at h

/-- Tracking at a single phase, locally at the base point of the section. -/
theorem local_phase (hK : LipschitzWith K F)
    (hd : ∀ t x, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t)
    (ha : AttractingPeriodicOrbit F γ T) {b : ℝ} (hb : ∀ x, ‖F x‖ ≤ b)
    {q B : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (hB : 0 < B)
    (ho : ∀ᶠ y in 𝓝 (γ 0), ∃ S : ℝ, ∀ n : ℕ, ∃ s : ℝ,
      ‖Φ s y - γ 0‖ ≤ B * ‖y - γ 0‖ * q ^ n ∧
      |s - n * T - S| ≤ B * ‖y - γ 0‖ * q ^ n ∧ |s - n * T| ≤ 4 * T) :
    ∃ C > 0, ∃ r > 0, ∀ᶠ y in 𝓝 (γ 0), ∃ S : ℝ, ∀ t ≥ 0,
      ‖Φ t y - γ (t - S)‖ ≤ C * ‖y - γ 0‖ * Real.exp (-(r * t)) := by
  obtain ⟨r, hr, hc⟩ := geometric_clock hq ha.1
  have hb0 := (norm_nonneg _).trans (hb (γ 0))
  have hg (a : ℝ) : ‖γ a - γ 0‖ ≤ b * |a| := by
    have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := γ)
      (f' := fun t => F (γ t)) (s := univ) (fun x _ => (ha.2.1 x).hasDerivWithinAt)
      (fun x _ => hb _) convex_univ (mem_univ 0) (mem_univ a)
    rwa [sub_zero, Real.norm_eq_abs] at hh
  refine ⟨(1 + b) * B * Real.exp (K * (5 * T)) * Real.exp (r * T), by positivity,
    r, hr, ?_⟩
  filter_upwards [ho] with y hy
  obtain ⟨S, hS⟩ := hy
  refine ⟨S, fun t ht => ?_⟩
  obtain ⟨n, hn, hn', hq'⟩ := hc t ht
  obtain ⟨s, hs, hs', hw⟩ := hS n
  have hw' : |t - s| ≤ 5 * T := by
    rw [abs_le] at hw ⊢
    constructor <;> linarith
  have hv := (hg (s - n * T - S)).trans (mul_le_mul_of_nonneg_left hs' hb0)
  rw [show s - n * T - S = s - S - n * T by ring, ha.2.2.1.sub_nat_mul_eq] at hv
  have he : ‖Φ s y - γ (s - S)‖ ≤ (1 + b) * B * ‖y - γ 0‖ * q ^ n := by
    rw [norm_sub_rev] at hv
    have hh := norm_add_le (Φ s y - γ 0) (γ 0 - γ (s - S))
    rw [sub_add_sub_cancel] at hh
    linarith only [hh, hs, hv]
  refine (compare_crossing hK hd ha.2.1 y (a := S) hw').trans ?_
  calc
    _ ≤ ((1 + b) * B * ‖y - γ 0‖ * (Real.exp (r * T) * Real.exp (-(r * t)))) *
        Real.exp (K * (5 * T)) := mul_le_mul_of_nonneg_right
      (he.trans (mul_le_mul_of_nonneg_left hq' (by positivity))) (Real.exp_pos _).le
    _ = _ := by ring

/-- Uniform local exponential orbital stability with asymptotic phase. A single
shift works for all positive times, with the true initial distance to the orbit. -/
def OrbitalPhase (F : E → E) (γ : ℝ → E) : Prop :=
  ∃ ρ > 0, ∃ C > 0, ∃ r > 0, ∀ δ : ℝ → E, (∀ t, HasDerivAt δ (F (δ t)) t) →
    Metric.infDist (δ 0) (range γ) < ρ → ∃ S : ℝ, ∀ t ≥ 0,
      ‖δ t - γ (t - S)‖ ≤ C * Metric.infDist (δ 0) (range γ) * Real.exp (-(r * t))

variable [FiniteDimensional ℝ E]

/-- Uniformize over the tube by going back at most one period from a closest point. -/
theorem tube_phase (hK : LipschitzWith K F)
    (hd : ∀ t x, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t) (h0 : ∀ x, Φ 0 x = x)
    (ha : AttractingPeriodicOrbit F γ T) {C r : ℝ} (hC : 0 < C) (hr : 0 < r)
    (hl : ∀ᶠ y in 𝓝 (γ 0), ∃ S : ℝ, ∀ t ≥ 0,
      ‖Φ t y - γ (t - S)‖ ≤ C * ‖y - γ 0‖ * Real.exp (-(r * t))) :
    OrbitalPhase F γ := by
  have hg : Continuous γ := continuous_iff_continuousAt.mpr fun t => (ha.2.1 t).continuousAt
  have hc : IsCompact (range γ) := by
    rw [← ha.2.2.1.image_Icc ha.1 0]
    exact isCompact_Icc.image hg
  obtain ⟨ε, hε, hu⟩ := Metric.mem_nhds_iff.mp hl
  refine ⟨ε / Real.exp (K * T), by positivity, C * Real.exp (K * T), by positivity, r, hr,
    fun δ hδ hnear => ?_⟩
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := hc.exists_infDist_eq_dist (range_nonempty γ) (δ 0)
  obtain ⟨a, ⟨ha0, haT⟩, he⟩ := ha.2.2.1.exists_mem_Ico₀ ha.1 s
  rw [he, dist_eq_norm] at hs
  have hh := lipschitz_flow_dist_le hK hδ (δ := fun t => γ (t + a))
    (fun t => (ha.2.1 (t + a)).comp_add_const t a)
    (t := -a) (T := T) (by rw [abs_neg, abs_of_nonneg ha0]; exact haT.le)
  rw [neg_add_cancel, zero_add, ← hs] at hh
  have hmem : δ (-a) ∈ Metric.ball (γ 0) ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hh.trans_lt ((lt_div_iff₀ (Real.exp_pos _)).mp hnear)
  obtain ⟨S, hS⟩ := hu hmem
  refine ⟨S - a, fun t ht => ?_⟩
  have hv := hS (t + a) (add_nonneg ht ha0)
  have heq : Φ (t + a) (δ (-a)) = δ t := by
    have he' := follow_flow hK hd h0 (γ := fun u => δ (u + -a))
      (fun u => (hδ (u + -a)).comp_add_const u (-a)) (t + a)
    simpa using he'
  rw [heq, show t + a - S = t - (S - a) by ring] at hv
  refine hv.trans (mul_le_mul ?_ (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le
    (by have := Metric.infDist_nonneg (x := δ 0) (s := range γ); positivity))
  linarith only [mul_le_mul_of_nonneg_left hh hC.le]

/-- A real factored section spectrum in the open unit disc gives a single
asymptotic phase with an exponential bound proportional to initial distance. -/
theorem factored_phase {μ ν lam : ℝ} {n : ℕ} (h : FactoredCycle F γ T μ ν lam n) :
    OrbitalPhase F γ := by
  obtain ⟨Φ, h0, hd, τ, L, hs, hc⟩ := factored_return h
  obtain ⟨ha, ⟨K, hK⟩, ⟨b, hb⟩, -, ⟨hm, hn, hl⟩, -⟩ := h
  obtain ⟨N, M, q, hN, hq, hop⟩ := adapted_norm (fderiv ℝ (poincareMap (γ 0) L) 0)
    (by rw [abs_of_pos hm.1]; exact hm.2 : |μ| < 1)
    (by rw [abs_of_pos hn.1]; exact hn.2 : |ν| < 1)
    (by rw [abs_of_pos hl.1]; exact hl.2 : |lam| < 1) hc
  obtain ⟨s, hs', U, hu, hp⟩ := adapted_contraction
    ((poincare_local hs).2.1.hasStrictFDerivAt_fderiv one_ne_zero) hN hq hop
  obtain ⟨B, hB, ho⟩ := crossing_offsets hs ha.1 (lipschitz_flow_add hK hd h0) hN hs' hu hp
  obtain ⟨C, hC, r, hr, hloc⟩ := local_phase hK hd ha hb hs' hB ho
  exact tube_phase hK hd h0 ha hC hr hloc

/-- Applies to the very orbit in each of the single-statement results. -/
theorem paper_orbit_phase (h : PaperOrbit F γ T) : OrbitalPhase F γ := by
  obtain ⟨-, _, _, _, hf⟩ := h
  exact factored_phase hf

omit [FiniteDimensional ℝ E] in
/-- Orbital stability in the distance-to-orbit formulation. -/
theorem phase_distance (h : OrbitalPhase F γ) :
    ∃ ρ > 0, ∃ C > 0, ∃ r > 0, ∀ δ : ℝ → E, (∀ t, HasDerivAt δ (F (δ t)) t) →
      Metric.infDist (δ 0) (range γ) < ρ → ∀ t ≥ 0,
        Metric.infDist (δ t) (range γ) ≤ C * Metric.infDist (δ 0) (range γ) *
          Real.exp (-(r * t)) := by
  obtain ⟨ρ, hρ, C, hC, r, hr, hh⟩ := h
  refine ⟨ρ, hρ, C, hC, r, hr, fun δ hd hnear t ht => ?_⟩
  obtain ⟨S, hS⟩ := hh δ hd hnear
  exact (Metric.infDist_le_dist_of_mem (mem_range_self (t - S))).trans
    (by rw [dist_eq_norm]; exact hS t ht)

end Clipping
