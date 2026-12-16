module

public import Clipping.Margins
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.Analysis.Complex.TaylorSeries

@[expose] public section
noncomputable section
namespace Clipping
open Asymptotics Filter Topology

/-- The function f has the third-order jet c₀ + c₁ η + c₂ η² + c₃ η³ at 0. -/
def jet_approx (f : ℂ → ℂ) (c₀ c₁ c₂ c₃ : ℂ) : Prop :=
  (fun η => f η - (c₀ + c₁ * η + c₂ * η^2 + c₃ * η^3)) =O[𝓝 0] fun η : ℂ => η^4

/-- A cubic polynomial plus η⁴ times a function continuous at 0 has the evident jet. -/
theorem jet_polynomial {f h : ℂ → ℂ} {c₀ c₁ c₂ c₃ : ℂ} (hh : ContinuousAt h 0)
    (hf : ∀ η, f η = c₀ + c₁ * η + c₂ * η^2 + c₃ * η^3 + η^4 * h η) :
    jet_approx f c₀ c₁ c₂ c₃ := by
  have h1 := (isBigO_refl (fun η : ℂ => η^4) (𝓝 0)).mul (hh.tendsto.isBigO_one ℂ)
  exact h1.congr (fun η => by rw [hf]; ring) (fun η => mul_one _)

/-- Jets multiply by truncated convolution. -/
theorem jet_mul {f g : ℂ → ℂ} {c₀ c₁ c₂ c₃ d₀ d₁ d₂ d₃ : ℂ}
    (hf : jet_approx f c₀ c₁ c₂ c₃) (hg : jet_approx g d₀ d₁ d₂ d₃) :
    jet_approx (fun η => f η * g η) (c₀ * d₀) (c₀ * d₁ + c₁ * d₀)
      (c₀ * d₂ + c₁ * d₁ + c₂ * d₀) (c₀ * d₃ + c₁ * d₂ + c₂ * d₁ + c₃ * d₀) := by
  unfold jet_approx at *
  have hone (p : ℂ → ℂ) (hp : Continuous p) : p =O[𝓝 0] fun _ : ℂ => (1 : ℂ) :=
    (hp.tendsto 0).isBigO_one ℂ
  have hgb : g =O[𝓝 0] fun _ : ℂ => (1 : ℂ) :=
    ((hg.trans (hone _ (by fun_prop))).add
      (hone (fun η => d₀ + d₁ * η + d₂ * η^2 + d₃ * η^3) (by fun_prop))).congr_left
      fun η => by ring
  have t1 := (hf.mul hgb).congr_right fun η => mul_one _
  have t2 := ((hone (fun η => c₀ + c₁ * η + c₂ * η^2 + c₃ * η^3) (by fun_prop)).mul
    hg).congr_right fun η => one_mul _
  have t3 := ((isBigO_refl (fun η : ℂ => η^4) (𝓝 0)).mul
    (hone (fun η => c₁ * d₃ + c₂ * d₂ + c₃ * d₁ + η * (c₂ * d₃ + c₃ * d₂) + η^2 * (c₃ * d₃))
      (by fun_prop))).congr_right fun η => mul_one _
  exact ((t1.add t2).add t3).congr_left fun η => by ring

/-- A function has at most one third-order jet at 0. -/
theorem jet_unique {f : ℂ → ℂ} {c₀ c₁ c₂ c₃ d₀ d₁ d₂ d₃ : ℂ}
    (hc : jet_approx f c₀ c₁ c₂ c₃) (hd : jet_approx f d₀ d₁ d₂ d₃) :
    c₀ = d₀ ∧ c₁ = d₁ ∧ c₂ = d₂ ∧ c₃ = d₃ := by
  have step (b : ℂ) (g : ℂ → ℂ) (k : ℕ) (hg : Continuous g)
      (h : (fun η => b + η * g η) =O[𝓝[≠] 0] fun η : ℂ => η^(k + 1)) :
      b = 0 ∧ g =O[𝓝[≠] 0] fun η : ℂ => η^k := by
    have hb : b = 0 := by
      have h1 : Tendsto (fun η => b + η * g η) (𝓝[≠] 0) (𝓝 (b + 0 * g 0)) :=
        ((by fun_prop : Continuous fun η => b + η * g η).tendsto 0).mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun η : ℂ => η^(k + 1)) (𝓝[≠] 0) (𝓝 0) := by
        have h := ((continuous_pow (k + 1)).tendsto (0 : ℂ)).mono_left
          (nhdsWithin_le_nhds (s := {0}ᶜ))
        simpa using h
      simpa using tendsto_nhds_unique h1 (h.trans_tendsto h2)
    refine ⟨hb, ?_⟩
    obtain ⟨C, hC⟩ := h.bound
    refine IsBigO.of_bound C ?_
    filter_upwards [hC, self_mem_nhdsWithin] with η hη hne
    have hpos : 0 < ‖η‖ := norm_pos_iff.mpr hne
    rw [hb, zero_add, norm_mul, norm_pow, pow_succ, ← mul_assoc] at hη
    rw [norm_pow]
    exact le_of_mul_le_mul_left (by linarith) hpos
  unfold jet_approx at hc hd
  have h0 : (fun η => (d₀ - c₀) + η * ((d₁ - c₁) + η * ((d₂ - c₂) + η * ((d₃ - c₃) + η * 0))))
      =O[𝓝[≠] 0] fun η : ℂ => η^(3 + 1) :=
    ((hc.sub hd).mono nhdsWithin_le_nhds).congr_left fun η => by ring
  obtain ⟨e0, h1⟩ := step _ _ 3 (by fun_prop) h0
  obtain ⟨e1, h2⟩ := step _ _ 2 (by fun_prop) h1
  obtain ⟨e2, h3⟩ := step _ _ 1 (by fun_prop) h2
  obtain ⟨e3, -⟩ := step _ (fun _ => 0) 0 (by fun_prop) h3
  exact ⟨(sub_eq_zero.mp e0).symm, (sub_eq_zero.mp e1).symm, (sub_eq_zero.mp e2).symm,
    (sub_eq_zero.mp e3).symm⟩

/-- Binomial expansion to third order of the inverse principal square root of 1 + z. -/
theorem binom_jet {z : ℂ → ℂ} {z₁ z₂ z₃ : ℂ} (hz : jet_approx z 0 z₁ z₂ z₃) :
    jet_approx (fun η => (Complex.sqrt (1 + z η))⁻¹) 1 (-z₁ / 2)
      (-z₂ / 2 + 3 * z₁^2 / 8) (-z₃ / 2 + 3 * z₁ * z₂ / 4 - 5 * z₁^3 / 16) := by
  let B : ℂ → ℂ := fun w => 1 - w / 2 + 3 * w^2 / 8 - 5 * w^3 / 16
  let S : ℂ → ℂ := fun w => Complex.sqrt (1 + w)
  have hone (p : ℂ → ℂ) (hp : ContinuousAt p 0) : p =O[𝓝 0] fun _ : ℂ => (1 : ℂ) :=
    hp.tendsto.isBigO_one ℂ
  have hS2 (w : ℂ) : S w ^ 2 = 1 + w := by
    have h := Complex.cpow_nat_inv_pow (1 + w) two_ne_zero
    rw [Nat.cast_ofNat] at h
    exact h
  have hSc : ContinuousAt S 0 := by
    have h : ContinuousAt Complex.sqrt (1 + 0) := Complex.continuousAt_sqrt (by simp)
    exact ContinuousAt.comp (f := fun w : ℂ => 1 + w) h (by fun_prop)
  have hS0 : S 0 = 1 := by simp [S]
  have ha : (fun w => (S w)⁻¹ - B w) =O[𝓝 0] fun w : ℂ => w^4 := by
    let k : ℂ → ℂ := fun w =>
      -(-35 / 64 + 7 * w / 32 - 35 * w^2 / 256 + 25 * w^3 / 256) / (S w * (1 + B w * S w))
    have hB : Continuous B := by fun_prop
    have hden : ContinuousAt (fun w => S w * (1 + B w * S w)) 0 :=
      hSc.mul (continuousAt_const.add (hB.continuousAt.mul hSc))
    have hden0 : S 0 * (1 + B 0 * S 0) ≠ 0 := by simp [hS0, B]
    have hk : ContinuousAt k 0 := (ContinuousAt.neg (by fun_prop)).div hden hden0
    have h1 := ((isBigO_refl (fun w : ℂ => w^4) (𝓝 0)).mul (hone k hk)).congr_right
      fun w => mul_one _
    refine h1.congr' ?_ EventuallyEq.rfl
    filter_upwards [hden.eventually_ne hden0] with w hw
    have hs : S w ≠ 0 := left_ne_zero_of_mul hw
    have hb : 1 + B w * S w ≠ 0 := right_ne_zero_of_mul hw
    have hq : w^4 * -(-35 / 64 + 7 * w / 32 - 35 * w^2 / 256 + 25 * w^3 / 256) =
        (1 - B w * S w) * (1 + B w * S w) := by
      simp only [B]
      linear_combination (1 - w / 2 + 3 * w^2 / 8 - 5 * w^3 / 16)^2 * hS2 w
    change w^4 * (-(-35 / 64 + 7 * w / 32 - 35 * w^2 / 256 + 25 * w^3 / 256) /
      (S w * (1 + B w * S w))) = (S w)⁻¹ - B w
    rw [← mul_div_assoc, hq, mul_div_mul_right _ _ hb, sub_div, one_div,
      mul_div_assoc, div_self hs, mul_one]
  unfold jet_approx at *
  have hzO : z =O[𝓝 0] fun η : ℂ => η := by
    have h4 : (fun η : ℂ => η^4) =O[𝓝 0] fun η : ℂ => η :=
      ((isBigO_refl (fun η : ℂ => η) (𝓝 0)).mul
        (hone (fun η => η^3) (by fun_prop))).congr (fun η => by ring) fun η => mul_one _
    have hp := ((isBigO_refl (fun η : ℂ => η) (𝓝 0)).mul
      (hone (fun η => z₁ + z₂ * η + z₃ * η^2) (by fun_prop))).congr_right fun η => mul_one _
    exact ((hz.trans h4).add hp).congr_left fun η => by ring
  have hzt : Tendsto z (𝓝 0) (𝓝 0) := hzO.trans_tendsto tendsto_id
  have hab : (fun η => (S (z η))⁻¹ - B (z η)) =O[𝓝 0] fun η : ℂ => η^4 :=
    (ha.comp_tendsto hzt).trans (hzO.pow 4)
  have hz2 := jet_mul hz hz
  have hz3 := jet_mul hz2 hz
  unfold jet_approx at hz2 hz3
  exact ((hab.add (((hz.const_mul_left (-1 / 2)).add (hz2.const_mul_left (3 / 8))).add
    (hz3.const_mul_left (-5 / 16)))).congr_left fun η => by simp only [B, S]; ring)

/-- Cauchy estimate: a function holomorphic on the closed disc of radius 1/48 and bounded
by 3 there has Taylor coefficients bounded by 3·48ⁿ. -/
theorem cauchy_series {f : ℂ → ℂ} (hd : ∀ z : ℂ, ‖z‖ ≤ 1 / 48 → DifferentiableAt ℂ f z)
    (hb : ∀ z : ℂ, ‖z‖ ≤ 1 / 48 → ‖f z‖ ≤ 3) :
    ∃ b : ℕ → ℂ, (∀ n, ‖b n‖ ≤ 3 * 48^n) ∧
      ∀ z : ℂ, ‖z‖ < 1 / 48 → HasSum (fun n => b n * z^n) (f z) := by
  have hdo : DifferentiableOn ℂ f (Metric.closedBall 0 (1 / 48)) := fun w hw =>
    (hd w (by simpa using hw)).differentiableWithinAt
  refine ⟨fun n => (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0, fun n => ?_, fun z hz => ?_⟩
  · have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (by norm_num)
      (hdo.diffContOnCl_ball subset_rfl) (C := 3) (fun z hz => hb z (by simp at hz; simp [hz]))
    have hf : (0 : ℝ) < n.factorial := by positivity
    rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hf]
    refine h.trans_eq ?_
    rw [one_div, inv_pow, div_inv_eq_mul]
    ring
  · have h := Complex.hasSum_taylorSeries_on_ball (hdo.mono Metric.ball_subset_closedBall)
      (z := z) (by simpa using hz)
    convert h using 2 with n
    simp only [sub_zero, smul_eq_mul]
    ring

/-- A power series with Cauchy coefficient bounds has the jet of its first four terms. -/
theorem series_jet {f : ℂ → ℂ} {b : ℕ → ℂ} (hb : ∀ n, ‖b n‖ ≤ 3 * 48^n)
    (hs : ∀ z : ℂ, ‖z‖ < 1 / 48 → HasSum (fun n => b n * z^n) (f z)) :
    jet_approx f (b 0) (b 1) (b 2) (b 3) := by
  refine IsBigO.of_bound (3 * 48^4 * 2) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 96 by norm_num)] with z hz
  have hz' : ‖z‖ < 1 / 96 := by simpa using hz
  have h := (hasSum_nat_add_iff' 4).mpr (hs z (by linarith))
  have hn : 0 ≤ 48 * ‖z‖ := by positivity
  have hg := (hasSum_geometric_of_lt_one hn (by linarith)).mul_left (3 * 48^4 * ‖z‖^4)
  have ht (n : ℕ) : ‖b (n + 4) * z^(n + 4)‖ ≤ 3 * 48^4 * ‖z‖^4 * (48 * ‖z‖)^n := by
    rw [norm_mul, norm_pow]
    refine (mul_le_mul_of_nonneg_right (hb (n + 4)) (by positivity)).trans_eq ?_
    ring
  have hle := h.norm_le_of_bounded hg ht
  have hinv : (1 - 48 * ‖z‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have he : f z - (b 0 + b 1 * z + b 2 * z^2 + b 3 * z^3) =
      f z - ∑ i ∈ Finset.range 4, b i * z^i := by
    simp [Finset.sum_range_succ]
  rw [he, norm_pow]
  refine hle.trans ?_
  have hp : 0 ≤ 3 * 48^4 * ‖z‖^4 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hinv hp]

/-- Tail bounds beyond a known jet for a function holomorphic and bounded by 3 on the closed
disc of radius 1/48. -/
theorem tail_bound {f : ℂ → ℂ} (hd : ∀ z : ℂ, ‖z‖ ≤ 1 / 48 → DifferentiableAt ℂ f z)
    (hb : ∀ z : ℂ, ‖z‖ ≤ 1 / 48 → ‖f z‖ ≤ 3) {c₀ c₁ c₂ c₃ : ℂ}
    (hj : jet_approx f c₀ c₁ c₂ c₃) {η : ℝ} (hη : 0 ≤ η) (hc : η ≤ cap) :
    ‖f η - (c₀ + c₁ * η + c₂ * η^2)‖ ≤ η^2 * err 3 η ∧
    ‖f η - (c₀ + c₁ * η + c₂ * η^2 + c₃ * η^3)‖ ≤ η^3 * err 4 η := by
  obtain ⟨b, hbn, hs⟩ := cauchy_series hd hb
  obtain ⟨e0, e1, e2, e3⟩ := jet_unique (series_jet hbn hs) hj
  have hlt : ‖(η : ℂ)‖ < 1 / 48 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hη]
    unfold cap at hc
    linarith
  have key (j : ℕ) : ‖f η - ∑ i ∈ Finset.range (j + 1), b i * (η : ℂ)^i‖ ≤
      η^j * err (j + 1) η := by
    obtain ⟨hsum, hle⟩ := taylor_tail (j + 1) hη hc b (fun n => hbn _)
    have h1 := (hasSum_nat_add_iff' (j + 1)).mpr (hs η hlt)
    have h2 := hsum.hasSum.mul_left ((η : ℂ)^j)
    have he : (fun n => b (n + (j + 1)) * (η : ℂ)^(n + (j + 1))) =
        fun n => (η : ℂ)^j * (b (j + 1 + n) * (η : ℂ)^(n + 1)) := by
      funext n
      rw [add_comm n (j + 1)]
      ring
    rw [he] at h1
    rw [h1.unique h2, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hη]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  have k2 := key 2
  have k3 := key 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, e0, e1, e2, e3, zero_add, pow_zero,
    mul_one, pow_one] at k2 k3
  exact ⟨k2, k3⟩

/-- Division by s on [1/5, 1] and the Cauchy derivative bound on a disc of radius 1/5.
Here G is a holomorphic extension of t ↦ t b(t) bounded by E on the disc of radius 6/5. -/
theorem remainder_division {G : ℂ → ℂ} {E : ℝ}
    (hd : ∀ z : ℂ, ‖z‖ ≤ 6 / 5 → DifferentiableAt ℂ G z)
    (hb : ∀ z : ℂ, ‖z‖ ≤ 6 / 5 → ‖G z‖ ≤ E) {b : ℝ → ℝ}
    (hG : ∀ t : ℝ, 0 < t → t < 6 / 5 → t * b t = (G t).re) {s : ℝ}
    (hs : 1 / 5 ≤ s) (hs' : s ≤ 1) :
    |b s| ≤ 5 * E ∧ ∃ d, HasDerivAt b d s ∧ |s * d| ≤ 10 * E := by
  have hs0 : 0 < s := by linarith
  have hsn : ‖(s : ℂ)‖ = s := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0.le]
  have hsub : ∀ z ∈ Metric.closedBall (s : ℂ) (1 / 5), ‖z‖ ≤ 6 / 5 := by
    intro z hz
    have h1 : ‖z - s‖ ≤ 1 / 5 := by simpa [dist_eq_norm] using hz
    have h2 := norm_add_le (z - s) s
    rw [sub_add_cancel, hsn] at h2
    linarith
  have hdo : DifferentiableOn ℂ G (Metric.closedBall (s : ℂ) (1 / 5)) := fun z hz =>
    (hd z (hsub z hz)).differentiableWithinAt
  have hC := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 5)
    (hdo.diffContOnCl_ball subset_rfl) (C := E)
    (fun z hz => hb z (hsub z (Metric.sphere_subset_closedBall hz)))
  have hsle : ‖(s : ℂ)‖ ≤ 6 / 5 := by rw [hsn]; linarith
  have hder : HasDerivAt (fun t : ℝ => (G t).re) (deriv G s).re s :=
    (hd s hsle).hasDerivAt.real_of_complex
  have hev : b =ᶠ[𝓝 s] fun t => (G t).re / t := by
    filter_upwards [Ioo_mem_nhds hs0 (show s < 6 / 5 by linarith)] with t ht
    rw [eq_div_iff ht.1.ne', mul_comm]
    exact hG t ht.1 ht.2
  have hq := (hder.fun_div (hasDerivAt_id' s) hs0.ne').congr_of_eventuallyEq hev
  have hbs : s * b s = (G s).re := hG s hs0 (by linarith)
  have h1 : |s * b s| ≤ E := by
    rw [hbs]
    exact (Complex.abs_re_le_norm _).trans (hb s hsle)
  have h2 : |b s + s * (((deriv G s).re * s - (G s).re * 1) / s^2)| ≤ 5 * E := by
    have he : b s + s * (((deriv G s).re * s - (G s).re * 1) / s^2) = (deriv G s).re := by
      rw [← hbs]
      field_simp
      ring
    rw [he]
    exact (Complex.abs_re_le_norm _).trans (by linarith)
  obtain ⟨hb5, hd10⟩ := product_error hs h1 h2
  exact ⟨hb5, _, hq, hd10⟩

end Clipping
