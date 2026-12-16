module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
noncomputable section
namespace Clipping
open Metric Set Filter
open scoped NNReal Topology ContDiff

/-!
# Differentiable dependence of a flow on its initial point

Let `G` be a C¹ vector field on a finite-dimensional real normed space and let `ψ` be a global
flow of `G`: `ψ 0 p = p` and `ψ · p` solves x' = G(x) on all of `ℝ` for every `p`. This file
proves that `ψ` is bounded on bounded sets over compact time intervals, Lipschitz in the initial
point there, and jointly continuous; that `ψ t` is differentiable at every point, with
derivative the solution of the variational equation U' = DG(ψ) ∘ U with U(0) = id; and that this
solution is jointly continuous. Solutions are taken as given: no existence theorem is used.

The estimates are for times in a symmetric interval |t| ≤ T, and rest on two-sided forms of
Grönwall's inequality.
-/

section Gronwall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An explicit majorant of the Grönwall bound: for nonnegative `K` and `ε`,
`gronwallBound δ K ε x ≤ (δ + ε x) exp (K x)`. -/
theorem gronwallBound_le_mul_exp {δ K ε x : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε) :
    gronwallBound δ K ε x ≤ (δ + ε * x) * Real.exp (K * x) := by
  rcases eq_or_lt_of_le hK with rfl | hK'
  · simp [gronwallBound_K0]
  · rw [gronwallBound_of_K_ne_0 hK'.ne']
    have h1 : (1 - K * x) * Real.exp (K * x) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(K * x)))
        (Real.exp_pos (K * x)).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
      linarith
    have h3 : ε / K * (Real.exp (K * x) - 1) ≤ ε * x * Real.exp (K * x) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hK']
      nlinarith [mul_le_mul_of_nonneg_left h1 hε]
    linarith

/-- Grönwall's inequality on a symmetric time interval: if `z` is differentiable with
`‖z'‖ ≤ K ‖z‖ + ε` for `|t| ≤ T`, then `‖z t‖ ≤ (‖z 0‖ + ε T) exp (K T)` for `|t| ≤ T`. -/
theorem norm_le_mul_exp_of_norm_deriv_le {z z' : ℝ → E} {K ε T : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hz : ∀ t, HasDerivAt z (z' t) t) (hb : ∀ t, |t| ≤ T → ‖z' t‖ ≤ K * ‖z t‖ + ε) {t : ℝ}
    (ht : |t| ≤ T) : ‖z t‖ ≤ (‖z 0‖ + ε * T) * Real.exp (K * T) := by
  have hT : 0 ≤ T := (abs_nonneg t).trans ht
  have key : ∀ w w' : ℝ → E, (∀ s, HasDerivAt w (w' s) s) →
      (∀ s, |s| ≤ T → ‖w' s‖ ≤ K * ‖w s‖ + ε) → ∀ s, 0 ≤ s → s ≤ T →
      ‖w s‖ ≤ (‖w 0‖ + ε * T) * Real.exp (K * T) := by
    intro w w' hw hwb s hs0 hsT
    have hc : ContinuousOn w (Icc 0 T) := fun x _ => (hw x).continuousAt.continuousWithinAt
    have h := norm_le_gronwallBound_of_norm_deriv_right_le hc
      (fun x _ => (hw x).hasDerivWithinAt) le_rfl
      (fun x hx => hwb x (by rw [abs_of_nonneg hx.1]; exact hx.2.le)) s ⟨hs0, hsT⟩
    rw [sub_zero] at h
    refine h.trans ((gronwallBound_le_mul_exp hK hε).trans ?_)
    gcongr
  rcases le_total 0 t with h0 | h0
  · exact key z z' hz hb t h0 (by rwa [abs_of_nonneg h0] at ht)
  · have h := key (fun s => z (-s)) (fun s => -z' (-s))
      (fun s => by
        have h := (hz (-s)).scomp s (hasDerivAt_neg s)
        rw [neg_one_smul] at h
        exact h)
      (fun s hs => by simpa using hb (-s) (by rwa [abs_neg])) (-t) (by linarith)
      (by rwa [abs_of_nonpos h0] at ht)
    simpa using h

/-- Grönwall's inequality below a threshold, on a symmetric time interval: if `z` is
differentiable, `‖z'‖ ≤ K ‖z‖` holds at the times `|t| ≤ T` where `‖z t‖ ≤ ρ`, and
`‖z 0‖ ≤ ρ exp (-(K + 1) T)`, then `‖z t‖ ≤ ρ` for `|t| ≤ T`. The differential inequality is
not assumed where `z` is large, so this bound can be used to show that `z` stays small. -/
theorem norm_le_of_norm_deriv_le_of_norm_le {z z' : ℝ → E} {K ρ T : ℝ} (hK : 0 ≤ K)
    (hρ : 0 < ρ) (hz : ∀ t, HasDerivAt z (z' t) t)
    (hb : ∀ t, |t| ≤ T → ‖z t‖ ≤ ρ → ‖z' t‖ ≤ K * ‖z t‖)
    (h0 : ‖z 0‖ ≤ ρ * Real.exp (-((K + 1) * T))) {t : ℝ} (ht : |t| ≤ T) : ‖z t‖ ≤ ρ := by
  have key : ∀ w w' : ℝ → E, (∀ s, HasDerivAt w (w' s) s) →
      (∀ s, |s| ≤ T → ‖w s‖ ≤ ρ → ‖w' s‖ ≤ K * ‖w s‖) →
      ‖w 0‖ ≤ ρ * Real.exp (-((K + 1) * T)) → ∀ s, 0 ≤ s → s ≤ T → ‖w s‖ ≤ ρ := by
    intro w w' hw hwb hw0 s hs0 hsT
    have hB : ∀ x, HasDerivAt (fun x => ρ * Real.exp ((K + 1) * (x - T)))
        ((K + 1) * (ρ * Real.exp ((K + 1) * (x - T)))) x := by
      intro x
      have h1 : HasDerivAt (fun x => (K + 1) * (x - T)) (K + 1) x := by
        simpa using ((hasDerivAt_id x).sub_const T).const_mul (K + 1)
      have h2 := h1.exp.const_mul ρ
      convert h2 using 1
      ring
    have hBle : ∀ x, x ≤ T → ρ * Real.exp ((K + 1) * (x - T)) ≤ ρ := fun x hx =>
      mul_le_of_le_one_right hρ.le (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)))
    have h := image_norm_le_of_norm_deriv_right_lt_deriv_boundary' (f := w) (f' := w')
      (a := 0) (b := T) (B := fun x => ρ * Real.exp ((K + 1) * (x - T)))
      (B' := fun x => (K + 1) * (ρ * Real.exp ((K + 1) * (x - T))))
      (fun x _ => (hw x).continuousAt.continuousWithinAt) (fun x _ => (hw x).hasDerivWithinAt)
      (by simpa using hw0) (fun x _ => (hB x).continuousAt.continuousWithinAt)
      (fun x _ => (hB x).hasDerivWithinAt) (fun x hx hxB => ?_) ⟨hs0, hsT⟩
    · exact h.trans (hBle s hsT)
    · have hpos : 0 < ρ * Real.exp ((K + 1) * (x - T)) := by positivity
      have h1 := hwb x (by rw [abs_of_nonneg hx.1]; exact hx.2.le)
        (hxB.trans_le (hBle x hx.2.le))
      rw [hxB] at h1
      linarith
  rcases le_total 0 t with h0t | h0t
  · exact key z z' hz hb h0 t h0t (by rwa [abs_of_nonneg h0t] at ht)
  · have h := key (fun s => z (-s)) (fun s => -z' (-s))
      (fun s => by
        have h := (hz (-s)).scomp s (hasDerivAt_neg s)
        rw [neg_one_smul] at h
        exact h)
      (fun s hs hzs => by simpa using hb (-s) (by rwa [abs_neg]) hzs) (by simpa using h0)
      (-t) (by linarith) (by rwa [abs_of_nonpos h0t] at ht)
    simpa using h

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Growth of a solution of the linear equation U' = A ∘ U: if `‖A t‖ ≤ M` for `|t| ≤ T`, then
`‖U t‖ ≤ ‖U 0‖ exp (M T)` for `|t| ≤ T`. -/
theorem linear_flow_norm_le {A : ℝ → E →L[ℝ] E} {U : ℝ → F →L[ℝ] E} {M T : ℝ} (hM : 0 ≤ M)
    (hU : ∀ t, HasDerivAt U (A t ∘L U t) t) (hA : ∀ t, |t| ≤ T → ‖A t‖ ≤ M) {t : ℝ}
    (ht : |t| ≤ T) : ‖U t‖ ≤ ‖U 0‖ * Real.exp (M * T) := by
  have h := norm_le_mul_exp_of_norm_deriv_le hM le_rfl hU (fun s hs => by
    rw [add_zero]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hA s hs) (norm_nonneg _))) ht
  rwa [zero_mul, add_zero] at h

/-- Continuous dependence of a solution of the linear equation U' = A ∘ U on its coefficient:
if `‖A t‖ ≤ M`, `‖A t - B t‖ ≤ η` and `‖V t‖ ≤ N` for `|t| ≤ T`, where V' = B ∘ V, then
`‖U t - V t‖ ≤ (‖U 0 - V 0‖ + η N T) exp (M T)` for `|t| ≤ T`. -/
theorem linear_flow_dist_le {A B : ℝ → E →L[ℝ] E} {U V : ℝ → F →L[ℝ] E} {M N η T : ℝ}
    (hM : 0 ≤ M) (hN : 0 ≤ N) (hη : 0 ≤ η) (hU : ∀ t, HasDerivAt U (A t ∘L U t) t)
    (hV : ∀ t, HasDerivAt V (B t ∘L V t) t) (hA : ∀ t, |t| ≤ T → ‖A t‖ ≤ M)
    (hAB : ∀ t, |t| ≤ T → ‖A t - B t‖ ≤ η) (hVN : ∀ t, |t| ≤ T → ‖V t‖ ≤ N) {t : ℝ}
    (ht : |t| ≤ T) : ‖U t - V t‖ ≤ (‖U 0 - V 0‖ + η * N * T) * Real.exp (M * T) := by
  refine norm_le_mul_exp_of_norm_deriv_le (z := fun s => U s - V s)
    (z' := fun s => A s ∘L U s - B s ∘L V s) hM (mul_nonneg hη hN)
    (fun s => (hU s).sub (hV s)) (fun s hs => ?_) ht
  have e : A s ∘L U s - B s ∘L V s = A s ∘L (U s - V s) + (A s - B s) ∘L V s := by
    rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]
    abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hA s hs) (norm_nonneg _))
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hAB s hs) (hVN s hs) (norm_nonneg _) hη)

end Gronwall

section Uniform

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A C¹ map on a finite-dimensional space has a bounded derivative on every ball, and is
Lipschitz there with the same constant. -/
theorem fderiv_bound_ball {G : X → Y} (hG : ContDiff ℝ 1 G) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ y, ‖y‖ ≤ R → ‖fderiv ℝ G y‖ ≤ M) ∧
      ∀ y y', ‖y‖ ≤ R → ‖y'‖ ≤ R → ‖G y' - G y‖ ≤ M * ‖y' - y‖ := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : X) R).exists_bound_of_continuousOn
    (hG.continuous_fderiv one_ne_zero).continuousOn
  have hb : ∀ y, ‖y‖ ≤ R → ‖fderiv ℝ G y‖ ≤ max M 0 := fun y hy =>
    (hM y (mem_closedBall_zero_iff.mpr hy)).trans (le_max_left _ _)
  refine ⟨max M 0, le_max_right _ _, hb, fun y y' hy hy' => ?_⟩
  exact (convex_closedBall (0 : X) R).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => (hG.differentiable one_ne_zero) x)
    (fun x hx => hb x (mem_closedBall_zero_iff.mp hx)) (mem_closedBall_zero_iff.mpr hy)
    (mem_closedBall_zero_iff.mpr hy')

/-- The first-order remainder of a C¹ map on a finite-dimensional space is small uniformly on
every ball: for `ε > 0` there is `δ > 0` with `‖G y' - G y - DG(y)(y' - y)‖ ≤ ε ‖y' - y‖`
whenever `‖y‖ ≤ R` and `‖y' - y‖ ≤ δ`. -/
theorem fderiv_remainder_uniform {G : X → Y} (hG : ContDiff ℝ 1 G) (R : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ y y' : X, ‖y‖ ≤ R → ‖y' - y‖ ≤ δ →
      ‖G y' - G y - fderiv ℝ G y (y' - y)‖ ≤ ε * ‖y' - y‖ := by
  have huc := (isCompact_closedBall (0 : X) (R + 1)).uniformContinuousOn_of_continuous
    (hG.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨δ₀, hδ₀, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  have hmin : 0 < min (δ₀ / 2) 1 := by positivity
  refine ⟨min (δ₀ / 2) 1, hmin, fun y y' hy hyy' => ?_⟩
  refine (convex_closedBall y (min (δ₀ / 2) 1)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun x _ => ((hG.differentiable one_ne_zero) x).hasFDerivAt.hasFDerivWithinAt)
    (fun x hx => ?_) (mem_closedBall_self hmin.le) (mem_closedBall.mpr (by rwa [dist_eq_norm]))
  rw [mem_closedBall, dist_eq_norm] at hx
  have h1 : ‖x‖ ≤ R + 1 := by
    have h := norm_le_norm_add_norm_sub' x y
    linarith [min_le_right (δ₀ / 2) 1]
  rw [← dist_eq_norm]
  exact (hδ x (mem_closedBall_zero_iff.mpr h1) y (mem_closedBall_zero_iff.mpr (by linarith))
    (by rw [dist_eq_norm]; linarith [min_le_left (δ₀ / 2) 1])).le

/-- The derivative of a C¹ map on a finite-dimensional space is uniformly continuous on every
ball: for `ε > 0` there is `δ > 0` with `‖DG(y') - DG(y)‖ ≤ ε` whenever `‖y‖ ≤ R`, `‖y'‖ ≤ R` and
`‖y' - y‖ ≤ δ`. -/
theorem fderiv_uniform_ball {G : X → Y} (hG : ContDiff ℝ 1 G) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y y' : X, ‖y‖ ≤ R → ‖y'‖ ≤ R → ‖y' - y‖ ≤ δ →
      ‖fderiv ℝ G y' - fderiv ℝ G y‖ ≤ ε := by
  have huc := (isCompact_closedBall (0 : X) R).uniformContinuousOn_of_continuous
    (hG.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨δ₀, hδ₀, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  refine ⟨δ₀ / 2, by positivity, fun y y' hy hy' hyy' => ?_⟩
  rw [← dist_eq_norm]
  exact (hδ y' (mem_closedBall_zero_iff.mpr hy') y (mem_closedBall_zero_iff.mpr hy)
    (by rw [dist_eq_norm]; linarith)).le

/-- A criterion for joint continuity: a family `f t p` that is continuous in `t` for every `p`,
and continuous in `p` uniformly for `t` in compact intervals, is jointly continuous. -/
theorem continuous_of_uniform_in_time {P Z : Type*} [PseudoMetricSpace P] [PseudoMetricSpace Z]
    {f : ℝ → P → Z} (ht : ∀ p, Continuous fun t => f t p)
    (hp : ∀ (T : ℝ) (p₀ : P) (ε : ℝ), 0 < ε → ∃ δ > 0, ∀ t p, |t| ≤ T → dist p p₀ ≤ δ →
      dist (f t p) (f t p₀) ≤ ε) : Continuous fun q : ℝ × P => f q.1 q.2 := by
  refine continuous_iff_continuousAt.mpr fun q₀ => Metric.continuousAt_iff.mpr fun ε hε => ?_
  obtain ⟨δ₁, hδ₁, h1⟩ := hp (|q₀.1| + 1) q₀.2 (ε / 3) (by positivity)
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.mp (ht q₀.2).continuousAt (ε / 3)
    (by positivity)
  refine ⟨min δ₁ (min δ₂ 1), by positivity, fun q hq => ?_⟩
  rw [Prod.dist_eq] at hq
  have hq1 : dist q.1 q₀.1 < min δ₁ (min δ₂ 1) := (le_max_left _ _).trans_lt hq
  have hq2 : dist q.2 q₀.2 < min δ₁ (min δ₂ 1) := (le_max_right _ _).trans_lt hq
  have hT : |q.1| ≤ |q₀.1| + 1 := by
    have h3 : |q.1 - q₀.1| < 1 := by
      rw [← Real.dist_eq]
      exact hq1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have h4 := abs_sub_abs_le_abs_sub q.1 q₀.1
    linarith
  have h5 := h1 q.1 q.2 hT (hq2.le.trans (min_le_left _ _))
  have h6 := h2 (hq1.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have h7 := dist_triangle (f q.1 q.2) (f q.1 q₀.2) (f q₀.1 q₀.2)
  linarith

/-- Partial derivatives of class C^n give class C^(n+1): if `f t p` has derivative `g t p` in
the real variable `t` and Fréchet derivative `U t p` in `p`, and `g` and `U` are jointly C^n,
then `f` is jointly C^(n+1). -/
theorem contDiff_succ_of_partial {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ}
    {f g : ℝ → P → Y} {U : ℝ → P → P →L[ℝ] Y}
    (hg : ∀ t p, HasDerivAt (fun s => f s p) (g t p) t) (hU : ∀ t p, HasFDerivAt (f t) (U t p) p)
    (hgn : ContDiff ℝ n fun q : ℝ × P => g q.1 q.2)
    (hUn : ContDiff ℝ n fun q : ℝ × P => U q.1 q.2) :
    ContDiff ℝ (n + 1) fun q : ℝ × P => f q.1 q.2 := by
  have h1 : ContDiff ℝ n fun q : ℝ × P => ContinuousLinearMap.toSpanSingleton ℝ (g q.1 q.2) :=
    (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := Y)).contDiff.comp hgn
  rw [contDiff_succ_iff_hasFDerivAt]
  refine ⟨fun q => (ContinuousLinearMap.toSpanSingleton ℝ (g q.1 q.2)).coprod (U q.1 q.2),
    (ContinuousLinearMap.coprodEquivL (𝕜 := ℝ) (E := ℝ) (F := P) (G := Y) ℝ).contDiff.comp
      (h1.prodMk hUn), fun q => ?_⟩
  exact (hasStrictFDerivAt_uncurry_coprod (f := f)
    (f₁ := fun t p => ContinuousLinearMap.toSpanSingleton ℝ (g t p)) (f₂ := U) (u := q)
    (Eventually.of_forall fun v => (hg v.1 v.2).hasFDerivAt)
    (Eventually.of_forall fun v => hU v.1 v.2) h1.continuous.continuousAt
    hUn.continuous.continuousAt).hasFDerivAt

end Uniform

section Flow

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {G : X → X} {ψ : ℝ → X → X}

/-- A global flow of a C¹ field on a finite-dimensional space is bounded on bounded sets over
compact time intervals: for all `T` and `R` there is `R'` with `‖ψ t p‖ ≤ R'` for `|t| ≤ T` and
`‖p‖ ≤ R`. Near a given initial point, trajectories stay within distance one of its trajectory
by Grönwall's inequality below a threshold, and a ball is covered by finitely many such
neighbourhoods. -/
theorem flow_bounded (hG : ContDiff ℝ 1 G)
    (hψ : ∀ t p, HasDerivAt (fun s => ψ s p) (G (ψ t p)) t) (h0 : ∀ p, ψ 0 p = p) (T R : ℝ) :
    ∃ R' : ℝ, ∀ t p, |t| ≤ T → ‖p‖ ≤ R → ‖ψ t p‖ ≤ R' := by
  have h := (isCompact_closedBall (0 : X) R).induction_on
    (p := fun s => ∃ R' : ℝ, ∀ t, ∀ p ∈ s, |t| ≤ T → ‖ψ t p‖ ≤ R')
    ⟨0, fun _ _ hp => (notMem_empty _ hp).elim⟩
    (fun s u hsu ⟨R', h⟩ => ⟨R', fun t p hp => h t p (hsu hp)⟩)
    (fun s u ⟨R₁, h₁⟩ ⟨R₂, h₂⟩ => ⟨max R₁ R₂, fun t p hp ht => hp.elim
      (fun hp => (h₁ t p hp ht).trans (le_max_left _ _))
      (fun hp => (h₂ t p hp ht).trans (le_max_right _ _))⟩)
    (fun p₀ _ => ?_)
  · obtain ⟨R', hR'⟩ := h
    exact ⟨R', fun t p ht hp => hR' t p (mem_closedBall_zero_iff.mpr hp) ht⟩
  · obtain ⟨R₀, hR₀⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn
      (f := fun t => ψ t p₀)
      (continuous_iff_continuousAt.mpr fun t => (hψ t p₀).continuousAt).continuousOn
    have hR₀' : ∀ s, |s| ≤ T → ‖ψ s p₀‖ ≤ R₀ := fun s hs => hR₀ s (abs_le.mp hs)
    obtain ⟨M, hM0, -, hML⟩ := fderiv_bound_ball hG (R₀ + 1)
    refine ⟨closedBall p₀ (Real.exp (-((M + 1) * T))),
      mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ (Real.exp_pos _)), R₀ + 1,
      fun t p hp ht => ?_⟩
    have h1 := norm_le_of_norm_deriv_le_of_norm_le (z := fun s => ψ s p - ψ s p₀)
      (z' := fun s => G (ψ s p) - G (ψ s p₀)) hM0 one_pos (fun s => (hψ s p).sub (hψ s p₀))
      (fun s hs hz => hML _ _ (by linarith [hR₀' s hs]) (by
        have h2 := norm_le_norm_add_norm_sub' (ψ s p) (ψ s p₀)
        linarith [hR₀' s hs]))
      (by
        rw [h0, h0, one_mul, ← dist_eq_norm]
        exact mem_closedBall.mp hp) ht
    have h2 := norm_le_norm_add_norm_sub' (ψ t p) (ψ t p₀)
    linarith [hR₀' t ht]

/-- Lipschitz dependence of a flow on its initial point: let `ψ` be a global flow of a C¹ field
`G`. Then for all `T` and `R` there is `C` with `‖ψ t p - ψ t q‖ ≤ C ‖p - q‖` for `|t| ≤ T` and
`p`, `q` in the ball of radius `R`. -/
theorem flow_dist_le (hG : ContDiff ℝ 1 G)
    (hψ : ∀ t p, HasDerivAt (fun s => ψ s p) (G (ψ t p)) t) (h0 : ∀ p, ψ 0 p = p) (T R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t p q, |t| ≤ T → ‖p‖ ≤ R → ‖q‖ ≤ R →
      ‖ψ t p - ψ t q‖ ≤ C * ‖p - q‖ := by
  obtain ⟨R', hR'⟩ := flow_bounded hG hψ h0 T R
  obtain ⟨M, hM0, -, hML⟩ := fderiv_bound_ball hG R'
  refine ⟨Real.exp (M * T), (Real.exp_pos _).le, fun t p q ht hp hq => ?_⟩
  have h := norm_le_mul_exp_of_norm_deriv_le (z := fun s => ψ s p - ψ s q)
    (z' := fun s => G (ψ s p) - G (ψ s q)) hM0 le_rfl (fun s => (hψ s p).sub (hψ s q))
    (fun s hs => by
      rw [add_zero]
      exact hML _ _ (hR' s q hs hq) (hR' s p hs hp)) ht
  simp only [h0, zero_mul, add_zero] at h
  rwa [mul_comm] at h

/-- A global flow of a C¹ field on a finite-dimensional space is jointly continuous in time and
initial point. -/
theorem flow_continuous (hG : ContDiff ℝ 1 G)
    (hψ : ∀ t p, HasDerivAt (fun s => ψ s p) (G (ψ t p)) t) (h0 : ∀ p, ψ 0 p = p) :
    Continuous fun q : ℝ × X => ψ q.1 q.2 := by
  refine continuous_of_uniform_in_time
    (fun p => continuous_iff_continuousAt.mpr fun t => (hψ t p).continuousAt)
    fun T p₀ ε hε => ?_
  obtain ⟨C, hC0, hC⟩ := flow_dist_le hG hψ h0 T (‖p₀‖ + 1)
  refine ⟨min 1 (ε / (C + 1)), by positivity, fun t p ht hp => ?_⟩
  rw [dist_eq_norm] at hp ⊢
  have hp1 : ‖p‖ ≤ ‖p₀‖ + 1 := by
    have h := norm_le_norm_add_norm_sub' p p₀
    linarith [min_le_left 1 (ε / (C + 1))]
  refine (hC t p p₀ ht hp1 (by linarith)).trans ?_
  calc C * ‖p - p₀‖ ≤ C * (ε / (C + 1)) := by
        gcongr
        exact hp.trans (min_le_right _ _)
    _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

/-- Differentiability of a flow in its initial point: let `ψ` be a global flow of a C¹ field `G`
on a finite-dimensional space, and let `U` solve the variational equation U' = DG(ψ t p) ∘ U
with U(0) = id. Then `ψ t` has Fréchet derivative `U t` at `p`. -/
theorem flow_hasFDerivAt (hG : ContDiff ℝ 1 G)
    (hψ : ∀ t p, HasDerivAt (fun s => ψ s p) (G (ψ t p)) t) (h0 : ∀ p, ψ 0 p = p) {p : X}
    {U : ℝ → X →L[ℝ] X} (hU : ∀ t, HasDerivAt U (fderiv ℝ G (ψ t p) ∘L U t) t)
    (hU0 : U 0 = ContinuousLinearMap.id ℝ X) (t : ℝ) : HasFDerivAt (ψ t) (U t) p := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨T, hT⟩ : ∃ T, T = |t| := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := hT ▸ abs_nonneg t
  obtain ⟨R', hR'⟩ := flow_bounded hG hψ h0 T (‖p‖ + 1)
  obtain ⟨M, hM0, hMb, -⟩ := fderiv_bound_ball hG R'
  obtain ⟨C, hC0, hC⟩ := flow_dist_le hG hψ h0 T (‖p‖ + 1)
  have hden : 0 < C * T * Real.exp (M * T) + 1 := by positivity
  obtain ⟨ε, hε⟩ : ∃ ε, ε = c / (C * T * Real.exp (M * T) + 1) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    positivity
  obtain ⟨δ, hδ0, hδ⟩ := fderiv_remainder_uniform hG R' hε0
  have hr : 0 < min 1 (δ / (C + 1)) := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : X) hr] with h hh
  rw [mem_ball_zero_iff] at hh
  have hh1 : ‖p + h‖ ≤ ‖p‖ + 1 :=
    (norm_add_le _ _).trans (by linarith [min_le_left 1 (δ / (C + 1))])
  have hCh : C * ‖h‖ ≤ δ := by
    calc C * ‖h‖ ≤ C * (δ / (C + 1)) := by
          gcongr
          exact hh.le.trans (min_le_right _ _)
      _ ≤ δ := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
  have hz := norm_le_mul_exp_of_norm_deriv_le (z := fun s => ψ s (p + h) - ψ s p - U s h)
    (z' := fun s => G (ψ s (p + h)) - G (ψ s p) - (fderiv ℝ G (ψ s p) ∘L U s) h)
    (K := M) (ε := ε * (C * ‖h‖)) (T := T) hM0 (by positivity)
    (fun s => ((hψ s (p + h)).sub (hψ s p)).sub
      ((ContinuousLinearMap.apply ℝ X h).hasFDerivAt.comp_hasDerivAt s (hU s)))
    (fun s hs => ?_) (t := t) hT.ge
  · simp only [h0, hU0, ContinuousLinearMap.id_apply, add_sub_cancel_left, sub_self, norm_zero,
      zero_add] at hz
    refine hz.trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right
      (show ε * (C * T * Real.exp (M * T)) ≤ c from ?_) (norm_nonneg h)))
    · ring
    · have h1 : ε * (C * T * Real.exp (M * T) + 1) = c := by
        rw [hε]
        exact div_mul_cancel₀ _ hden.ne'
      linarith
  · have hy : ‖ψ s p‖ ≤ R' := hR' s p hs (by linarith)
    have hyy : ‖ψ s (p + h) - ψ s p‖ ≤ C * ‖h‖ := by
      simpa using hC s (p + h) p hs hh1 (by linarith)
    have hrem := hδ (ψ s p) (ψ s (p + h)) hy (hyy.trans hCh)
    have e : G (ψ s (p + h)) - G (ψ s p) - (fderiv ℝ G (ψ s p) ∘L U s) h =
        fderiv ℝ G (ψ s p) (ψ s (p + h) - ψ s p - U s h) + (G (ψ s (p + h)) - G (ψ s p) -
          fderiv ℝ G (ψ s p) (ψ s (p + h) - ψ s p)) := by
      simp only [ContinuousLinearMap.comp_apply, map_sub]
      abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact ((fderiv ℝ G (ψ s p)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hMb _ hy) (norm_nonneg _))
    · exact hrem.trans (mul_le_mul_of_nonneg_left hyy hε0.le)

/-- Solutions of the variational equation U' = DG(ψ t p) ∘ U, U(0) = id, along a global flow of
a C¹ field on a finite-dimensional space are bounded over compact time intervals and bounded
sets of initial points. -/
theorem variational_bounded (hG : ContDiff ℝ 1 G)
    (hψ : ∀ t p, HasDerivAt (fun s => ψ s p) (G (ψ t p)) t) (h0 : ∀ p, ψ 0 p = p)
    {U : ℝ → X → X →L[ℝ] X}
    (hU : ∀ t p, HasDerivAt (fun s => U s p) (fderiv ℝ G (ψ t p) ∘L U t p) t)
    (hU0 : ∀ p, U 0 p = ContinuousLinearMap.id ℝ X) (T R : ℝ) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ t p, |t| ≤ T → ‖p‖ ≤ R → ‖U t p‖ ≤ N := by
  obtain ⟨R', hR'⟩ := flow_bounded hG hψ h0 T R
  obtain ⟨M, hM0, hMb, -⟩ := fderiv_bound_ball hG R'
  refine ⟨Real.exp (M * T), (Real.exp_pos _).le, fun t p ht hp => ?_⟩
  have h := linear_flow_norm_le (U := fun s => U s p) hM0 (fun s => hU s p)
    (fun s hs => hMb _ (hR' s p hs hp)) ht
  rw [hU0] at h
  exact h.trans (mul_le_of_le_one_left (Real.exp_pos _).le ContinuousLinearMap.norm_id_le)

/-- Solutions of the variational equation U' = DG(ψ t p) ∘ U, U(0) = id, along a global flow of
a C¹ field on a finite-dimensional space are jointly continuous in time and initial point. -/
theorem variational_continuous (hG : ContDiff ℝ 1 G)
    (hψ : ∀ t p, HasDerivAt (fun s => ψ s p) (G (ψ t p)) t) (h0 : ∀ p, ψ 0 p = p)
    {U : ℝ → X → X →L[ℝ] X}
    (hU : ∀ t p, HasDerivAt (fun s => U s p) (fderiv ℝ G (ψ t p) ∘L U t p) t)
    (hU0 : ∀ p, U 0 p = ContinuousLinearMap.id ℝ X) :
    Continuous fun q : ℝ × X => U q.1 q.2 := by
  refine continuous_of_uniform_in_time
    (fun p => continuous_iff_continuousAt.mpr fun t => (hU t p).continuousAt)
    fun T₀ p₀ ε hε => ?_
  obtain ⟨T, hT⟩ : ∃ T, T = |T₀| := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := hT ▸ abs_nonneg T₀
  obtain ⟨R', hR'⟩ := flow_bounded hG hψ h0 T (‖p₀‖ + 1)
  obtain ⟨M, hM0, hMb, -⟩ := fderiv_bound_ball hG R'
  obtain ⟨C, hC0, hC⟩ := flow_dist_le hG hψ h0 T (‖p₀‖ + 1)
  obtain ⟨N, hN0, hN⟩ := variational_bounded hG hψ h0 hU hU0 T (‖p₀‖ + 1)
  have hden : 0 < N * T * Real.exp (M * T) + 1 := by positivity
  obtain ⟨η, hη⟩ : ∃ η, η = ε / (N * T * Real.exp (M * T) + 1) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    positivity
  obtain ⟨δ, hδ0, hδ⟩ := fderiv_uniform_ball hG R' hη0
  refine ⟨min 1 (δ / (C + 1)), by positivity, fun t p ht hp => ?_⟩
  rw [dist_eq_norm] at hp ⊢
  have ht' : |t| ≤ T := ht.trans (hT ▸ le_abs_self T₀)
  have hp1 : ‖p‖ ≤ ‖p₀‖ + 1 := by
    have h := norm_le_norm_add_norm_sub' p p₀
    linarith [min_le_left 1 (δ / (C + 1))]
  have hCp : C * ‖p - p₀‖ ≤ δ := by
    calc C * ‖p - p₀‖ ≤ C * (δ / (C + 1)) := by
          gcongr
          exact hp.trans (min_le_right _ _)
      _ ≤ δ := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
  have h := linear_flow_dist_le (U := fun s => U s p) (V := fun s => U s p₀) hM0 hN0 hη0.le
    (fun s => hU s p) (fun s => hU s p₀) (fun s hs => hMb _ (hR' s p hs hp1))
    (fun s hs => hδ _ _ (hR' s p₀ hs (by linarith)) (hR' s p hs hp1)
      ((hC s p p₀ hs hp1 (by linarith)).trans hCp))
    (fun s hs => hN s p₀ hs (by linarith)) ht'
  simp only [hU0, sub_self, norm_zero, zero_add] at h
  refine h.trans (le_of_eq_of_le (mul_assoc _ _ _) ?_)
  have h1 : η * (N * T * Real.exp (M * T) + 1) = ε := by
    rw [hη]
    exact div_mul_cancel₀ _ hden.ne'
  nlinarith

end Flow

end Clipping
