module

public import Clipping.Sharpness

@[expose] public section
noncomputable section
namespace Clipping
open WithLp Set Filter
open scoped Topology NNReal RealInnerProductSpace

section Block

variable {X Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

omit [InnerProductSpace ℝ X] [InnerProductSpace ℝ Z] in
/-- On the product X × Z with the 2-norm, ‖w‖ ≤ ‖w₁‖ + ‖w₂‖. -/
theorem block_norm_le (w : WithLp 2 (X × Z)) : ‖w‖ ≤ ‖w.fst‖ + ‖w.snd‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 w
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [h]
  nlinarith [norm_nonneg w.fst, norm_nonneg w.snd]

/-- Decay of the second component. If the second component of a field F on X × Z is
-σ(w) w₂, then along every solution of w' = F(w) the second component satisfies
‖z(t₁)‖ ≤ ‖z(t₀)‖ exp(-s₀ (t₁ - t₀)) whenever σ ≥ s₀ along the solution on [t₀, t₁]. -/
theorem snd_decay {F : WithLp 2 (X × Z) → WithLp 2 (X × Z)} {σ : WithLp 2 (X × Z) → ℝ}
    (hF : ∀ w, (F w).snd = -σ w • w.snd) {δ : ℝ → WithLp 2 (X × Z)}
    (hδ : ∀ t, HasDerivAt δ (F (δ t)) t) {s₀ t₀ t₁ : ℝ} (h01 : t₀ ≤ t₁)
    (hs : ∀ t ∈ Icc t₀ t₁, s₀ ≤ σ (δ t)) :
    ‖(δ t₁).snd‖ ≤ ‖(δ t₀).snd‖ * Real.exp (-(s₀ * (t₁ - t₀))) := by
  have hz : ∀ t, HasDerivAt (fun s => (δ s).snd) (-σ (δ t) • (δ t).snd) t := by
    intro t
    rw [← hF]
    exact (WithLp.sndL 2 ℝ X Z).hasFDerivAt.comp_hasDerivAt t (hδ t)
  have hφ : ∀ t, HasDerivAt (fun s => ‖(δ s).snd‖ ^ 2 * Real.exp (s * (2 * s₀)))
      (2 * ⟪(δ t).snd, -σ (δ t) • (δ t).snd⟫ * Real.exp (t * (2 * s₀)) +
        ‖(δ t).snd‖ ^ 2 * (Real.exp (t * (2 * s₀)) * (2 * s₀))) t :=
    fun t => (hz t).norm_sq.mul (hasDerivAt_mul_const (2 * s₀)).exp
  have hanti : AntitoneOn (fun s => ‖(δ s).snd‖ ^ 2 * Real.exp (s * (2 * s₀))) (Icc t₀ t₁) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun t _ => (hφ t).continuousAt.continuousWithinAt) (fun t _ => (hφ t).hasDerivWithinAt)
      fun t ht => ?_
    have hst := hs t (interior_subset ht)
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    have he := Real.exp_pos (t * (2 * s₀))
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg ‖(δ t).snd‖) he.le) (sub_nonneg.mpr hst)]
  have h1 := hanti ⟨le_rfl, h01⟩ ⟨h01, le_rfl⟩ h01
  have he : Real.exp (-(s₀ * (t₁ - t₀))) ^ 2 * Real.exp (t₁ * (2 * s₀)) =
      Real.exp (t₀ * (2 * s₀)) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  refine le_of_mul_le_mul_right ?_ (Real.exp_pos (t₁ * (2 * s₀)))
  rw [mul_pow, mul_assoc, he]
  exact h1

/-- Restart estimate. Let G be Lipschitz on the complete space X with constant K' > 0, and let
every solution of x' = G(x) starting within ρ of γ be within C₀ exp(-r t) of γ at every time
t ≥ 0. Let F on X × Z have first component within a ‖w₂‖ of G(w₁) and second component
-σ(w) w₂ with σ ≥ 0. If the first component x of a solution δ of w' = F(w) is within ρ of γ at
time t₀, then for t ≥ t₀ it is within C₀ exp(-r (t - t₀)) + a ‖z(t₀)‖ exp(K' (t - t₀)) / K'
of γ, where z is the second component (comparison with the solution of x' = G(x) through
x(t₀) by Gronwall's inequality). -/
theorem block_restart [CompleteSpace X] {G : X → X} {K' : ℝ} (hK' : 0 < K')
    (hG : LipschitzWith (Real.toNNReal K') G)
    {F : WithLp 2 (X × Z) → WithLp 2 (X × Z)} {σ : WithLp 2 (X × Z) → ℝ} {a : ℝ}
    (hF1 : ∀ w, ‖(F w).fst - G w.fst‖ ≤ a * ‖w.snd‖) (hF2 : ∀ w, (F w).snd = -σ w • w.snd)
    (hσ0 : ∀ w, 0 ≤ σ w) (ha : 0 ≤ a) {γ : ℝ → X} {ρ C₀ r : ℝ}
    (hatt : ∀ δ : ℝ → X, (∀ t, HasDerivAt δ (G (δ t)) t) → (∃ s, ‖δ 0 - γ s‖ ≤ ρ) →
      ∀ t, 0 ≤ t → ∃ s, ‖δ t - γ s‖ ≤ C₀ * Real.exp (-(r * t)))
    {δ : ℝ → WithLp 2 (X × Z)} (hδ : ∀ t, HasDerivAt δ (F (δ t)) t) {t₀ t : ℝ}
    (h0 : ∃ s, ‖(δ t₀).fst - γ s‖ ≤ ρ) (ht : t₀ ≤ t) :
    ∃ s, ‖(δ t).fst - γ s‖ ≤ C₀ * Real.exp (-(r * (t - t₀))) +
      a * ‖(δ t₀).snd‖ / K' * Real.exp (K' * (t - t₀)) := by
  obtain ⟨φ, hφ0, hφ⟩ := ode_exists (f := fun _ => G) (fun _ => continuous_const)
    (fun _ => ⟨_, fun _ _ => hG⟩) 0 (δ t₀).fst
  obtain ⟨s₁, hs₁⟩ := h0
  obtain ⟨s, hs⟩ := hatt φ hφ ⟨s₁, by rw [hφ0]; exact hs₁⟩ (t - t₀) (sub_nonneg.mpr ht)
  have hx : ∀ τ, HasDerivAt (fun s => (δ s).fst) (F (δ τ)).fst τ := fun τ =>
    (WithLp.fstL 2 ℝ X Z).hasFDerivAt.comp_hasDerivAt τ (hδ τ)
  have hy : ∀ τ, HasDerivAt (fun s => φ (s - t₀)) (G (φ (τ - t₀))) τ := fun τ =>
    HasDerivAt.comp_sub_const τ t₀ (hφ (τ - t₀))
  have hz : ∀ τ ∈ Ico t₀ t, ‖(δ τ).snd‖ ≤ ‖(δ t₀).snd‖ := fun τ hτ => by
    have h := snd_decay hF2 hδ (s₀ := 0) hτ.1 fun _ _ => hσ0 _
    simpa using h
  have hgr := dist_le_of_approx_trajectories_ODE (v := fun _ => G) (fun _ => hG)
    (f := fun s => (δ s).fst) (g := fun s => φ (s - t₀)) (a := t₀) (b := t)
    (εf := a * ‖(δ t₀).snd‖) (εg := 0) (δ := 0)
    (fun τ _ => (hx τ).continuousAt.continuousWithinAt) (fun τ _ => (hx τ).hasDerivWithinAt)
    (fun τ hτ => by
      simp only [dist_eq_norm]
      exact (hF1 _).trans (mul_le_mul_of_nonneg_left (hz τ hτ) ha))
    (fun τ _ => (hy τ).continuousAt.continuousWithinAt) (fun τ _ => (hy τ).hasDerivWithinAt)
    (fun τ _ => by simp) (by simp [hφ0]) t ⟨ht, le_rfl⟩
  simp only [Real.coe_toNNReal _ hK'.le, add_zero, dist_eq_norm] at hgr
  simp only [gronwallBound_of_K_ne_0 hK'.ne', zero_mul, zero_add] at hgr
  refine ⟨s, (norm_sub_le_norm_sub_add_norm_sub _ (φ (t - t₀)) _).trans ?_⟩
  have h2 : a * ‖(δ t₀).snd‖ / K' * (Real.exp (K' * (t - t₀)) - 1) ≤
      a * ‖(δ t₀).snd‖ / K' * Real.exp (K' * (t - t₀)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-- Windows. Under the hypotheses of `block_restart`, if the first component starts within ρ
of γ, the second component starts with norm at most ζ, and
C₀ exp(-r t₁) + a ζ exp(K' t₁) / K' ≤ ρ, then the first component is within ρ of γ at every
time k t₁, k ∈ ℕ. -/
theorem block_windows [CompleteSpace X] {G : X → X} {K' : ℝ} (hK' : 0 < K')
    (hG : LipschitzWith (Real.toNNReal K') G)
    {F : WithLp 2 (X × Z) → WithLp 2 (X × Z)} {σ : WithLp 2 (X × Z) → ℝ} {a : ℝ}
    (hF1 : ∀ w, ‖(F w).fst - G w.fst‖ ≤ a * ‖w.snd‖) (hF2 : ∀ w, (F w).snd = -σ w • w.snd)
    (hσ0 : ∀ w, 0 ≤ σ w) (ha : 0 ≤ a) {γ : ℝ → X} {ρ C₀ r : ℝ}
    (hatt : ∀ δ : ℝ → X, (∀ t, HasDerivAt δ (G (δ t)) t) → (∃ s, ‖δ 0 - γ s‖ ≤ ρ) →
      ∀ t, 0 ≤ t → ∃ s, ‖δ t - γ s‖ ≤ C₀ * Real.exp (-(r * t)))
    {δ : ℝ → WithLp 2 (X × Z)} (hδ : ∀ t, HasDerivAt δ (F (δ t)) t) {t₁ ζ : ℝ} (ht₁ : 0 ≤ t₁)
    (hwin : C₀ * Real.exp (-(r * t₁)) + a * ζ / K' * Real.exp (K' * t₁) ≤ ρ)
    (hz0 : ‖(δ 0).snd‖ ≤ ζ) (hx0 : ∃ s, ‖(δ 0).fst - γ s‖ ≤ ρ) (k : ℕ) :
    ∃ s, ‖(δ (k * t₁)).fst - γ s‖ ≤ ρ := by
  induction k with
  | zero => simpa using hx0
  | succ k ih =>
    have hk : (0 : ℝ) ≤ k * t₁ := by positivity
    have hkk : (k : ℝ) * t₁ ≤ ((k + 1 : ℕ) : ℝ) * t₁ := by push_cast; nlinarith
    obtain ⟨s, hs⟩ := block_restart hK' hG hF1 hF2 hσ0 ha hatt hδ ih hkk
    refine ⟨s, hs.trans ?_⟩
    have hz : ‖(δ (k * t₁)).snd‖ ≤ ζ := by
      have h := snd_decay hF2 hδ (s₀ := 0) hk fun _ _ => hσ0 _
      simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at h
      linarith
    have e : ((k + 1 : ℕ) : ℝ) * t₁ - k * t₁ = t₁ := by push_cast; ring
    rw [e]
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz ha) hK'.le)
      (Real.exp_pos _).le)) hwin

/-- Contracting block. Let G be Lipschitz on the complete space X and let γ be an attracting
periodic orbit of x' = G(x) with period T. Let F be a field on X × Z with the 2-norm such that
F(x, 0) = (G(x), 0), the first component of F(w) is within a ‖w₂‖ of G(w₁) (a ≥ 0), and the
second component is -σ(w) w₂, with σ ≥ 0 everywhere and σ bounded below by a positive constant
on every bounded set. Then t ↦ (γ(t), 0) is an attracting periodic orbit of w' = F(w) with
period T. -/
theorem block_attracting [CompleteSpace X] {G : X → X} {K : ℝ≥0} (hG : LipschitzWith K G)
    {γ : ℝ → X} {T : ℝ} (horb : AttractingPeriodicOrbit G γ T)
    {F : WithLp 2 (X × Z) → WithLp 2 (X × Z)} {σ : WithLp 2 (X × Z) → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hF0 : ∀ x, F (toLp 2 (x, 0)) = toLp 2 (G x, 0))
    (hF1 : ∀ w, ‖(F w).fst - G w.fst‖ ≤ a * ‖w.snd‖) (hF2 : ∀ w, (F w).snd = -σ w • w.snd)
    (hσ0 : ∀ w, 0 ≤ σ w) (hσ : ∀ R, ∃ s₀ > 0, ∀ w, ‖w‖ ≤ R → s₀ ≤ σ w) :
    AttractingPeriodicOrbit F (fun t => toLp 2 (γ t, (0 : Z))) T := by
  obtain ⟨hT, hd, hp, hmin, ρ, hρ, C₀, r, hr, hatt⟩ := horb
  obtain ⟨R₀, hR₀⟩ : ∃ R₀, ∀ s, ‖γ s‖ ≤ R₀ := by
    have hc : ContinuousOn γ (Icc 0 T) := fun t _ => (hd t).continuousAt.continuousWithinAt
    obtain ⟨R₀, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    refine ⟨R₀, fun s => ?_⟩
    obtain ⟨y, hy, hys⟩ := hp.exists_mem_Ico₀ hT s
    rw [hys]
    exact hR y (Ico_subset_Icc_self hy)
  refine ⟨hT, fun t => ?_, fun t => ?_, fun t ht h => hmin t ht ?_, ?_⟩
  · have h1 := (WithLp.prodContinuousLinearEquiv 2 ℝ X Z).symm.hasFDerivAt.comp_hasDerivAt t
      ((hd t).prodMk (hasDerivAt_const t (0 : Z)))
    rw [hF0]
    exact h1
  · show toLp 2 (γ (t + T), (0 : Z)) = toLp 2 (γ t, 0)
    rw [hp t]
  · simpa using congrArg WithLp.fst h
  obtain ⟨K', hK', hGK⟩ : ∃ K' : ℝ, 0 < K' ∧ LipschitzWith (Real.toNNReal K') G :=
    ⟨K + 1, by positivity, hG.weaken (by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
      linarith)⟩
  obtain ⟨t₁, ht₁, h1⟩ : ∃ t₁ > 0, C₀ * Real.exp (-(r * t₁)) ≤ ρ / 2 := by
    have hC : 1 < 2 * (|C₀| + ρ) / ρ := by
      rw [lt_div_iff₀ hρ]
      linarith [abs_nonneg C₀]
    refine ⟨Real.log (2 * (|C₀| + ρ) / ρ) / r, div_pos (Real.log_pos hC) hr, ?_⟩
    have e : r * (Real.log (2 * (|C₀| + ρ) / ρ) / r) = Real.log (2 * (|C₀| + ρ) / ρ) := by
      field_simp
    rw [e, Real.exp_neg, Real.exp_log (by linarith)]
    calc C₀ * (2 * (|C₀| + ρ) / ρ)⁻¹ ≤ |C₀| * (2 * (|C₀| + ρ) / ρ)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ ρ / 2 := by
          rw [inv_div, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [abs_nonneg C₀]
  obtain ⟨ζ, hζ, h2⟩ : ∃ ζ > 0, a * ζ / K' * Real.exp (K' * t₁) ≤ ρ / 2 := by
    refine ⟨ρ * K' / (2 * (a + 1) * Real.exp (K' * t₁)), by positivity, ?_⟩
    have e : a * (ρ * K' / (2 * (a + 1) * Real.exp (K' * t₁))) / K' * Real.exp (K' * t₁) =
        a * ρ / (2 * (a + 1)) := by
      field_simp
    rw [e, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hρ'0 : 0 < min ρ ζ := lt_min hρ hζ
  obtain ⟨s₀, hs₀, hσR⟩ := hσ (R₀ + |C₀| + ρ + min ρ ζ)
  have hKs : 0 < s₀ + K' := by positivity
  refine ⟨min ρ ζ, hρ'0, |C₀| + a * min ρ ζ / K' * Real.exp ((s₀ + K') * t₁) + min ρ ζ,
    min (r * (s₀ / 2 / (s₀ + K'))) (s₀ / 2), lt_min (by positivity) (by positivity),
    fun δ hδ h0 t ht => ?_⟩
  obtain ⟨s, hs⟩ := h0
  have hdiff : ∀ τ s', ‖δ τ - toLp 2 (γ s', (0 : Z))‖ ≤ ‖(δ τ).fst - γ s'‖ + ‖(δ τ).snd‖ := by
    intro τ s'
    simpa using block_norm_le (δ τ - toLp 2 (γ s', (0 : Z)))
  have hz0 : ‖(δ 0).snd‖ ≤ min ρ ζ := by
    have h := WithLp.norm_snd_le (x := δ 0 - toLp 2 (γ s, (0 : Z)))
    simp only [WithLp.sub_snd, WithLp.toLp_snd, sub_zero] at h
    linarith
  have hx0 : ∃ s', ‖(δ 0).fst - γ s'‖ ≤ ρ := by
    have h := WithLp.norm_fst_le (x := δ 0 - toLp 2 (γ s, (0 : Z)))
    simp only [WithLp.sub_fst, WithLp.toLp_fst] at h
    exact ⟨s, by linarith [min_le_left ρ ζ]⟩
  have hwind := block_windows hK' hGK hF1 hF2 hσ0 ha hatt hδ ht₁.le (by linarith)
    (hz0.trans (min_le_right _ _)) hx0
  have hzle : ∀ τ, 0 ≤ τ → ‖(δ τ).snd‖ ≤ min ρ ζ := fun τ hτ => by
    have h := snd_decay hF2 hδ (s₀ := 0) hτ fun _ _ => hσ0 _
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at h
    linarith
  have hfloor : ∀ τ, 0 ≤ τ → ∃ k : ℕ, (k : ℝ) * t₁ ≤ τ ∧ τ < k * t₁ + t₁ := fun τ hτ => by
    refine ⟨⌊τ / t₁⌋₊, ?_, ?_⟩
    · have h := Nat.floor_le (div_nonneg hτ ht₁.le)
      rwa [le_div_iff₀ ht₁] at h
    · have h := Nat.lt_floor_add_one (τ / t₁)
      rw [div_lt_iff₀ ht₁] at h
      linarith
  have hbound : ∀ τ, 0 ≤ τ → ‖δ τ‖ ≤ R₀ + |C₀| + ρ + min ρ ζ := fun τ hτ => by
    obtain ⟨k, hk1, hk2⟩ := hfloor τ hτ
    obtain ⟨s', hs'⟩ := block_restart hK' hGK hF1 hF2 hσ0 ha hatt hδ (hwind k) hk1
    have hk0 : (0 : ℝ) ≤ k * t₁ := by positivity
    have hzk : ‖(δ (k * t₁)).snd‖ ≤ ζ := (hzle _ hk0).trans (min_le_right _ _)
    have e1 : C₀ * Real.exp (-(r * (τ - k * t₁))) ≤ |C₀| := by
      have hle : Real.exp (-(r * (τ - k * t₁))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      calc C₀ * Real.exp (-(r * (τ - k * t₁))) ≤ |C₀| * Real.exp (-(r * (τ - k * t₁))) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
        _ ≤ |C₀| * 1 := mul_le_mul_of_nonneg_left hle (abs_nonneg _)
        _ = |C₀| := mul_one _
    have e2 : a * ‖(δ (k * t₁)).snd‖ / K' * Real.exp (K' * (τ - k * t₁)) ≤ ρ / 2 := by
      refine le_trans ?_ h2
      exact mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hzk ha) hK'.le)
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hK'.le))
        (Real.exp_pos _).le (by positivity)
    have hx : ‖(δ τ).fst‖ ≤ R₀ + |C₀| + ρ / 2 := by
      linarith [norm_le_insert' (δ τ).fst (γ s'), hR₀ s']
    linarith [block_norm_le (δ τ), hzle τ hτ, min_le_left ρ ζ]
  have hzdec : ∀ τ, 0 ≤ τ → ‖(δ τ).snd‖ ≤ min ρ ζ * Real.exp (-(s₀ * τ)) := fun τ hτ => by
    have h := snd_decay hF2 hδ (s₀ := s₀) hτ fun τ' hτ' => hσR _ (hbound τ' hτ'.1)
    rw [sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right hz0 (Real.exp_pos _).le)
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = (K' + s₀ / 2) / (s₀ + K') := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one hKs]
    linarith
  have hθe : (s₀ + K') * θ = K' + s₀ / 2 := by
    rw [hθ]
    field_simp
  have h1θ : s₀ / 2 / (s₀ + K') = 1 - θ := by
    rw [hθ]
    field_simp
    ring
  obtain ⟨k, hk1, hk2⟩ := hfloor (θ * t) (by positivity)
  have hk0 : (0 : ℝ) ≤ k * t₁ := by positivity
  have hkt : (k : ℝ) * t₁ ≤ t := hk1.trans (by nlinarith)
  obtain ⟨s', hs'⟩ := block_restart hK' hGK hF1 hF2 hσ0 ha hatt hδ (hwind k) hkt
  refine ⟨s', (hdiff t s').trans ?_⟩
  have hr'1 : min (r * (s₀ / 2 / (s₀ + K'))) (s₀ / 2) ≤ r * (1 - θ) := by
    rw [← h1θ]
    exact min_le_left _ _
  have hr'2 : min (r * (s₀ / 2 / (s₀ + K'))) (s₀ / 2) ≤ s₀ / 2 := min_le_right _ _
  set r' := min (r * (s₀ / 2 / (s₀ + K'))) (s₀ / 2)
  have T1 : C₀ * Real.exp (-(r * (t - k * t₁))) ≤ |C₀| * Real.exp (-(r' * t)) := by
    refine (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _))
    have ha1 : r' * t ≤ r * (1 - θ) * t := mul_le_mul_of_nonneg_right hr'1 ht
    have ha2 : r * ((1 - θ) * t) ≤ r * (t - k * t₁) :=
      mul_le_mul_of_nonneg_left (by linarith) hr.le
    linarith
  have T2 : a * ‖(δ (k * t₁)).snd‖ / K' * Real.exp (K' * (t - k * t₁)) ≤
      a * min ρ ζ / K' * Real.exp ((s₀ + K') * t₁) * Real.exp (-(r' * t)) := by
    have hz := hzdec _ hk0
    have hexp : -(s₀ * (k * t₁)) + K' * (t - k * t₁) ≤ (s₀ + K') * t₁ + -(r' * t) := by
      have e3 : (s₀ + K') * (θ * t) = (K' + s₀ / 2) * t := by rw [← mul_assoc, hθe]
      nlinarith [mul_lt_mul_of_pos_left hk2 hKs, mul_le_mul_of_nonneg_right hr'2 ht]
    calc a * ‖(δ (k * t₁)).snd‖ / K' * Real.exp (K' * (t - k * t₁))
        ≤ a * (min ρ ζ * Real.exp (-(s₀ * (k * t₁)))) / K' * Real.exp (K' * (t - k * t₁)) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hz ha) hK'.le) (Real.exp_pos _).le
      _ = a * min ρ ζ / K' * Real.exp (-(s₀ * (k * t₁)) + K' * (t - k * t₁)) := by
          rw [Real.exp_add]
          ring
      _ ≤ a * min ρ ζ / K' * Real.exp ((s₀ + K') * t₁ + -(r' * t)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
      _ = a * min ρ ζ / K' * Real.exp ((s₀ + K') * t₁) * Real.exp (-(r' * t)) := by
          rw [Real.exp_add]
          ring
  have T3 : ‖(δ t).snd‖ ≤ min ρ ζ * Real.exp (-(r' * t)) :=
    (hzdec t ht).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
      hρ'0.le)
  calc ‖(δ t).fst - γ s'‖ + ‖(δ t).snd‖
      ≤ |C₀| * Real.exp (-(r' * t)) +
          a * min ρ ζ / K' * Real.exp ((s₀ + K') * t₁) * Real.exp (-(r' * t)) +
          min ρ ζ * Real.exp (-(r' * t)) := by linarith
    _ = (|C₀| + a * min ρ ζ / K' * Real.exp ((s₀ + K') * t₁) + min ρ ζ) *
          Real.exp (-(r' * t)) := by ring

end Block

end Clipping
