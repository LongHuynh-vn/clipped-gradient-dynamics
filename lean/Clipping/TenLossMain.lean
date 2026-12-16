module

public import Clipping.TenLossNear

@[expose] public section
noncomputable section
namespace Clipping
open Matrix WithLp Set Filter
open scoped Topology NNReal RealInnerProductSpace

/-- A periodic solution in the annulus of a field equal to k (F_η + R) on the saturated ball
(k > 0, R as in `shift_boundary`) stays strictly inside the annulus: its length lies in [m, M]
with η/5 < m and M < η. -/
theorem shift_interior {η ε k T : ℝ} {κ : ℝ → ℝ} {R G : Coord → Coord} (hη : 0 < η)
    (hc : η ≤ cap) (hκ : smallShift κ) (hε : ε ≤ 1) (hk : 0 < k)
    (hR0 : ∀ x, x 2 = 0 → length3 x ≤ η → R x 2 = 0)
    (hR1 : ∀ x ∈ planarAnnulus η, R x = -(η ^ 2 * κ (Real.log (length3 x / η))) • x)
    (hR2 : ∀ x y, length3 x ≤ η → length3 y ≤ η → length3 (R x - R y) ≤ ε * length3 (x - y))
    (hG : ∀ x, length3 x ≤ η → G x = k • (unitField η x + R x)) (hT : 0 < T)
    {γ : ℝ → Coord} (hγ : ∀ t, HasDerivAt γ (G (γ t)) t) (hp : Function.Periodic γ T)
    (hA : ∀ t, γ t ∈ planarAnnulus η) :
    ∃ m M : ℝ, η / 5 < m ∧ M < η ∧ ∀ t, m ≤ length3 (γ t) ∧ length3 (γ t) ≤ M := by
  set f : ℝ → ℝ := fun t => γ t ⬝ᵥ γ t with hfdef
  have hi : ∀ t (j : Fin 3), HasDerivAt (fun s => γ s j) (G (γ t) j) t := fun t j =>
    hasDerivAt_pi.1 (hγ t) j
  have hfd : ∀ t, HasDerivAt f (2 * (γ t ⬝ᵥ G (γ t))) t := by
    intro t
    have h := ((hi t 0).mul (hi t 0)).add (((hi t 1).mul (hi t 1)).add ((hi t 2).mul (hi t 2)))
    convert h using 1
    · funext s
      simp [hfdef, dotProduct, Fin.sum_univ_three, add_assoc]
    · simp [dotProduct, Fin.sum_univ_three]
      ring
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hfd t).continuousAt
  have hpf : Function.Periodic f T := fun t => by simp only [hfdef, hp t]
  have hglob : ∀ t₁ ∈ Icc 0 T, ∀ t, (∀ s ∈ Icc 0 T, f s ≤ f t₁) → f t ≤ f t₁ := by
    intro t₁ _ t h
    obtain ⟨y, hy, hfy⟩ := hpf.exists_mem_Ico₀ hT t
    rw [hfy]
    exact h y (Ico_subset_Icc_self hy)
  have hglob' : ∀ t₁ ∈ Icc 0 T, ∀ t, (∀ s ∈ Icc 0 T, f t₁ ≤ f s) → f t₁ ≤ f t := by
    intro t₁ _ t h
    obtain ⟨y, hy, hfy⟩ := hpf.exists_mem_Ico₀ hT t
    rw [hfy]
    exact h y (Ico_subset_Icc_self hy)
  have hsq : ∀ t, f t = length3 (γ t) ^ 2 := fun t => (length3_sq (γ t)).symm
  have hdotG : ∀ t, γ t ⬝ᵥ G (γ t) = k * (γ t ⬝ᵥ (unitField η (γ t) + R (γ t))) := fun t => by
    rw [hG _ (hA t).2.2, dotProduct_smul, smul_eq_mul]
  have hpl : ∀ t, planarPart (γ t) = γ t := fun t => by
    rw [planar_eq_sub, (hA t).1, zero_smul, sub_zero]
  obtain ⟨t₁, ht₁, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le) hfc.continuousOn
  obtain ⟨t₂, ht₂, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT.le) hfc.continuousOn
  have hmax' : IsMaxOn f univ t₁ := fun t _ => hglob t₁ ht₁ t (fun s hs => hmax hs)
  have hmin' : IsMinOn f univ t₂ := fun t _ => hglob' t₂ ht₂ t (fun s hs => hmin hs)
  have hz1 := (hmax'.isLocalMax univ_mem).hasDerivAt_eq_zero (hfd t₁)
  have hz2 := (hmin'.isLocalMin univ_mem).hasDerivAt_eq_zero (hfd t₂)
  obtain ⟨hout, -, -⟩ := shift_boundary hη hc hκ hε hR0 hR1 hR2 (planar_near hη.le (hA t₁))
  obtain ⟨-, hin, -⟩ := shift_boundary hη hc hκ hε hR0 hR1 hR2 (planar_near hη.le (hA t₂))
  rw [hpl] at hin
  refine ⟨length3 (γ t₂), length3 (γ t₁), ?_, ?_, fun t => ⟨?_, ?_⟩⟩
  · rcases (hA t₂).2.1.lt_or_eq with h | h
    · exact h
    · have := hin h.symm
      rw [hdotG] at hz2
      nlinarith
  · rcases (hA t₁).2.2.lt_or_eq with h | h
    · exact h
    · have := hout h
      rw [hdotG] at hz1
      nlinarith
  · have h : f t₂ ≤ f t := hmin' (mem_univ t)
    rw [hsq, hsq] at h
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h
  · have h : f t ≤ f t₁ := hmax' (mem_univ t)
    rw [hsq, hsq] at h
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

/-- The balancing matrix B_bal = 5λI - 4·(2c H̄) of the losses after cap scaling, where 2c H̄ is
the mean Hessian of the eight losses multiplied by 2c. -/
def tenBal (c η l : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := balance ((2 * c) • meanConj (H η)) l

/-- B_bal as a continuous linear map of the Euclidean space. -/
def tenB (c η l : ℝ) : V ℝ →L[ℝ] V ℝ := toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (tenBal c η l)

/-- The vertical unit vector e₃ of the Euclidean space. -/
def tenAxis : V ℝ := EuclideanSpace.single 2 1

/-- The eigenvalue β = 5λ - 4c(a² - η²) of B_bal on the plane x₃ = 0. -/
def tenBeta (c η l : ℝ) : ℝ := 5 * l - 4 * c * (a ^ 2 - η ^ 2)

/-- The radial shift of the ten-loss field in the coordinate ℓ = log(‖x‖/η):
κ_M(ℓ) = β / (4 η² √(M² + β² η² e^{2ℓ})). -/
def tenShift (c η l M : ℝ) (ℓ : ℝ) : ℝ :=
  tenBeta c η l / (4 * η ^ 2 * √(M ^ 2 + (tenBeta c η l * (η * Real.exp ℓ)) ^ 2))

/-- The perturbation R_M = -(1/(8c)) · (pair field) of the ten-loss field relative to
(8/10) c F_η. -/
def tenPert (c η l M : ℝ) (x : Coord) : Coord :=
  -(1 / (8 * c)) • (pairField c (tenB c η l) tenAxis M (toLp 2 x)).ofLp

/-- Step 1: on the plane x₃ = 0, B_bal acts as the scalar β, since the mean Hessian is isotropic
on the plane. -/
theorem tenBal_plane (c η l : ℝ) (x : Coord) (hx : x 2 = 0) :
    tenBal c η l *ᵥ x = tenBeta c η l • x := by
  unfold tenBal tenBeta
  rw [mean_hessian]
  funext i
  fin_cases i <;>
    simp [balance, mulVec, dotProduct, Fin.sum_univ_three, Matrix.diagonal, hx,
      Matrix.one_apply, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff] <;>
    ring

/-- Step 1: on the plane the pair of added losses contributes the radial term
2cβ / √(M² + β² ‖x‖²) · x. -/
theorem tenPair_plane {c η l M : ℝ} (hM : c ≤ M) (x : Coord) (hx : x 2 = 0) :
    (pairField c (tenB c η l) tenAxis M (toLp 2 x)).ofLp =
      (2 * c * tenBeta c η l / √(M ^ 2 + tenBeta c η l ^ 2 * length3 x ^ 2)) • x := by
  have h := tenloss_plane hM η l x hx
  have hb := tenBal_plane c η l x hx
  unfold tenBal at hb
  unfold tenB tenBal tenAxis
  rw [h, hb, length3_smul, ofLp_smul, ofLp_toLp, smul_smul, mul_pow, sq_abs]
  congr 1
  ring

/-- On the annulus the perturbation is the radial shift: R_M(x) = -η² κ_M(log(‖x‖/η)) x. -/
theorem tenPert_radial {c η l M : ℝ} (hη : 0 < η) (hc0 : 0 < c) (hM : c ≤ M) {x : Coord}
    (hx : x ∈ planarAnnulus η) :
    tenPert c η l M x = -(η ^ 2 * tenShift c η l M (Real.log (length3 x / η))) • x := by
  have hr : 0 < length3 x := lt_of_lt_of_le (by positivity) hx.2.1
  have hM0 : 0 < M := lt_of_lt_of_le hc0 hM
  rw [tenPert, tenPair_plane hM x hx.1, smul_smul, tenShift, Real.exp_log (by positivity),
    show η * (length3 x / η) = length3 x by field_simp, mul_pow]
  have hs : 0 < √(M ^ 2 + tenBeta c η l ^ 2 * length3 x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  congr 1
  field_simp
  ring

/-- On the plane the perturbation has zero vertical component. -/
theorem tenPert_vert {c η l M : ℝ} (hM : c ≤ M) (x : Coord) (hx : x 2 = 0) :
    tenPert c η l M x 2 = 0 := by
  rw [tenPert, tenPair_plane hM x hx]
  simp [hx]

/-- The perturbation is Lipschitz on the saturated ball with the small constant
‖B_bal‖ / (4 (M - ‖B_bal‖ η)), from the derivative bound of the pair. -/
theorem tenPert_lipschitz {c η l M : ℝ} (hc0 : 0 < c) (hM : c + ‖tenB c η l‖ * η < M)
    {x y : Coord} (hx : length3 x ≤ η) (hy : length3 y ≤ η) :
    length3 (tenPert c η l M x - tenPert c η l M y) ≤
      ‖tenB c η l‖ / (4 * (M - ‖tenB c η l‖ * η)) * length3 (x - y) := by
  have he : ‖tenAxis‖ = 1 := by simp [tenAxis]
  have hball : ∀ v ∈ Metric.closedBall (0 : V ℝ) η, ‖tenB c η l v‖ ≤ ‖tenB c η l‖ * η :=
    fun v hv => ((tenB c η l).le_opNorm v).trans (mul_le_mul_of_nonneg_left
      (by rwa [Metric.mem_closedBall, dist_zero_right] at hv) (norm_nonneg _))
  have hxm : toLp 2 x ∈ Metric.closedBall (0 : V ℝ) η := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hx
  have hym : toLp 2 y ∈ Metric.closedBall (0 : V ℝ) η := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hy
  have hmv := (convex_closedBall (0 : V ℝ) η).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := pairField c (tenB c η l) tenAxis M) (f' := pairFieldDeriv c (tenB c η l) tenAxis M)
    (fun v hv => (pair_hasFDerivAt hc0 he (hball v hv) hM).hasFDerivWithinAt)
    (fun v hv => pair_deriv_norm_le hc0 he (hball v hv) hM) hym hxm
  have hlen : ∀ v : V ℝ, length3 v.ofLp = ‖v‖ := fun v => by
    rw [length3, toLp_ofLp]
  have hpos : 0 < M - ‖tenB c η l‖ * η := by linarith
  unfold tenPert
  rw [← smul_sub, length3_smul, ← ofLp_sub, hlen, abs_neg, abs_of_pos (by positivity)]
  rw [← toLp_sub] at hmv
  change _ ≤ _ * length3 (x - y) at hmv
  calc 1 / (8 * c) * ‖pairField c (tenB c η l) tenAxis M (toLp 2 x) -
        pairField c (tenB c η l) tenAxis M (toLp 2 y)‖
      ≤ 1 / (8 * c) * (2 * c * ‖tenB c η l‖ / (M - ‖tenB c η l‖ * η) * length3 (x - y)) :=
        mul_le_mul_of_nonneg_left hmv (by positivity)
    _ = ‖tenB c η l‖ / (4 * (M - ‖tenB c η l‖ * η)) * length3 (x - y) := by
        field_simp
        ring

/-- Derivative of the radial shift κ_M in ℓ: κ_M' = -κ_M · β²η²e^{2ℓ} / (M² + β²η²e^{2ℓ}). -/
theorem tenShift_deriv {β η M ℓ : ℝ} (hη : 0 < η) (hM : 0 < M) :
    HasDerivAt (fun ℓ => β / (4 * η ^ 2 * √(M ^ 2 + (β * (η * Real.exp ℓ)) ^ 2)))
      (-(β / (4 * η ^ 2 * √(M ^ 2 + (β * (η * Real.exp ℓ)) ^ 2))) *
        ((β * (η * Real.exp ℓ)) ^ 2 / (M ^ 2 + (β * (η * Real.exp ℓ)) ^ 2))) ℓ := by
  have hu0 : 0 < M ^ 2 + (β * (η * Real.exp ℓ)) ^ 2 := by positivity
  have hwd : HasDerivAt (fun ℓ => β * (η * Real.exp ℓ)) (β * (η * Real.exp ℓ)) ℓ :=
    ((Real.hasDerivAt_exp ℓ).const_mul η).const_mul β
  have hud := ((hwd.pow 2).const_add (M ^ 2)).sqrt hu0.ne'
  have hdd := hud.const_mul (4 * η ^ 2)
  have hs0 : 0 < √(M ^ 2 + (β * (η * Real.exp ℓ)) ^ 2) := Real.sqrt_pos.mpr hu0
  have hκd := (hasDerivAt_const ℓ β).div hdd (mul_pos (by positivity) hs0).ne'
  refine hκd.congr_deriv ?_
  have hSS : √(M ^ 2 + (β * (η * Real.exp ℓ)) ^ 2) * √(M ^ 2 + (β * (η * Real.exp ℓ)) ^ 2) =
      M ^ 2 + (β * (η * Real.exp ℓ)) ^ 2 := Real.mul_self_sqrt hu0.le
  generalize √(M ^ 2 + (β * (η * Real.exp ℓ)) ^ 2) = S at hs0 hSS ⊢
  generalize β * (η * Real.exp ℓ) = w at hSS ⊢
  rw [← hSS]
  field_simp
  ring

/-- For M ≥ 25 |β| / η² + 1 the radial shift is small on the strip in the sense of `smallShift`:
|κ_M| ≤ |β| / (4 η² M) ≤ 1/100 and |κ_M'| ≤ |κ_M|. -/
theorem tenShift_small {c η l M : ℝ} (hη : 0 < η) (hM : 25 * |tenBeta c η l| / η ^ 2 + 1 ≤ M) :
    smallShift (tenShift c η l M) := by
  intro ℓ _
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hd := tenShift_deriv (β := tenBeta c η l) (ℓ := ℓ) hη hM0
  have hu0 : 0 < M ^ 2 + (tenBeta c η l * (η * Real.exp ℓ)) ^ 2 := by positivity
  have hsq : M ≤ √(M ^ 2 + (tenBeta c η l * (η * Real.exp ℓ)) ^ 2) :=
    calc M = √(M ^ 2) := (Real.sqrt_sq hM0.le).symm
      _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hden : 0 < 4 * η ^ 2 * √(M ^ 2 + (tenBeta c η l * (η * Real.exp ℓ)) ^ 2) :=
    mul_pos (by positivity) (Real.sqrt_pos.mpr hu0)
  have hk : |tenBeta c η l / (4 * η ^ 2 * √(M ^ 2 + (tenBeta c η l * (η * Real.exp ℓ)) ^ 2))| ≤
      1 / 100 := by
    rw [abs_div, abs_of_pos hden, div_le_iff₀ hden]
    have h1 : 25 * |tenBeta c η l| / η ^ 2 ≤ M := by linarith
    rw [div_le_iff₀ (by positivity)] at h1
    nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg η)]
  have hq0 : 0 ≤ (tenBeta c η l * (η * Real.exp ℓ)) ^ 2 /
      (M ^ 2 + (tenBeta c η l * (η * Real.exp ℓ)) ^ 2) := by positivity
  have hq1 : (tenBeta c η l * (η * Real.exp ℓ)) ^ 2 /
      (M ^ 2 + (tenBeta c η l * (η * Real.exp ℓ)) ^ 2) ≤ 1 :=
    (div_le_one hu0).mpr (le_add_of_nonneg_left (sq_nonneg M))
  refine ⟨_, hd, hk, ?_⟩
  rw [abs_mul, abs_neg, abs_of_nonneg hq0]
  calc _ ≤ |tenBeta c η l / (4 * η ^ 2 * √(M ^ 2 + (tenBeta c η l * (η * Real.exp ℓ)) ^ 2))| *
        1 := mul_le_mul_of_nonneg_left hq1 (abs_nonneg _)
    _ ≤ 1 / 100 := by rw [mul_one]; exact hk

/-- On the saturated ball the ten-loss field is (8/10) c (F_η + R_M). -/
theorem tenloss_decomp {c η l M : ℝ} (hc0 : 0 < c) (hη : 0 ≤ η) (hc : η ≤ cap) (x : Coord)
    (hx : length3 x ≤ η) :
    tenField c η (tenB c η l) tenAxis M x = (8 / 10 * c) • (unitField η x + tenPert c η l M x) := by
  rw [tenloss_unit hc0 hη hc _ _ _ x hx, tenPert, smul_add, smul_smul,
    show 8 / 10 * c * -(1 / (8 * c)) = -(1 / 10) by field_simp, neg_smul,
    ← sub_eq_add_neg]

/-- The ten-loss field is globally Lipschitz, for any continuous linear B, vector e and M. -/
theorem tenloss_lipschitz {c : ℝ} (hc : 0 < c) (η : ℝ) (B : V ℝ →L[ℝ] V ℝ) (e : V ℝ) (M : ℝ) :
    ∃ K, LipschitzWith K (tenField c η B e M) := by
  obtain ⟨K₁, hK₁⟩ := (flow_eight_lipschitz (c := 1 / 2) (by norm_num) η).1
  obtain ⟨L, hL1, hL2⟩ : ∃ L : V ℝ ≃L[ℝ] Coord, ⇑L = ofLp ∧ ⇑L.symm = toLp 2 :=
    ⟨PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ), rfl, rfl⟩
  obtain ⟨KP, hP⟩ : ∃ KP, LipschitzWith KP (pairField c B e M) :=
    ⟨_, ((clip_lipschitz hc).comp (B.lipschitzWith.add (LipschitzWith.const (M • e)))).add
      ((clip_lipschitz hc).comp (B.lipschitzWith.sub (LipschitzWith.const (M • e))))⟩
  have hPL := (L : V ℝ →L[ℝ] Coord).lipschitzWith.comp
    (hP.comp (L.symm : Coord →L[ℝ] V ℝ).lipschitzWith)
  have he : tenField c η B e M = fun x => (8 / 10 : ℝ) • ((2 * c) • clippedField (1 / 2) η x) -
      (1 / 10 : ℝ) • ((L : V ℝ →L[ℝ] Coord) ∘ (pairField c B e M ∘
        (L.symm : Coord →L[ℝ] V ℝ))) x := by
    funext x
    rw [tenloss_mean hc]
    simp [hL1, hL2]
  rw [he]
  exact ⟨_, ((lipschitzWith_smul (8 / 10 : ℝ)).comp ((lipschitzWith_smul (2 * c)).comp hK₁)).sub
    ((lipschitzWith_smul (1 / 10 : ℝ)).comp hPL)⟩

/-- Global existence and uniqueness for the ten-loss flow x' = tenField(x). -/
theorem tenloss_flow {c : ℝ} (hc : 0 < c) (η : ℝ) (B : V ℝ →L[ℝ] V ℝ) (e : V ℝ) (M : ℝ)
    (x₀ : Coord) :
    ∃! δ : ℝ → Coord, δ 0 = x₀ ∧ ∀ t, HasDerivAt δ (tenField c η B e M (δ t)) t := by
  obtain ⟨K, hK⟩ := tenloss_lipschitz hc η B e M
  exact ode_lipschitz_existsUnique hK x₀

/-- Where ‖x‖ < η and M > c + ‖B‖ η, the ten-loss field is C^n for every n: there it is
(8/10) c F_η minus a tenth of the saturated pair. -/
theorem tenloss_contDiffAt {n : WithTop ℕ∞} {c η M : ℝ} (hc0 : 0 < c) (hη : 0 ≤ η)
    (hc : η ≤ cap) (B : V ℝ →L[ℝ] V ℝ) {e : V ℝ} (he : ‖e‖ = 1) (hM : c + ‖B‖ * η < M)
    {x : Coord} (hx : length3 x < η) : ContDiffAt ℝ n (tenField c η B e M) x := by
  obtain ⟨L, hL1, hL2⟩ : ∃ L : V ℝ ≃L[ℝ] Coord, ⇑L = ofLp ∧ ⇑L.symm = toLp 2 :=
    ⟨PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ), rfl, rfl⟩
  have hsat : ∀ p, length3 (sampleGrad η p x) ≠ 0 := fun p =>
    (lt_trans (by norm_num) (all_saturated hη hc x hx.le p)).ne'
  have hBx : ‖B (L.symm x)‖ ≤ ‖B‖ * η := by
    refine (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [hL2]
    exact hx.le
  have hP : (fun y : Coord => (pairField c B e M (toLp 2 y)).ofLp) =
      L ∘ (pairField c B e M ∘ L.symm) := by
    rw [hL1, hL2]
    rfl
  have hp : ContDiffAt ℝ n (fun y : Coord => (pairField c B e M (toLp 2 y)).ofLp) x := by
    rw [hP]
    exact L.contDiff.contDiffAt.comp x
      ((pair_contDiffAt hc0 he hBx hM).comp x L.symm.contDiff.contDiffAt)
  have hsum := ((unit_contDiffAt (n := n) hsat).const_smul (8 / 10 * c)).sub
    (hp.const_smul (1 / 10 : ℝ))
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt length3_continuous continuous_const).mem_nhds hx] with y hy
  exact tenloss_unit hc0 hη hc B e M y hy.le

/-- Vertical variational equation for a perturbed field: let G equal k (F_η + R) on the saturated
ball (k > 0, R as in `shift_vertical_sign`) and let γ be a continuous curve in the plane x₃ = 0
with ‖γ t‖ < η, at whose points G is C¹. Then DG(γ t) maps the plane into itself, the vertical
entry μ(t) = (DG(γ t) e₃)₃ is continuous in t and at most -3k, and the vertical component of every
solution of the variational equation v' = DG(γ t) v is v₃(t) = v₃(0) exp(∫₀ᵗ μ). -/
theorem shift_vertical_variational {η ε k : ℝ} {R G : Coord → Coord} (hη : 0 < η)
    (hc : η ≤ cap) (hε : ε ≤ 1) (hk : 0 < k) (hR0 : ∀ x, x 2 = 0 → length3 x ≤ η → R x 2 = 0)
    (hR2 : ∀ x y, length3 x ≤ η → length3 y ≤ η → length3 (R x - R y) ≤ ε * length3 (x - y))
    (hG : ∀ x, length3 x ≤ η → G x = k • (unitField η x + R x)) {γ : ℝ → Coord}
    (hγc : Continuous γ) (hγ2 : ∀ t, γ t 2 = 0) (hin : ∀ t, length3 (γ t) < η)
    (hd : ∀ t, ContDiffAt ℝ 1 G (γ t)) :
    Continuous (fun t => fderiv ℝ G (γ t) verticalDir 2) ∧
    (∀ t, (∀ v : Coord, v 2 = 0 → fderiv ℝ G (γ t) v 2 = 0) ∧
      fderiv ℝ G (γ t) verticalDir 2 ≤ -(3 * k)) ∧
    ∀ v : ℝ → Coord, (∀ t, HasDerivAt v (fderiv ℝ G (γ t) (v t)) t) →
      ∀ t, v t 2 = v 0 2 * Real.exp (∫ s in (0)..t, fderiv ℝ G (γ s) verticalDir 2) := by
  have hline : ∀ x v : Coord, ContDiffAt ℝ 1 G x →
      HasDerivAt (fun s : ℝ => G (x + s • v) 2) (fderiv ℝ G x v 2) 0 := by
    intro x v hx
    have hD : HasFDerivAt G (fderiv ℝ G x) x := (hx.differentiableAt one_ne_zero).hasFDerivAt
    have hl : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    exact hasDerivAt_pi.1 (hD.comp_hasDerivAt_of_eq 0 hl (by simp)) 2
  have hnear : ∀ x v : Coord, length3 x < η → ∀ᶠ s in 𝓝 (0 : ℝ), length3 (x + s • v) < η := by
    intro x v hx
    have hcont : Continuous fun s : ℝ => length3 (x + s • v) :=
      length3_continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
    exact hcont.continuousAt.eventually_lt continuousAt_const (by simpa using hx)
  have hzero : ∀ y : Coord, y 2 = 0 → length3 y ≤ η → G y 2 = 0 := by
    intro y hy2 hy
    have hF2 : unitField η y 2 = 0 := horizontal_field _ η _ hy2
    rw [hG y hy, Pi.smul_apply, Pi.add_apply, hF2, hR0 y hy2 hy, add_zero, smul_zero]
  have hblock : ∀ t, (∀ v : Coord, v 2 = 0 → fderiv ℝ G (γ t) v 2 = 0) ∧
      fderiv ℝ G (γ t) verticalDir 2 ≤ -(3 * k) := by
    intro t
    refine ⟨fun v hv => ?_, ?_⟩
    · have h0 : (fun s : ℝ => G (γ t + s • v) 2) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
        filter_upwards [hnear (γ t) v (hin t)] with s hs
        exact hzero _ (by simp [hγ2 t, hv]) hs.le
      exact (hline _ v (hd t)).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h0)
    · have hsl := (hline _ verticalDir (hd t)).tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)
      refine le_of_tendsto hsl ?_
      filter_upwards [nhdsWithin_le_nhds (hnear (γ t) verticalDir (hin t)), self_mem_nhdsWithin]
        with s hs hpos
      have hs0 : (0 : ℝ) < s := hpos
      have hs2 : (γ t + s • verticalDir) 2 = s := by simp [hγ2 t, verticalDir]
      have h0 : G (γ t) 2 = 0 := hzero _ (hγ2 t) (hin t).le
      have hsign := shift_vertical_sign hη.le hc hε hR0 hR2 hs.le
      rw [hs2] at hsign
      have hΦ : (unitField η (γ t + s • verticalDir) + R (γ t + s • verticalDir)) 2 ≤ -3 * s := by
        nlinarith
      simp only [slope_def_field, zero_smul, add_zero, h0, sub_zero]
      rw [div_le_iff₀ hs0, hG _ hs.le, Pi.smul_apply, smul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_left hΦ hk.le]
  have hcont : Continuous (fun t => fderiv ℝ G (γ t) verticalDir 2) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have h1 : ContinuousAt (fderiv ℝ G) (γ t) :=
      ((hd t).fderiv_right (m := 0) (by norm_num)).continuousAt
    have h2 : ContinuousAt (fun s => fderiv ℝ G (γ s)) t := h1.comp hγc.continuousAt
    exact (continuous_apply 2).continuousAt.comp (h2.clm_apply continuousAt_const)
  refine ⟨hcont, hblock, fun v hv => ?_⟩
  have hw : ∀ t, HasDerivAt (fun s => v s 2) (fderiv ℝ G (γ t) verticalDir 2 * v t 2) t := by
    intro t
    have h := hasDerivAt_pi.1 (hv t) 2
    convert h using 1
    have hsplit := planar_split (v t)
    have hlin : fderiv ℝ G (γ t) (v t) = fderiv ℝ G (γ t) (planarPart (v t)) +
        v t 2 • fderiv ℝ G (γ t) verticalDir := by
      conv_lhs => rw [← hsplit]
      rw [map_add, map_smul]
    have hp0 : fderiv ℝ G (γ t) (planarPart (v t)) 2 = 0 :=
      (hblock t).1 (planarPart (v t)) (by simp [planarPart])
    rw [hlin, Pi.add_apply, hp0, Pi.smul_apply, smul_eq_mul]
    ring
  set Λ : ℝ → ℝ := fun t => ∫ s in (0)..t, fderiv ℝ G (γ s) verticalDir 2 with hΛ
  have hΛd : ∀ t, HasDerivAt Λ (fderiv ℝ G (γ t) verticalDir 2) t := fun t =>
    (hcont.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hφ : ∀ t, HasDerivAt (fun s => v s 2 * Real.exp (-Λ s)) 0 t := by
    intro t
    have h := (hw t).mul ((hΛd t).neg.exp)
    convert h using 1
    ring
  have hconst := is_const_of_deriv_eq_zero (fun t => (hφ t).differentiableAt)
    (fun t => (hφ t).deriv)
  intro t
  have h := hconst t 0
  simp only [hΛ, intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one] at h
  rw [← h, mul_assoc, ← Real.exp_add]
  simp

/-- A continuous vertical entry μ ≤ -3k (k > 0) gives a vertical multiplier exp(∫₀ᵀ μ) in
(0, exp(-3 k T)] ⊂ (0, 1) for every T > 0. -/
theorem shift_vertical_multiplier {k T : ℝ} {μ : ℝ → ℝ} (hμ : Continuous μ)
    (hb : ∀ t, μ t ≤ -(3 * k)) (hk : 0 < k) (hT : 0 < T) :
    0 < Real.exp (∫ t in (0)..T, μ t) ∧
    Real.exp (∫ t in (0)..T, μ t) ≤ Real.exp (-(3 * k * T)) ∧ Real.exp (-(3 * k * T)) < 1 := by
  have h : ∫ t in (0)..T, μ t ≤ ∫ _ in (0)..T, -(3 * k) :=
    intervalIntegral.integral_mono_on hT.le (hμ.intervalIntegrable 0 T) intervalIntegrable_const
      fun t _ => hb t
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  have h3 : 0 < 3 * k * T := by positivity
  refine ⟨Real.exp_pos _, Real.exp_le_exp.mpr (by nlinarith), Real.exp_lt_one_iff.mpr ?_⟩
  linarith

/-- The ten-loss field of Theorem 1(3) after cap scaling: cap c, the eight seed losses multiplied
by 2c, and the pair ½ xᵀ B_bal x ± M x₃, all with weight 1/10. -/
def tenFlow (c η l M : ℝ) : Coord → Coord := tenField c η (tenB c η l) tenAxis M

/-- An explicit threshold for M: above it the radial shift is small, the pair is saturated on the
saturated ball, and the perturbation is 1-Lipschitz there. -/
def tenThreshold (c η l : ℝ) : ℝ :=
  max (25 * |tenBeta c η l| / η ^ 2 + 1) (c + ‖tenB c η l‖ * (η + 1) + 1)

/-- For M above the threshold all hypotheses of the perturbed analysis hold for the ten-loss field,
with k = (8/10) c, R = R_M, κ = κ_M and ε = ‖B_bal‖ / (4 (M - ‖B_bal‖ η)) ≤ 1, and the field is
globally Lipschitz. -/
theorem tenloss_setup {c η l M : ℝ} (hc0 : 0 < c) (hη : 0 < η) (hc : η ≤ cap)
    (hM : tenThreshold c η l ≤ M) :
    smallShift (tenShift c η l M) ∧ c + ‖tenB c η l‖ * η < M ∧
    ‖tenB c η l‖ / (4 * (M - ‖tenB c η l‖ * η)) ≤ 1 ∧
    (∀ x, x 2 = 0 → length3 x ≤ η → tenPert c η l M x 2 = 0) ∧
    (∀ x ∈ planarAnnulus η,
      tenPert c η l M x = -(η ^ 2 * tenShift c η l M (Real.log (length3 x / η))) • x) ∧
    (∀ x y, length3 x ≤ η → length3 y ≤ η →
      length3 (tenPert c η l M x - tenPert c η l M y) ≤
        ‖tenB c η l‖ / (4 * (M - ‖tenB c η l‖ * η)) * length3 (x - y)) ∧
    (∀ x, length3 x ≤ η →
      tenFlow c η l M x = (8 / 10 * c) • (unitField η x + tenPert c η l M x)) ∧
    ∃ K, LipschitzWith K (tenFlow c η l M) := by
  have h1 : 25 * |tenBeta c η l| / η ^ 2 + 1 ≤ M := (le_max_left _ _).trans hM
  have h2 : c + ‖tenB c η l‖ * (η + 1) + 1 ≤ M := (le_max_right _ _).trans hM
  have hB0 : 0 ≤ ‖tenB c η l‖ := norm_nonneg _
  have h3 : ‖tenB c η l‖ * (η + 1) = ‖tenB c η l‖ * η + ‖tenB c η l‖ := by ring
  have h4 : 0 ≤ ‖tenB c η l‖ * η := mul_nonneg hB0 hη.le
  have hρ : c + ‖tenB c η l‖ * η < M := by linarith
  have hcM : c ≤ M := by linarith
  have hpos : 0 < 4 * (M - ‖tenB c η l‖ * η) := by linarith
  refine ⟨tenShift_small hη h1, hρ, (div_le_one hpos).mpr (by linarith),
    fun x hx _ => tenPert_vert hcM x hx, fun x hx => tenPert_radial hη hc0 hcM hx,
    fun x y hx hy => tenPert_lipschitz hc0 hρ hx hy,
    fun x hx => tenloss_decomp hc0 hη.le hc x hx,
    tenloss_lipschitz hc0 η (tenB c η l) tenAxis M⟩

/-- Theorem 1(3), vertical part of the linearization along a periodic orbit of the ten-loss flow
in the annulus, for M above the threshold: DG(γ t) maps the plane x₃ = 0 into itself, its vertical
entry μ(t) = (DG(γ t) e₃)₃ is at most -3 (8/10) c, the vertical component of every solution of the
variational equation is v₃(0) exp(∫₀ᵗ μ), and the vertical multiplier exp(∫₀ᵀ μ) lies in
(0, exp(-3 (8/10) c T)] ⊂ (0, 1). -/
theorem tenloss_vertical {c η l M T : ℝ} (hc0 : 0 < c) (hη : 0 < η) (hc : η ≤ cap)
    (hM : tenThreshold c η l ≤ M) (hT : 0 < T) {γ : ℝ → Coord}
    (hγ : ∀ t, HasDerivAt γ (tenFlow c η l M (γ t)) t) (hp : Function.Periodic γ T)
    (hA : ∀ t, γ t ∈ planarAnnulus η) :
    (∀ t, (∀ v : Coord, v 2 = 0 → fderiv ℝ (tenFlow c η l M) (γ t) v 2 = 0) ∧
      fderiv ℝ (tenFlow c η l M) (γ t) verticalDir 2 ≤ -(3 * (8 / 10 * c))) ∧
    (∀ v : ℝ → Coord, (∀ t, HasDerivAt v (fderiv ℝ (tenFlow c η l M) (γ t) (v t)) t) →
      ∀ t, v t 2 =
        v 0 2 * Real.exp (∫ s in (0)..t, fderiv ℝ (tenFlow c η l M) (γ s) verticalDir 2)) ∧
    0 < Real.exp (∫ t in (0)..T, fderiv ℝ (tenFlow c η l M) (γ t) verticalDir 2) ∧
    Real.exp (∫ t in (0)..T, fderiv ℝ (tenFlow c η l M) (γ t) verticalDir 2) ≤
      Real.exp (-(3 * (8 / 10 * c) * T)) ∧
    Real.exp (-(3 * (8 / 10 * c) * T)) < 1 := by
  obtain ⟨hκ, hρM, hε, hR0, hR1, hR2, hG, -⟩ := tenloss_setup (l := l) hc0 hη hc hM
  have hk : (0 : ℝ) < 8 / 10 * c := by positivity
  have hγc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  obtain ⟨m, M', hm, hM', hmM⟩ := shift_interior hη hc hκ hε hk hR0 hR1 hR2 hG hT hγ hp hA
  have hin : ∀ t, length3 (γ t) < η := fun t => (hmM t).2.trans_lt hM'
  have he : ‖tenAxis‖ = 1 := by simp [tenAxis]
  obtain ⟨hcont, hblock, hsol⟩ := shift_vertical_variational hη hc hε hk hR0 hR2 hG hγc
    (fun t => (hA t).1) hin fun t => tenloss_contDiffAt hc0 hη.le hc (tenB c η l) he hρM (hin t)
  exact ⟨hblock, hsol, shift_vertical_multiplier hcont (fun t => (hblock t).2) hk hT⟩

/-- Theorem 1(3), persistence of the attracting orbit (direct route, not the paper's return-map
argument). Let c > 0, 0 < η ≤ cap, λ real and M ≥ `tenThreshold` c η λ. The ten-loss flow
x' = G(x) (cap c, the eight seed losses multiplied by 2c, the pair ½ xᵀ B_bal x ± M x₃,
B_bal = 5λI - 4·2c H̄) has a nonconstant periodic solution γ in the plane x₃ = 0 with minimal
period T, strictly inside the annulus η/5 ≤ ‖x‖ ≤ η. It passes through η e^{ℓ₀} p(0), where ℓ₀ is a
fixed point of the one-turn map of the shifted polar equation dℓ/dθ = η (P - κ_M) / Q, whose
derivative (the planar multiplier) lies in [exp(-100 π η), exp(-π η / 5)] ⊂ (0, 1); the vertical
multiplier exp(∫₀ᵀ (DG(γ t) e₃)₃ dt) lies in (0, exp(-3 (8/10) c T)] ⊂ (0, 1). Every solution
starting in the annulus comes within η log 5 exp(-η² (8/10) c t / 25) of the orbit, and every
periodic solution starting there runs along it. Every solution starting in the neighbourhood
{η/5 ≤ ‖x'‖, ‖x‖ ≤ η, |x₃| ≤ η³/1000} stays in it, satisfies |x₃(t)| ≤ |x₃(0)| exp(-3 (8/10) c t)
and comes within (η log 5 + 2 |x₃(0)|) exp(-η² (8/10) c t / 600) of the orbit; that neighbourhood
contains every point within some distance ρ > 0 of the orbit. -/
theorem tenloss_orbit {c η l M : ℝ} (hc0 : 0 < c) (hη : 0 < η) (hc : η ≤ cap)
    (hM : tenThreshold c η l ≤ M) :
    ∃ γ : ℝ → Coord, ∃ T > 0, (∀ t, HasDerivAt γ (tenFlow c η l M (γ t)) t) ∧
      Function.Periodic γ T ∧ (∀ t, γ t ∈ planarAnnulus η) ∧ (∀ t ∈ Ioo 0 T, γ t ≠ γ 0) ∧
      (∀ t, η / 5 < length3 (γ t) ∧ length3 (γ t) < η) ∧
      (∃ ℓ₀ ∈ Icc (-Real.log 5) 0, shiftTurn η (tenShift c η l M) ℓ₀ = ℓ₀ ∧
        γ 0 = (η * Real.exp ℓ₀) • polarDir 0 ∧
        ∃ μ, HasDerivWithinAt (shiftTurn η (tenShift c η l M)) μ (Icc (-Real.log 5) 0) ℓ₀ ∧
          Real.exp (-(100 * Real.pi * η)) ≤ μ ∧ μ ≤ Real.exp (-(Real.pi * η / 5)) ∧
          Real.exp (-(Real.pi * η / 5)) < 1) ∧
      0 < Real.exp (∫ t in (0)..T, fderiv ℝ (tenFlow c η l M) (γ t) verticalDir 2) ∧
      Real.exp (∫ t in (0)..T, fderiv ℝ (tenFlow c η l M) (γ t) verticalDir 2) ≤
        Real.exp (-(3 * (8 / 10 * c) * T)) ∧
      Real.exp (-(3 * (8 / 10 * c) * T)) < 1 ∧
      (∀ δ : ℝ → Coord, (∀ t, HasDerivAt δ (tenFlow c η l M (δ t)) t) →
        δ 0 ∈ planarAnnulus η →
        (∀ t, 0 ≤ t → ∃ s, length3 (δ t - γ s) ≤
          η * Real.log 5 * Real.exp (-(η ^ 2 * (8 / 10 * c) * t / 25))) ∧
        ∀ T' > 0, Function.Periodic δ T' → ∀ t, δ t ∈ range γ) ∧
      (∀ δ : ℝ → Coord, (∀ t, HasDerivAt δ (tenFlow c η l M (δ t)) t) →
        δ 0 ∈ nearAnnulus η → ∀ t, 0 ≤ t →
          δ t ∈ nearAnnulus η ∧ |δ t 2| ≤ |δ 0 2| * Real.exp (-(3 * (8 / 10 * c) * t)) ∧
          ∃ s, length3 (δ t - γ s) ≤
            (η * Real.log 5 + 2 * |δ 0 2|) * Real.exp (-(η ^ 2 * (8 / 10 * c) * t / 600))) ∧
      ∃ ρ > 0, ∀ x : Coord, (∃ s, length3 (x - γ s) ≤ ρ) → x ∈ nearAnnulus η := by
  obtain ⟨hκ, -, hε, hR0, hR1, hR2, hG, K, hGl⟩ := tenloss_setup (l := l) hc0 hη hc hM
  have hk : (0 : ℝ) < 8 / 10 * c := by positivity
  have hGA := shift_on_annulus hR1 hG
  obtain ⟨γs, T, hT, hd, hp, hA, hmin, ⟨ℓ₀, hℓ₀, hfix, hγ0⟩, hatt⟩ := shift_orbit hη hc hκ
  have hd' := flow_rescale hd (8 / 10 * c)
  set γ : ℝ → Coord := fun t => γs (8 / 10 * c * t) with hγdef
  have hγ : ∀ t, HasDerivAt γ (tenFlow c η l M (γ t)) t := fun t =>
    (hd' t).congr_deriv (hGA _ (hA _)).symm
  have hγA : ∀ t, γ t ∈ planarAnnulus η := fun t => hA _
  have hTk : 0 < T / (8 / 10 * c) := div_pos hT hk
  have hper : Function.Periodic γ (T / (8 / 10 * c)) := fun t => by
    simp only [hγdef, mul_add, mul_div_cancel₀ _ hk.ne', hp _]
  have hγc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  obtain ⟨m, M', hm, hM', hmM⟩ := shift_interior hη hc hκ hε hk hR0 hR1 hR2 hG hTk hγ hper hγA
  obtain ⟨-, -, hv1, hv2, hv3⟩ := tenloss_vertical hc0 hη hc hM hTk hγ hper hγA
  obtain ⟨hder, hlo, hhi⟩ := shift_multiplier hη hc hκ hℓ₀
  have hatt' : ∀ α : ℝ → Coord, (∀ t, HasDerivAt α (tenFlow c η l M (α t)) t) →
      α 0 ∈ planarAnnulus η → ∀ t, 0 ≤ t → ∃ s, length3 (α t - γ s) ≤
        η * Real.log 5 * Real.exp (-(η ^ 2 * (8 / 10 * c) * t / 25)) := by
    intro α hα h0 t ht
    obtain ⟨s, hs⟩ := hatt _ K _ hk hGl hGA α hα h0 t ht
    refine ⟨s / (8 / 10 * c), ?_⟩
    simp only [hγdef, mul_div_cancel₀ _ hk.ne']
    exact hs
  refine ⟨γ, T / (8 / 10 * c), hTk, hγ, hper, hγA, fun t ht => ?_,
    fun t => ⟨hm.trans_le (hmM t).1, (hmM t).2.trans_lt hM'⟩,
    ⟨ℓ₀, hℓ₀, hfix, ?_, _, hder, Real.exp_le_exp.mpr hlo, Real.exp_le_exp.mpr hhi,
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))⟩, hv1, hv2, hv3,
    fun δ hδ h0 => ⟨hatt' δ hδ h0, fun T' hT' hδp => ?_⟩, fun δ hδ h0 t ht => ?_, ?_⟩
  · have h2 := ht.2
    rw [lt_div_iff₀ hk] at h2
    show γs (8 / 10 * c * t) ≠ γs (8 / 10 * c * 0)
    rw [mul_zero]
    exact hmin _ ⟨mul_pos hk ht.1, by linarith⟩
  · show γs (8 / 10 * c * 0) = _
    rw [mul_zero]
    exact hγ0
  · have hb : ∀ t, 0 ≤ t → ∃ s, length3 (δ t - γ s) ≤
        η * Real.log 5 * Real.exp (-(η ^ 2 * (8 / 10 * c) / 25 * t)) := fun t ht => by
      obtain ⟨s, hs⟩ := hatt' δ hδ h0 t ht
      refine ⟨s, ?_⟩
      rw [show η ^ 2 * (8 / 10 * c) / 25 * t = η ^ 2 * (8 / 10 * c) * t / 25 by ring]
      exact hs
    exact attract_closed hTk hT' (by positivity) hγc hper hδp hb
  · have hN := shift_near_forward hη hc hκ hε hk hR0 hR1 hR2 hG hδ h0
    exact ⟨hN t ht,
      shift_near_vertical hη hc hε hk hR0 hR2 hG hδ (fun s hs => (hN s hs).2.1) t ht,
      shift_near_attract hη hc hκ hε hk hR0 hR1 hR2 hGl hG hatt' hδ h0 t ht⟩
  · have hρ : 0 < min (min (η - M') (m - η / 5)) (η ^ 3 / 1000) :=
      lt_min (lt_min (by linarith) (by linarith)) (by positivity)
    exact ⟨_, hρ, fun x ⟨s, hs⟩ => near_of_close (hγA s).1 (hmM s).1 (hmM s).2 hs⟩

end Clipping
