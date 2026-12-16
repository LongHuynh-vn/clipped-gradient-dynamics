module

public import Clipping.StokesArea
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section
noncomputable section
namespace Clipping
open scoped RealInnerProductSpace
open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two solution curves of a C¹ field that agree at one time agree at all times. -/
theorem orbit_unique {F : E → E} (hF : ContDiff ℝ 1 F) {α β : ℝ → E}
    (hα : ∀ t, HasDerivAt α (F (α t)) t) (hβ : ∀ t, HasDerivAt β (F (β t)) t) {t₀ : ℝ}
    (h0 : α t₀ = β t₀) (t : ℝ) : α t = β t := by
  have fwd (F : E → E) (hF : ContDiff ℝ 1 F) (α β : ℝ → E)
      (hα : ∀ t, HasDerivAt α (F (α t)) t) (hβ : ∀ t, HasDerivAt β (F (β t)) t) (a b : ℝ)
      (hab : a ≤ b) (h0 : α a = β a) : α b = β b := by
    have hαc : Continuous α := continuous_iff_continuousAt.mpr fun t => (hα t).continuousAt
    have hβc : Continuous β := continuous_iff_continuousAt.mpr fun t => (hβ t).continuousAt
    have hFd : Differentiable ℝ F := hF.differentiable one_ne_zero
    have hB : Continuous fun q : ℝ × ℝ => fderiv ℝ F (β q.1 + q.2 • (α q.1 - β q.1)) :=
      (hF.continuous_fderiv one_ne_zero).comp (by fun_prop)
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      |>.exists_bound_of_continuousOn hB.continuousOn
    have hlip (t : ℝ) (ht : t ∈ Icc a b) : ‖F (α t) - F (β t)‖ ≤ C * ‖α t - β t‖ := by
      refine Convex.norm_image_sub_le_of_norm_fderiv_le (s := segment ℝ (β t) (α t))
        (fun x _ => hFd x) (fun x hx => ?_) (convex_segment _ _) (left_mem_segment _ _ _)
        (right_mem_segment _ _ _)
      rw [segment_eq_image'] at hx
      obtain ⟨θ, hθ, rfl⟩ := hx
      exact hC (t, θ) ⟨ht, hθ⟩
    have hz := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (f := fun t => α t - β t) (f' := fun t => F (α t) - F (β t)) (K := C) (a := a) (b := b)
      (hαc.sub hβc).continuousOn (fun t _ => ((hα t).sub (hβ t)).hasDerivWithinAt)
      (sub_eq_zero.mpr h0) (fun t ht => hlip t ⟨ht.1, ht.2.le⟩) b ⟨hab, le_rfl⟩
    exact sub_eq_zero.mp hz
  rcases le_total t₀ t with h | h
  · exact fwd F hF α β hα hβ t₀ t h h0
  · have hrev (δ : ℝ → E) (hδ : ∀ t, HasDerivAt δ (F (δ t)) t) (s : ℝ) :
        HasDerivAt (fun r => δ (-r)) (-F (δ (-s))) s :=
      ((hδ (-s)).scomp s (hasDerivAt_neg s)).congr_deriv (by simp)
    have := fwd (fun x => -F x) hF.neg (fun s => α (-s)) (fun s => β (-s)) (hrev α hα)
      (hrev β hβ) (-t₀) (-t) (neg_le_neg h) (by simpa using h0)
    simpa using this

section Transport

variable {Y : ℝ → ℝ × ℝ → E} {G : E → E} {L : ℝ}

/-- Stokes on a transported cone: if a jointly C² family `Y` solving ∂Y/∂τ = −G(Y) starts from
the cone over a closed curve, then at every time the circulation of `G` along the outer edge
equals the surface integral of the skew part of `DG`. -/
theorem transport_cone_circulation {P : ℝ} {c : ℝ → E} {x₀ : E} (hG : ContDiff ℝ 1 G)
    (hP : 0 ≤ P) (hc : c P = c 0) (hY : ContDiff ℝ 2 fun q : ℝ × ℝ × ℝ => Y q.1 q.2)
    (hflow : ∀ τ p, HasDerivAt (fun r => Y r p) (-G (Y τ p)) τ)
    (hcone : ∀ p, Y 0 p = coneMap x₀ c p) (τ : ℝ) :
    ∫ s in 0..P, ⟪G (Y τ (1, s)), fderiv ℝ (Y τ) (1, s) (0, 1)⟫ =
      ∫ p in Icc 0 1 ×ˢ Icc 0 P,
        W (fderiv ℝ G (Y τ p)) (fderiv ℝ (Y τ) p (0, 1)) (fderiv ℝ (Y τ) p (1, 0)) := by
  have hnG : ContDiff ℝ 1 fun x => -G x := hG.neg
  -- The collapsed edge and the two side edges, by uniqueness of solutions.
  have hpoint (s : ℝ) : Y τ (0, s) = Y τ (0, 0) :=
    orbit_unique hnG (fun r => hflow r (0, s)) (fun r => hflow r (0, 0)) (t₀ := 0)
      (by simp [hcone, coneMap]) τ
  have hside (s : ℝ) : Y τ (s, 0) = Y τ (s, P) :=
    orbit_unique hnG (fun r => hflow r (s, 0)) (fun r => hflow r (s, P)) (t₀ := 0)
      (by simp [hcone, coneMap, hc]) τ
  exact green_collapsed (hY.comp (contDiff_const.prodMk contDiff_id)) hG zero_le_one hP
    (fun s _ => hpoint s) (fun s _ => hside s)

/-- The surface integral of the skew part of `DG` over a transported surface is continuous in
time. -/
theorem transport_circulation_continuous (hY : ContDiff ℝ 2 fun q : ℝ × ℝ × ℝ => Y q.1 q.2)
    (hG : ContDiff ℝ 1 G) {R : Set (ℝ × ℝ)} (hR : IsCompact R) :
    Continuous fun τ => ∫ p in R,
      W (fderiv ℝ G (Y τ p)) (fderiv ℝ (Y τ) p (0, 1)) (fderiv ℝ (Y τ) p (1, 0)) := by
  have hc₁ := (transport_slice hY (1, 0)).2
  have hc₂ := (transport_slice hY (0, 1)).2
  have hAc : Continuous fun q : ℝ × ℝ × ℝ => fderiv ℝ G (Y q.1 q.2) :=
    (hG.continuous_fderiv one_ne_zero).comp hY.continuous
  have hWc : Continuous (Function.uncurry fun (τ : ℝ) (p : ℝ × ℝ) =>
      W (fderiv ℝ G (Y τ p)) (fderiv ℝ (Y τ) p (0, 1)) (fderiv ℝ (Y τ) p (1, 0))) := by
    simp only [Function.uncurry_def, W]
    fun_prop
  exact continuous_parametric_integral_of_continuous (μ := volume) hWc hR

/-- Equation (4) for a transported surface: the time integral of the squared surface integral
of the skew part is at most (L/2) times the square of the initial area. The inequality W² ≤ L·T
is only needed at the points of the transported surfaces. -/
theorem transport_energy_bound (hY : ContDiff ℝ 2 fun q : ℝ × ℝ × ℝ => Y q.1 q.2)
    (hG : ContDiff ℝ 1 G) (hflow : ∀ τ p, HasDerivAt (fun r => Y r p) (-G (Y τ p)) τ)
    (hL : 0 ≤ L) {R : Set (ℝ × ℝ)} (hR : IsCompact R) {S : ℝ} (hS : 0 ≤ S)
    (hskew : ∀ τ ∈ Icc 0 S, ∀ p ∈ R, ∀ e v : E, ‖e‖ = 1 → ‖v‖ = 1 → ⟪e, v⟫ = 0 →
      W (fderiv ℝ G (Y τ p)) e v ^ 2 ≤ L * T (fderiv ℝ G (Y τ p)) e v) :
    ∫ τ in 0..S, (∫ p in R, W (fderiv ℝ G (Y τ p)) (fderiv ℝ (Y τ) p (0, 1))
        (fderiv ℝ (Y τ) p (1, 0))) ^ 2 ≤ L / 2 * surfaceArea (Y 0) R ^ 2 := by
  have hIc := transport_circulation_continuous hY hG hR
  have hA (τ : ℝ) : HasDerivAt (fun r => surfaceArea (Y r) R)
      (deriv (fun r => surfaceArea (Y r) R) τ) τ :=
    (transport_area_deriv hY hG hflow hR τ).differentiableAt.hasDerivAt
  have hb (τ : ℝ) (hτ : τ ∈ Icc 0 S) :=
    transport_circulation_bound hY hG hflow hR τ (hskew τ hτ)
  have hg (τ : ℝ) : HasDerivAt (fun r => -L / 2 * surfaceArea (Y r) R ^ 2)
      (-L * surfaceArea (Y τ) R * deriv (fun r => surfaceArea (Y r) R) τ) τ := by
    refine (((hA τ).fun_pow 2).const_mul (-L / 2)).congr_deriv ?_
    norm_num
    ring
  have ha : IntervalIntegrable
      (fun τ => -L * surfaceArea (Y τ) R * deriv (fun r => surfaceArea (Y r) R) τ)
      volume 0 S :=
    intervalIntegral.intervalIntegrable_deriv_of_nonneg
      (fun τ _ => (hg τ).continuousAt.continuousWithinAt) (fun τ _ => hg τ)
      (fun τ hτ => by
        rw [min_eq_left hS, max_eq_right hS] at hτ
        exact (sq_nonneg _).trans (hb τ ⟨hτ.1.le, hτ.2.le⟩))
  exact time_bound (A := fun r => surfaceArea (Y r) R)
    (A' := deriv fun r => surfaceArea (Y r) R) hS hL (fun τ _ => hA τ)
    ((hIc.pow 2).intervalIntegrable 0 S) ha hb

/-- Theorem 1(1) for a smooth field, conditional on a C² transported family of the cone: if
W² ≤ L·T holds for `DG` on every plane and the cone over a periodic solution of γ' = −G(γ) is
carried by a jointly C² family `Y` solving ∂Y/∂τ = −G(Y), then the solution is constant. -/
theorem periodic_const_of_transport {P : ℝ} {γ : ℝ → E} {x₀ : E} (hG : ContDiff ℝ 1 G)
    (hL : 0 ≤ L)
    (hskew : ∀ x e v : E, ‖e‖ = 1 → ‖v‖ = 1 → ⟪e, v⟫ = 0 →
      W (fderiv ℝ G x) e v ^ 2 ≤ L * T (fderiv ℝ G x) e v)
    (hP : 0 < P) (hγ : ∀ t, HasDerivAt γ (-G (γ t)) t) (hper : ∀ t, γ (t + P) = γ t)
    (hY : ContDiff ℝ 2 fun q : ℝ × ℝ × ℝ => Y q.1 q.2)
    (hflow : ∀ τ p, HasDerivAt (fun r => Y r p) (-G (Y τ p)) τ)
    (hcone : ∀ p, Y 0 p = coneMap x₀ γ p) (t : ℝ) : γ t = γ 0 := by
  -- The outer edge of the transported cone is the shifted orbit, by uniqueness of solutions.
  have houter (τ s : ℝ) : Y τ (1, s) = γ (s + τ) :=
    orbit_unique (β := fun r => γ (s + r)) hG.neg (fun r => hflow r (1, s))
      (fun r => (hγ (s + r)).comp_const_add s r) (t₀ := 0) (by simp [hcone, coneMap]) τ
  set R : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 P with hR
  have hRc : IsCompact R := isCompact_Icc.prod isCompact_Icc
  -- The circulation over each transported surface equals the circulation along the orbit.
  have hper' : Function.Periodic (fun s => ⟪G (γ s), -G (γ s)⟫) P := fun s => by
    simp only [hper s]
  have hI (τ : ℝ) : ∫ p in R, W (fderiv ℝ G (Y τ p)) (fderiv ℝ (Y τ) p (0, 1))
      (fderiv ℝ (Y τ) p (1, 0)) = ∫ s in 0..P, ⟪G (γ s), deriv γ s⟫ := by
    have hXd : Differentiable ℝ (Y τ) :=
      (hY.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num)
    have hg := transport_cone_circulation hG hP.le (by simpa using hper 0) hY hflow hcone τ
    have hd (s : ℝ) : fderiv ℝ (Y τ) (1, s) (0, 1) = -G (γ (s + τ)) := by
      have h1 : HasDerivAt (fun r => Y τ (1, r)) (fderiv ℝ (Y τ) (1, s) (0, 1)) s :=
        HasFDerivAt.comp_hasDerivAt (f := fun r => (1, r)) s (hXd (1, s)).hasFDerivAt
          (HasDerivAt.prodMk (hasDerivAt_const s 1) (hasDerivAt_id s))
      have h2 : HasDerivAt (fun r => Y τ (1, r)) (-G (γ (s + τ))) s := by
        have he : (fun r => Y τ (1, r)) = fun r => γ (r + τ) := funext fun r => houter τ r
        rw [he]
        exact (hγ (s + τ)).comp_add_const s τ
      exact h1.unique h2
    rw [← hg]
    simp only [houter, hd, (hγ _).deriv]
    rw [intervalIntegral.integral_comp_add_right (fun s => ⟪G (γ s), -G (γ s)⟫) τ, zero_add,
      add_comm P τ, hper'.intervalIntegral_add_eq τ 0, zero_add]
  -- Equation (4) with a constant circulation forces that circulation to vanish.
  have hzero : ∫ s in 0..P, ⟪G (γ s), deriv γ s⟫ = 0 := by
    refine circulation_zero (B := L / 2 * surfaceArea (Y 0) R ^ 2) fun S hS => ?_
    have h := transport_energy_bound hY hG hflow hL hRc hS.le fun τ _ p _ => hskew (Y τ p)
    simpa [hI] using h
  exact orbit_const hG.continuous hP hγ hper hzero t

end Transport

/-- Theorem 1(1) for a smooth field, conditional on a C² flow: if W² ≤ L·T holds for `DG` on
every plane and `-G` has a jointly C² flow `Φ`, then every periodic solution of γ' = −G(γ) is
constant. -/
theorem periodic_const_of_flow {G : E → E} {L P : ℝ} {γ : ℝ → E} {Φ : ℝ → E → E}
    (hG : ContDiff ℝ 1 G) (hL : 0 ≤ L)
    (hskew : ∀ x e v : E, ‖e‖ = 1 → ‖v‖ = 1 → ⟪e, v⟫ = 0 →
      W (fderiv ℝ G x) e v ^ 2 ≤ L * T (fderiv ℝ G x) e v)
    (hP : 0 < P) (hγ : ∀ t, HasDerivAt γ (-G (γ t)) t) (hper : ∀ t, γ (t + P) = γ t)
    (hΦ : ContDiff ℝ 2 fun q : ℝ × E => Φ q.1 q.2)
    (hflow : ∀ τ x, HasDerivAt (fun r => Φ r x) (-G (Φ τ x)) τ) (hΦ0 : ∀ x, Φ 0 x = x)
    (t : ℝ) : γ t = γ 0 := by
  have hγd : Differentiable ℝ γ := fun s => (hγ s).differentiableAt
  have hγ' : deriv γ = fun s => -G (γ s) := funext fun s => (hγ s).deriv
  have hγ1 : ContDiff ℝ 1 γ := by
    rw [contDiff_one_iff_deriv, hγ']
    exact ⟨hγd, (hG.continuous.comp hγd.continuous).neg⟩
  have hγ2 : ContDiff ℝ 2 γ := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv, hγ']
    exact ⟨hγd, by simp, (hG.comp hγ1).neg⟩
  have hY : ContDiff ℝ 2 fun q : ℝ × ℝ × ℝ => Φ q.1 (coneMap (γ 0) γ q.2) :=
    hΦ.comp (contDiff_fst.prodMk ((cone_contDiff hγ2 (γ 0)).1.comp contDiff_snd))
  exact periodic_const_of_transport (Y := fun τ p => Φ τ (coneMap (γ 0) γ p)) hG hL hskew hP hγ
    hper hY (fun τ p => hflow τ _) (fun p => hΦ0 _) t

end Clipping
