module

public import Clipping.ParameterFlow

@[expose] public section
noncomputable section
namespace Clipping
open WithLp Set Filter Polynomial
open scoped Topology NNReal RealInnerProductSpace

variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Partial derivative in the section variable. -/
theorem slice_derivative {f : ℝ × Y → Z} {u : ℝ} {x : Y}
    (hf : ContDiffAt ℝ 1 f (u, x)) :
    fderiv ℝ (fun y => f (u, y)) x =
      fderiv ℝ f (u, x) ∘L ContinuousLinearMap.inr ℝ ℝ Y := by
  have h : HasFDerivAt (fun y => (u, y)) (ContinuousLinearMap.inr ℝ ℝ Y) x :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  exact ((hf.differentiableAt one_ne_zero).hasFDerivAt.comp x h).fderiv

omit [NormedSpace ℝ Y] [NormedSpace ℝ Z] in
/-- Compactness turns joint continuity along a compact slice into uniform convergence. -/
theorem uniform_slice {g : ℝ × Y → Z} {S : Set Y} (hc : IsCompact S)
    (hg : ∀ x ∈ S, ContinuousAt g (0, x)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in 𝓝 (0 : ℝ), ∀ x ∈ S, ‖g (u, x) - g (0, x)‖ < ε := by
  let V := {q : ℝ × Y | ‖g q - g (0, q.2)‖ < ε}
  have hs : ({0} : Set ℝ) ×ˢ S ⊆ interior V := by
    rintro ⟨u, x⟩ ⟨hu, hx⟩
    rw [show u = 0 from hu]
    have h : ContinuousAt (fun q : ℝ × Y => ‖g q - g (0, q.2)‖) (0, x) :=
      ((hg x hx).sub ((hg x hx).comp (f := fun q : ℝ × Y => (0, q.2))
        (continuousAt_const.prodMk continuousAt_snd))).norm
    exact mem_interior_iff_mem_nhds.mpr (h.eventually (gt_mem_nhds (by simpa using hε)))
  obtain ⟨U, W, hU, -, hu, hw, hsub⟩ :=
    generalized_tube_lemma isCompact_singleton hc isOpen_interior hs
  filter_upwards [hU.mem_nhds (hu (mem_singleton _))] with u hu'
  exact fun x hx => interior_subset (hsub (show (u, x) ∈ U ×ˢ W from ⟨hu', hw hx⟩))

variable [FiniteDimensional ℝ Y]

/-- Uniform C¹ convergence on a fixed closed ball, with the actual spatial Fréchet derivatives. -/
theorem uniform_C1_slice {f : ℝ × Y → Z} (hf : ContDiffAt ℝ 1 f (0, 0)) :
    ∃ r > 0, ∀ ε > 0, ∀ᶠ u in 𝓝 (0 : ℝ), ∀ x ∈ Metric.closedBall (0 : Y) r,
      ‖f (u, x) - f (0, x)‖ < ε ∧
      ‖fderiv ℝ (fun y => f (u, y)) x - fderiv ℝ (fun y => f (0, y)) x‖ < ε := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hf.eventually (by simp))
  let S := Metric.closedBall (0 : Y) (r / 2)
  have hc : IsCompact S := isCompact_closedBall _ _
  have h (x) (hx : x ∈ S) : ContDiffAt ℝ 1 f (0, x) := by
    apply hball
    have := mem_closedBall_zero_iff.mp hx
    rw [show ((0 : ℝ), (0 : Y)) = 0 from rfl, mem_ball_zero_iff, Prod.norm_def, norm_zero,
      max_lt_iff]
    exact ⟨hr, by linarith⟩
  let g := fun q : ℝ × Y => fderiv ℝ (fun x => f (q.1, x)) q.2
  have hgc (x) (hx : x ∈ S) : ContinuousAt g (0, x) := by
    have hh := h x hx
    have he : g =ᶠ[𝓝 (0, x)] fun q => fderiv ℝ f q ∘L ContinuousLinearMap.inr ℝ ℝ Y := by
      filter_upwards [hh.eventually (by simp)] with q hq
      exact slice_derivative (u := q.1) (x := q.2) hq
    exact ((hh.continuousAt_fderiv one_ne_zero).clm_comp continuousAt_const).congr he.symm
  exact ⟨r / 2, by positivity, fun ε hε =>
    ((uniform_slice (g := f) hc (fun x hx => (h x hx).continuousAt) hε).and
      (uniform_slice hc hgc hε)).mono fun u hu x hx => ⟨hu.1 x hx, hu.2 x hx⟩⟩

/-- Invertibility of the spatial derivative of P minus the identity. -/
theorem section_residual_invertible {P : ℝ × Y → Y} (hp : ContDiffAt ℝ 1 P (0, 0))
    (hne : ¬ Module.End.HasEigenvalue (fderiv ℝ (fun x => P (0, x)) 0 : Module.End ℝ Y) 1) :
    (fderiv ℝ (fun q : ℝ × Y => P q - q.2) (0, 0) ∘L ContinuousLinearMap.inr ℝ ℝ Y).IsInvertible := by
  let D := fderiv ℝ (fun x => P (0, x)) 0
  let A := D - ContinuousLinearMap.id ℝ Y
  have hi : Function.Injective A := by
    intro x y he
    by_contra hxy
    apply hne
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := x - y) ⟨?_, sub_ne_zero.mpr hxy⟩
    rw [Module.End.mem_eigenspace_iff, one_smul]
    have h : A (x - y) = 0 := by rw [map_sub, he, sub_self]
    exact sub_eq_zero.mp h
  have he : fderiv ℝ (fun q : ℝ × Y => P q - q.2) (0, 0) ∘L ContinuousLinearMap.inr ℝ ℝ Y =
      A := by
    change fderiv ℝ (P - ⇑(ContinuousLinearMap.snd ℝ ℝ Y)) (0, 0) ∘L _ = A
    rw [((hp.differentiableAt one_ne_zero).hasFDerivAt.sub
      (ContinuousLinearMap.snd ℝ ℝ Y).hasFDerivAt).fderiv]
    unfold A D
    rw [slice_derivative hp]
    exact ContinuousLinearMap.ext fun _ => rfl
  rw [he]
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv, rfl⟩

/-- The second implicit function theorem, now on the section. -/
theorem section_fixed_branch {P : ℝ × Y → Y} (hp : ContDiffAt ℝ 1 P (0, 0))
    (hp0 : P (0, 0) = 0)
    (hne : ¬ Module.End.HasEigenvalue (fderiv ℝ (fun x => P (0, x)) 0 : Module.End ℝ Y) 1) :
    ∃ w : ℝ → Y, w 0 = 0 ∧ ContDiffAt ℝ 1 w 0 ∧
      (∀ᶠ u in 𝓝 (0 : ℝ), P (u, w u) = w u) ∧
      ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : Y)), P q = q.2 ↔ w q.1 = q.2 := by
  have hg : ContDiffAt ℝ 1 (fun q : ℝ × Y => P q - q.2) (0, 0) := hp.sub contDiffAt_snd
  have hi := section_residual_invertible hp hne
  refine ⟨hg.implicitFunction one_ne_zero hi, hg.implicitFunction_apply_self one_ne_zero hi,
    hg.contDiffAt_implicitFunction one_ne_zero hi, ?_, ?_⟩
  · simpa only [hp0, sub_zero, sub_eq_zero] using hg.eventually_apply_implicitFunction one_ne_zero hi
  · simpa only [hp0, sub_zero, sub_eq_zero] using
      hg.eventually_apply_eq_iff_implicitFunction one_ne_zero hi

omit [FiniteDimensional ℝ Y] in
/-- A common contraction estimate on a product neighbourhood. The parameter
is held equal at the two points in the strict derivative estimate. -/
theorem family_contraction {P : ℝ × Y → Y} (hp : ContDiffAt ℝ 1 P (0, 0))
    {N : Y → ℝ} {M q : ℝ} (hN : EquivalentNorm N M) (hq : q ∈ Ioo (0 : ℝ) 1)
    (h : ∀ x, N (fderiv ℝ (fun y => P (0, y)) 0 x) ≤ q * N x) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ∃ U ∈ 𝓝 ((0 : ℝ), (0 : Y)),
      ∀ u x y, (u, x) ∈ U → (u, y) ∈ U →
        N (P (u, x) - P (u, y)) ≤ s * N (x - y) := by
  obtain ⟨s, hqs, hs⟩ := exists_between hq.2
  have he : 0 < (s - q) / M := div_pos (sub_pos.mpr hqs) hN.positive
  obtain ⟨U, hu, ha, hh⟩ := exists_nhds_square
    ((hp.hasStrictFDerivAt_fderiv one_ne_zero).isLittleO.bound he)
  refine ⟨s, ⟨hq.1.trans hqs, hs⟩, U, hu.mem_nhds ha, fun u x y hx hy => ?_⟩
  let D := fderiv ℝ (fun y => P (0, y)) 0
  have hr : ‖P (u, x) - P (u, y) - D (x - y)‖ ≤ (s - q) / M * ‖x - y‖ := by
    have hh' : ‖P (u, x) - P (u, y) - fderiv ℝ P (0, 0) ((u, x) - (u, y))‖ ≤
        (s - q) / M * ‖(u, x) - (u, y)‖ := hh (mk_mem_prod hx hy)
    rw [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)] at hh'
    unfold D
    rw [slice_derivative hp]
    exact hh'
  have hm := mul_le_mul_of_nonneg_left hr hN.positive.le
  rw [← mul_assoc, mul_div_cancel₀ _ hN.positive.ne'] at hm
  have ht := hN.triangle (P (u, x) - P (u, y) - D (x - y)) (D (x - y))
  rw [sub_add_cancel] at ht
  linarith only [ht, (hN.upper _).trans hm, h (x - y),
    mul_le_mul_of_nonneg_left (hN.lower (x - y)) (sub_pos.mpr hqs).le]

omit [FiniteDimensional ℝ Y] in
/-- Iteration at a fixed parameter stays in any prescribed neighbourhood of the
fixed point for sufficiently close starts, with geometric convergence. -/
theorem contracting_iterates {P : Y → Y} {a : Y} (hp : P a = a)
    {N : Y → ℝ} {M q : ℝ} (hN : EquivalentNorm N M) (hq : q ∈ Ioo (0 : ℝ) 1)
    (h : ∀ᶠ x in 𝓝 a, N (P x - P a) ≤ q * N (x - a)) {U : Set Y} (hu : U ∈ 𝓝 a) :
    ∀ᶠ x in 𝓝 a, ∀ n : ℕ, P^[n] x ∈ U ∧
      ‖P^[n] x - a‖ ≤ M * ‖x - a‖ * q ^ n := by
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp
    (h.and (show ∀ᶠ x in 𝓝 a, x ∈ U from hu))
  have hs : ∀ᶠ x in 𝓝 a, M * ‖x - a‖ < r :=
    (isOpen_lt (continuous_const.mul (continuous_id.sub continuous_const).norm)
      continuous_const).mem_nhds (by simpa using hr)
  filter_upwards [hs] with x hx
  have hstep (n : ℕ) (hn : N (P^[n] x - a) ≤ M * ‖x - a‖ * q ^ n) :
      P^[n] x ∈ Metric.ball a r := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact ((hN.lower _).trans hn).trans_lt ((mul_le_of_le_one_right
      (mul_nonneg hN.positive.le (norm_nonneg _)) (pow_le_one₀ hq.1.le hq.2.le)).trans_lt hx)
  have he (n : ℕ) : N (P^[n] x - a) ≤ M * ‖x - a‖ * q ^ n := by
    induction n with
    | zero => simpa using hN.upper (x - a)
    | succ n ih =>
      have hh := (hb (hstep n ih)).1
      rw [hp] at hh
      rw [Function.iterate_succ_apply', pow_succ', mul_left_comm]
      exact hh.trans (mul_le_mul_of_nonneg_left ih hq.1.le)
  exact fun n => ⟨(hb (hstep n (he n))).2, (hN.lower _).trans (he n)⟩

/-- A C¹ local family with the limiting characteristic polynomial has a locally
unique attracting C¹ branch of fixed points. -/
theorem attracting_branch {P : ℝ × Y → Y} (hp : ContDiffAt ℝ 1 P (0, 0))
    (h0 : P (0, 0) = 0) {μ ν lam : ℝ} {n : ℕ}
    (hm : μ ∈ Ioo (0 : ℝ) 1) (hn : ν ∈ Ioo (0 : ℝ) 1) (hl : lam ∈ Ioo (0 : ℝ) 1)
    (hc : LinearMap.charpoly (fderiv ℝ (fun x => P (0, x)) 0 : Module.End ℝ Y) =
      transversePoly μ ν lam n) :
    ∃ w : ℝ → Y, w 0 = 0 ∧ ContDiffAt ℝ 1 w 0 ∧
      (∀ᶠ q in 𝓝 ((0 : ℝ), (0 : Y)), P q = q.2 ↔ w q.1 = q.2) ∧
      ∃ A > 0, ∃ q ∈ Ioo (0 : ℝ) 1, ∀ᶠ u in 𝓝 (0 : ℝ), P (u, w u) = w u ∧
        ∀ U ∈ 𝓝 (w u), ∀ᶠ x in 𝓝 (w u), ∀ n : ℕ,
          let z := (fun y => P (u, y))^[n] x
          z ∈ U ∧ ‖z - w u‖ ≤ A * ‖x - w u‖ * q ^ n := by
  have hne : ¬ Module.End.HasEigenvalue
      (fderiv ℝ (fun x => P (0, x)) 0 : Module.End ℝ Y) 1 := by
    rw [transverse_eigenvalues hc]
    simp [hm.2.ne', hn.2.ne', hl.2.ne']
  obtain ⟨w, hw, hwc, hfix, hu⟩ := section_fixed_branch hp h0 hne
  obtain ⟨N, A, q, hN, hq, hop⟩ := adapted_norm (fderiv ℝ (fun x => P (0, x)) 0)
    (by rw [abs_of_pos hm.1]; exact hm.2 : |μ| < 1)
    (by rw [abs_of_pos hn.1]; exact hn.2 : |ν| < 1)
    (by rw [abs_of_pos hl.1]; exact hl.2 : |lam| < 1) hc
  obtain ⟨s, hs, W, hW, hcont⟩ := family_contraction hp hN hq hop
  have ht : Tendsto (fun u => (u, w u)) (𝓝 0) (𝓝 (0, 0)) := by
    simpa [hw] using (continuousAt_id.prodMk hwc.continuousAt).tendsto
  refine ⟨w, hw, hwc, hu, A, hN.positive, s, hs, ?_⟩
  have hW' : ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : Y)), W ∈ 𝓝 p :=
    eventually_eventually_nhds.mpr (show ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : Y)), p ∈ W from hW)
  filter_upwards [hfix, ht.eventually hW'] with u he hmem
  refine ⟨he, fun U hU => contracting_iterates (P := fun y => P (u, y)) he hN hs ?_ hU⟩
  have ht' : Tendsto (fun x => (u, x)) (𝓝 (w u)) (𝓝 (u, w u)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht'.eventually (show ∀ᶠ x in 𝓝 (u, w u), x ∈ W from hmem)] with x hx
  exact hcont u x (w u) hx (mem_of_mem_nhds hmem)

end Clipping
