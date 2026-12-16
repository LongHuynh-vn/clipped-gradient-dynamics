module

public import Clipping.Clip
public import Clipping.Tangent
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section
noncomputable section
namespace Clipping
open scoped RealInnerProductSpace
open Module MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Frame

/-- A rotation of any frame makes its second vector orthogonal to a given direction. -/
theorem adapted_rotation (u e v : E) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ ⟪c • v - s • e, u⟫ = 0 := by
  by_cases h : ⟪e, u⟫ = 0 ∧ ⟪v, u⟫ = 0
  · exact ⟨1, 0, by norm_num, by simp [h.2]⟩
  · have hpos : 0 < ⟪e, u⟫ ^ 2 + ⟪v, u⟫ ^ 2 := by
      rcases not_and_or.mp h with h | h
      · linarith [sq_pos_of_ne_zero h, sq_nonneg ⟪v, u⟫]
      · linarith [sq_pos_of_ne_zero h, sq_nonneg ⟪e, u⟫]
    have hr2 := Real.sq_sqrt hpos.le
    refine ⟨⟪e, u⟫ / √(⟪e, u⟫ ^ 2 + ⟪v, u⟫ ^ 2), ⟪v, u⟫ / √(⟪e, u⟫ ^ 2 + ⟪v, u⟫ ^ 2), ?_, ?_⟩
    · rw [div_pow, div_pow, ← add_div, hr2, div_self hpos.ne']
    · rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]
      ring

/-- A rotation of an orthonormal frame is orthonormal. -/
theorem adapted_orthonormal {e v : E} {c s : ℝ} (he : ‖e‖ = 1) (hv : ‖v‖ = 1) (ho : ⟪e, v⟫ = 0)
    (h : c ^ 2 + s ^ 2 = 1) :
    ‖c • e + s • v‖ = 1 ∧ ‖c • v - s • e‖ = 1 ∧ ⟪c • e + s • v, c • v - s • e⟫ = 0 := by
  have hve : ⟪v, e⟫ = 0 := by rw [real_inner_comm]; exact ho
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hn (x : E) (hx : ⟪x, x⟫ = 1) : ‖x‖ = 1 := by
    rw [norm_eq_sqrt_real_inner, hx, Real.sqrt_one]
  refine ⟨hn _ ?_, hn _ ?_, ?_⟩ <;>
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, hee, hvv, ho, hve]
  · linear_combination h
  · linear_combination h
  · ring

/-- Every orthonormal frame of a plane rotates to an adapted orthonormal frame whose second
vector is orthogonal to `u`. -/
theorem adapted_frame (u : E) {e v : E} (he : ‖e‖ = 1) (hv : ‖v‖ = 1) (ho : ⟪e, v⟫ = 0) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ ⟪c • v - s • e, u⟫ = 0 ∧
      ‖c • e + s • v‖ = 1 ∧ ‖c • v - s • e‖ = 1 ∧ ⟪c • e + s • v, c • v - s • e⟫ = 0 := by
  obtain ⟨c, s, hcs, hvu⟩ := adapted_rotation u e v
  exact ⟨c, s, hcs, hvu, adapted_orthonormal he hv ho hcs⟩

/-- Rotating the frame does not change the trace and skew of the clipped operator. -/
theorem plane_rotate {H : E →ₗ[ℝ] E} {u : E} {α : ℝ} (e v : E) {c s : ℝ}
    (h : c ^ 2 + s ^ 2 = 1) :
    T (J H u α) (c • e + s • v) (c • v - s • e) = T (J H u α) e v ∧
    W (J H u α) (c • e + s • v) (c • v - s • e) = W (J H u α) e v := by
  let A : E →ₗ[ℝ] E :=
    { toFun := J H u α
      map_add' := fun x y => by
        simp only [J, Q, map_add, inner_add_left, add_smul]
        module
      map_smul' := fun r x => by
        simp only [J, Q, map_smul, real_inner_smul_left, RingHom.id_apply, mul_smul]
        module }
  exact rotate_plane A e v h

/-- T and W² depend only on the plane: any two orthonormal bases of the same plane give the same
values. -/
theorem plane_basis_free (A : E →ₗ[ℝ] E) {e v e' v' : E} (he : ‖e‖ = 1) (hv : ‖v‖ = 1)
    (ho : ⟪e, v⟫ = 0) (he' : ‖e'‖ = 1) (hv' : ‖v'‖ = 1) (ho' : ⟪e', v'⟫ = 0)
    (h1 : e' ∈ Submodule.span ℝ {e, v}) (h2 : v' ∈ Submodule.span ℝ {e, v}) :
    T A e' v' = T A e v ∧ W A e' v' ^ 2 = W A e v ^ 2 := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp h1
  obtain ⟨a', b', rfl⟩ := Submodule.mem_span_pair.mp h2
  have hve : ⟪v, e⟫ = 0 := by rw [real_inner_comm]; exact ho
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hn (x : E) (hx : ‖x‖ = 1) : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  have n1 := hn _ he'
  have n2 := hn _ hv'
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hee,
    hvv, ho, hve] at n1 n2 ho'
  have hδ : (a * b' - b * a') ^ 2 = 1 := by
    linear_combination (a' * a' + b' * b') * n1 + n2 - (a * a' + b * b') * ho'
  have ha' : a' = -b * (a * b' - b * a') := by linear_combination a * ho' - a' * n1
  have hb' : b' = a * (a * b' - b * a') := by linear_combination b * ho' - b' * n1
  have hab : a ^ 2 + b ^ 2 = 1 := by linear_combination n1
  obtain ⟨hT, hW⟩ := rotate_plane A e v hab
  rcases sq_eq_one_iff.mp hδ with hd | hd <;> rw [hd] at ha' hb'
  · have hw : a' • e + b' • v = a • v - b • e := by rw [ha', hb']; module
    rw [hw, hT, hW]
    exact ⟨rfl, rfl⟩
  · have hw : a' • e + b' • v = -(a • v - b • e) := by rw [ha', hb']; module
    obtain ⟨hT', hW'⟩ := reflect_plane A (a • e + b • v) (a • v - b • e)
    rw [hw, hT', hW', hT, hW, neg_sq]
    exact ⟨rfl, rfl⟩

/-- In dimension two, an orthonormal frame with `v ⟂ u` has `e = ±u`, that is `Qe = 0`. -/
theorem plane_two_parallel (h2 : finrank ℝ E = 2) {u e v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (ho : ⟪e, v⟫ = 0) (hvu : ⟪v, u⟫ = 0) : Q u e = 0 := by
  have huv : ⟪u, v⟫ = 0 := by rw [real_inner_comm]; exact hvu
  have hon : Orthonormal ℝ ![u, v] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hu, hv, hvu, huv]
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hq1 : ⟪Q u e, u⟫ = 0 := by
    simp only [Q, inner_sub_left, real_inner_smul_left, huu]
    ring
  have hq2 : ⟪Q u e, v⟫ = 0 := by
    rw [Q, inner_sub_left, real_inner_smul_left, ho, huv]
    ring
  let B := basisOfOrthonormalOfCardEqFinrank hon (by simp [h2])
  have hw : ⟪Q u e, Q u e⟫ = ⟪Q u e, ∑ i, B.repr (Q u e) i • B i⟫ := by rw [B.sum_repr]
  simp only [Fin.sum_univ_two, B, coe_basisOfOrthonormalOfCardEqFinrank, Matrix.cons_val_zero,
    Matrix.cons_val_one, inner_add_right, real_inner_smul_right, hq1, hq2, mul_zero,
    add_zero] at hw
  exact inner_self_eq_zero.mp hw

end Frame

section Lemma

variable {H : E →ₗ[ℝ] E} {u e v : E} {m M α L : ℝ}

/-- Lemma 2 for an arbitrary orthonormal frame of the plane. -/
theorem plane_skew_trace (h : Bounds H m M) (hm : 0 < m) (hmM : m ≤ M) (hL : M ≤ L)
    (hk : M / m ≤ K) (ha : 0 < α) (ha1 : α ≤ 1) (hu : ‖u‖ = 1) (he : ‖e‖ = 1) (hv : ‖v‖ = 1)
    (ho : ⟪e, v⟫ = 0) : W (J H u α) e v ^ 2 ≤ L * T (J H u α) e v := by
  obtain ⟨c, s, hcs, hvu, he', hv', -⟩ := adapted_frame u he hv ho
  obtain ⟨hT, hW⟩ := plane_rotate (H := H) (u := u) (α := α) e v hcs
  rw [← hT, ← hW]
  exact clipped_skew_trace h hm hmM hL hk ha ha1 hu he' hv' hvu

/-- Equation (2) for an arbitrary orthonormal frame, with the unit vector of the plane that is
orthogonal to `u`. -/
theorem plane_bounds (h : Bounds H m M) (hm : 0 < m) (hmM : m ≤ M) (ha : 0 < α)
    (hu : ‖u‖ = 1) (he : ‖e‖ = 1) (hv : ‖v‖ = 1) (ho : ⟪e, v⟫ = 0) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ ⟪c • v - s • e, u⟫ = 0 ∧
      α * (⟪c • v - s • e, H (c • v - s • e)⟫ - m) + α * m * Delta (M / m) ≤
        T (J H u α) e v ∧
      W (J H u α) e v ^ 2 ≤ α ^ 2 * (M - m) * (⟪c • v - s • e, H (c • v - s • e)⟫ - m) := by
  obtain ⟨c, s, hcs, hvu, he', hv', -⟩ := adapted_frame u he hv ho
  obtain ⟨hT, hW⟩ := plane_rotate (H := H) (u := u) (α := α) e v hcs
  refine ⟨c, s, hcs, hvu, ?_, ?_⟩
  · have ht := trace_bound h hm hmM hu he' hvu ha
    have ht' := (le_div_iff₀ ha).mp (ht.1.trans ht.2)
    rw [hT] at ht'
    linarith only [ht']
  · rw [← hW]
    exact (skew_bound h hu he' hv' hvu α).2

/-- Lemma 2 in dimension two: the trace bound holds with Δ(k) replaced by 1. -/
theorem plane_two_bounds (h2 : finrank ℝ E = 2) (h : Bounds H m M) (hm : 0 < m) (hmM : m ≤ M)
    (ha : 0 < α) (hu : ‖u‖ = 1) (he : ‖e‖ = 1) (hv : ‖v‖ = 1) (ho : ⟪e, v⟫ = 0) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ ⟪c • v - s • e, u⟫ = 0 ∧
      α * (⟪c • v - s • e, H (c • v - s • e)⟫ - m) + α * m ≤ T (J H u α) e v := by
  obtain ⟨c, s, hcs, hvu, he', hv', ho'⟩ := adapted_frame u he hv ho
  obtain ⟨hT, -⟩ := plane_rotate (H := H) (u := u) (α := α) e v hcs
  refine ⟨c, s, hcs, hvu, ?_⟩
  have ht := (trace_bound h hm hmM hu he' hvu ha).2
  rw [plane_two_parallel h2 hu hv' ho' hvu, norm_zero, hT] at ht
  have ht' := (le_div_iff₀ ha).mp ht
  simp only [planeQuad, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero, sub_zero, mul_one] at ht'
  linarith only [ht']

/-- Lemma 2 in dimension two: positive trace and W² ≤ LT with no condition-number bound. -/
theorem plane_whole_two (h2 : finrank ℝ E = 2) (h : Bounds H m M) (hm : 0 < m) (hmM : m ≤ M)
    (hL : M ≤ L) (ha : 0 < α) (ha1 : α ≤ 1) (hu : ‖u‖ = 1) (he : ‖e‖ = 1) (hv : ‖v‖ = 1)
    (ho : ⟪e, v⟫ = 0) : 0 < T (J H u α) e v ∧ W (J H u α) e v ^ 2 ≤ L * T (J H u α) e v := by
  obtain ⟨c, s, hcs, hvu, he', hv', ho'⟩ := adapted_frame u he hv ho
  obtain ⟨hT, hW⟩ := plane_rotate (H := H) (u := u) (α := α) e v hcs
  rw [← hT, ← hW]
  exact whole_plane h hm hmM hL ha ha1 hu he' hv' hvu (plane_two_parallel h2 hu hv' ho' hvu)

end Lemma

section Derivative

variable {c m M L : ℝ} {g : E → E} {D : E →L[ℝ] E} {x : E}

/-- The gradient of a C² loss is differentiable at the point, its derivative represents the second
derivative, and that derivative is symmetric. -/
theorem jacobian_gradient [CompleteSpace E] {f : E → ℝ} (hf : ContDiffAt ℝ 2 f x) :
    HasFDerivAt (gradient f) (fderiv ℝ (gradient f) x) x ∧
    (∀ v w : E, ⟪fderiv ℝ (gradient f) x v, w⟫ = fderiv ℝ (fderiv ℝ f) x v w) ∧
    (fderiv ℝ (gradient f) x : E →ₗ[ℝ] E).IsSymmetric := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  let R : StrongDual ℝ E →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hR : HasFDerivAt (gradient f) (R.comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    R.hasFDerivAt.comp x hd.hasFDerivAt
  have hval (v w : E) :
      ⟪R.comp (fderiv ℝ (fderiv ℝ f) x) v, w⟫ = fderiv ℝ (fderiv ℝ f) x v w := by
    simp [R, InnerProductSpace.toDual_symm_apply]
  have hsym := hf.isSymmSndFDerivAt (by simp)
  rw [hR.fderiv]
  refine ⟨hR, hval, fun v w => ?_⟩
  change ⟪R.comp (fderiv ℝ (fderiv ℝ f) x) v, w⟫ = ⟪v, R.comp (fderiv ℝ (fderiv ℝ f) x) w⟫
  rw [hval, real_inner_comm, hval]
  exact hsym v w

/-- The clipped derivative composed with the Hessian is the operator `J` of Section 2.1. -/
theorem jacobian_formula (c : ℝ) (g : E) (D : E →L[ℝ] E) :
    ⇑((clipDeriv c g).comp D) = J (D : E →ₗ[ℝ] E) (‖g‖⁻¹ • g) (c / ‖g‖) := by
  funext y
  rw [ContinuousLinearMap.comp_apply, clipDeriv_apply]
  rfl

/-- At a strictly clipped gradient the direction is a unit vector and the scale lies in (0, 1). -/
theorem jacobian_scale (hc : 0 < c) {g : E} (h : c < ‖g‖) :
    ‖‖g‖⁻¹ • g‖ = 1 ∧ 0 < c / ‖g‖ ∧ c / ‖g‖ < 1 := by
  have hn : 0 < ‖g‖ := hc.trans h
  exact ⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'], div_pos hc hn,
    (div_lt_one hn).mpr h⟩

/-- Chain rule at a point of strict clipping. -/
theorem jacobian_clipped (hc : 0 < c) (hg : HasFDerivAt g D x) (h : c < ‖g x‖) :
    HasFDerivAt (fun y => clip c (g y)) ((clipDeriv c (g x)).comp D) x :=
  (clip_hasFDerivAt_saturated hc h).comp x hg

/-- Chain rule at an unclipped point: the derivative is the Hessian itself. -/
theorem jacobian_unclipped (hg : HasFDerivAt g D x) (h : ‖g x‖ < c) :
    HasFDerivAt (fun y => clip c (g y)) D x := by
  simpa [Function.comp_def] using (clip_hasFDerivAt_unclipped h).comp x hg

/-- Derivative of a clipped gradient off its seam. -/
theorem jacobian_hasFDerivAt (hc : 0 < c) (hg : HasFDerivAt g D x) (hs : ‖g x‖ ≠ c) :
    HasFDerivAt (fun y => clip c (g y))
      (if c < ‖g x‖ then (clipDeriv c (g x)).comp D else D) x := by
  split_ifs with h
  · exact jacobian_clipped hc hg h
  · exact jacobian_unclipped hg (lt_of_le_of_ne (not_lt.mp h) hs)

/-- W² ≤ LT for the clipped or unclipped sample derivative on every orthonormal frame. -/
theorem jacobian_skew_trace (hc : 0 < c) (g : E) (h : Bounds (D : E →ₗ[ℝ] E) m M)
    (hm : 0 < m) (hmM : m ≤ M) (hL : M ≤ L) (hk : M / m ≤ K ∨ finrank ℝ E = 2) {e v : E}
    (he : ‖e‖ = 1) (hv : ‖v‖ = 1) (ho : ⟪e, v⟫ = 0) :
    W ⇑(if c < ‖g‖ then (clipDeriv c g).comp D else D) e v ^ 2 ≤
      L * T ⇑(if c < ‖g‖ then (clipDeriv c g).comp D else D) e v := by
  split_ifs with hcg
  · rw [jacobian_formula]
    obtain ⟨hu, ha, ha1⟩ := jacobian_scale hc hcg
    rcases hk with hk | h2
    · exact plane_skew_trace h hm hmM hL hk ha ha1.le hu he hv ho
    · exact (plane_whole_two h2 h hm hmM hL ha ha1.le hu he hv ho).2
  · exact unclipped_skew_trace h hm.le (hm.le.trans (hmM.trans hL)) e v

/-- W² ≤ LT for the derivative of one clipped gradient at any point off its seam. -/
theorem jacobian_off_seam (hc : 0 < c) (hg : HasFDerivAt g D x) (hs : ‖g x‖ ≠ c)
    (h : Bounds (D : E →ₗ[ℝ] E) m M) (hm : 0 < m) (hmM : m ≤ M) (hL : M ≤ L)
    (hk : M / m ≤ K ∨ finrank ℝ E = 2) :
    DifferentiableAt ℝ (fun y => clip c (g y)) x ∧
      ∀ e v : E, ‖e‖ = 1 → ‖v‖ = 1 → ⟪e, v⟫ = 0 →
        W (fderiv ℝ (fun y => clip c (g y)) x) e v ^ 2 ≤
          L * T (fderiv ℝ (fun y => clip c (g y)) x) e v := by
  have hd := jacobian_hasFDerivAt hc hg hs
  refine ⟨hd.differentiableAt, fun e v he hv ho => ?_⟩
  rw [hd.fderiv]
  exact jacobian_skew_trace hc (g x) h hm hmM hL hk he hv ho

end Derivative

section Weighted

variable {ι : Type*} [Fintype ι] {c L : ℝ} {p : ι → ℝ} {x : E}

/-- The clipped field `G` of equation (1). -/
def weightedField (p : ι → ℝ) (c : ℝ) (g : ι → E → E) (x : E) : E :=
  ∑ i, p i • clip c (g i x)

/-- T and W are linear in the operator. -/
theorem plane_weighted (p : ι → ℝ) (A : ι → E →L[ℝ] E) (e v : E) :
    T ⇑(∑ i, p i • A i) e v = ∑ i, p i * T (A i) e v ∧
    W ⇑(∑ i, p i • A i) e v = ∑ i, p i * W (A i) e v := by
  refine ⟨?_, ?_⟩ <;>
  simp only [T, W, sum_apply, smul_apply, inner_sum, real_inner_smul_right, mul_add, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- The derivative of `G` at a point off every seam is the weighted sum of sample derivatives. -/
theorem weightedField_hasFDerivAt (p : ι → ℝ) (hc : 0 < c) {g : ι → E → E}
    {g' : ι → E →L[ℝ] E} (hg : ∀ i, HasFDerivAt (g i) (g' i) x) (hs : ∀ i, ‖g i x‖ ≠ c) :
    HasFDerivAt (weightedField p c g)
      (∑ i, p i • if c < ‖g i x‖ then (clipDeriv c (g i x)).comp (g' i) else g' i) x :=
  HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (jacobian_hasFDerivAt hc (hg i) (hs i)).const_smul (p i)

/-- Equation (3) at a point off every seam. -/
theorem weightedField_skew_trace (hc : 0 < c) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    {g : ι → E → E} {g' : ι → E →L[ℝ] E} {m M : ι → ℝ} (hg : ∀ i, HasFDerivAt (g i) (g' i) x)
    (hs : ∀ i, ‖g i x‖ ≠ c) (hb : ∀ i, Bounds (g' i : E →ₗ[ℝ] E) (m i) (M i))
    (hm : ∀ i, 0 < m i) (hmM : ∀ i, m i ≤ M i) (hL : ∀ i, M i ≤ L)
    (hk : (∀ i, M i / m i ≤ K) ∨ finrank ℝ E = 2) :
    DifferentiableAt ℝ (weightedField p c g) x ∧
      ∀ e v : E, ‖e‖ = 1 → ‖v‖ = 1 → ⟪e, v⟫ = 0 →
        W (fderiv ℝ (weightedField p c g) x) e v ^ 2 ≤
          L * T (fderiv ℝ (weightedField p c g) x) e v := by
  have hd := weightedField_hasFDerivAt p hc hg hs
  refine ⟨hd.differentiableAt, fun e v he hv ho => ?_⟩
  rw [hd.fderiv, (plane_weighted p _ e v).1, (plane_weighted p _ e v).2]
  exact weighted_skew_trace p _ _ hp hp1 fun i =>
    jacobian_skew_trace hc (g i x) (hb i) (hm i) (hmM i) (hL i) (hk.imp (fun hk => hk i) id)
      he hv ho

end Weighted

section Seam

variable {g : E → E} {g' : E → E →L[ℝ] E} {m c : ℝ}

/-- A pointwise lower Hessian bound gives strong monotonicity of the gradient. -/
theorem monotone_strong (hg : ∀ x, HasFDerivAt g (g' x) x)
    (hlo : ∀ x v, m * ⟪v, v⟫ ≤ ⟪v, g' x v⟫) (x y : E) :
    m * ‖x - y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫ := by
  set d := x - y with hd
  have hφ (t : ℝ) : HasDerivAt (fun t : ℝ => ⟪g (y + t • d), d⟫) ⟪g' (y + t • d) d, d⟫ t := by
    have hγ : HasDerivAt (fun t : ℝ => y + t • d) d t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_add y
    simpa using ((hg (y + t • d)).comp_hasDerivAt t hγ).inner ℝ (hasDerivAt_const t d)
  obtain ⟨t, -, ht⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => ⟪g (y + t • d), d⟫)
    (fun t => ⟪g' (y + t • d) d, d⟫) zero_lt_one
    (fun t _ => (hφ t).continuousAt.continuousWithinAt) (fun t _ => hφ t)
  have h1 : y + (1 : ℝ) • d = x := by rw [one_smul, hd, add_sub_cancel]
  rw [h1, zero_smul, add_zero, sub_zero, div_one, ← inner_sub_left] at ht
  rw [← ht, ← real_inner_self_eq_norm_sq]
  exact (hlo _ d).trans_eq (real_inner_comm _ _)

/-- Strong monotonicity bounds the gradient difference from below. -/
theorem monotone_antilipschitz (hmono : ∀ x y, m * ‖x - y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫)
    (x y : E) : m * ‖x - y‖ ≤ ‖g x - g y‖ := by
  rcases (norm_nonneg (x - y)).eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact norm_nonneg _
  · have h2 := (hmono x y).trans (real_inner_le_norm _ _)
    rw [sq, ← mul_assoc] at h2
    exact le_of_mul_le_mul_right h2 h

/-- A strongly monotone map is injective. -/
theorem monotone_injective (hm : 0 < m)
    (hmono : ∀ x y, m * ‖x - y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫) : Function.Injective g := by
  intro x y hxy
  have h := monotone_antilipschitz hmono x y
  rw [hxy, sub_self, norm_zero] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h hm))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
  [μ.IsAddHaarMeasure]

/-- The clipping seam of a strongly convex loss is a null set. -/
theorem seam_null (hc : 0 < c) (hm : 0 < m) (hg : ∀ x, HasFDerivAt g (g' x) x)
    (hlo : ∀ x v, m * ⟪v, v⟫ ≤ ⟪v, g' x v⟫) : μ {x | ‖g x‖ = c} = 0 := by
  have hcont : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  have hs : MeasurableSet {x | ‖g x‖ = c} :=
    (isClosed_eq (continuous_norm.comp hcont) continuous_const).measurableSet
  have hd : ∀ x ∈ {x | ‖g x‖ = c}, HasFDerivWithinAt g (g' x) {x | ‖g x‖ = c} x :=
    fun x _ => (hg x).hasFDerivWithinAt
  have himg : μ (g '' {x | ‖g x‖ = c}) = 0 := by
    refine measure_mono_null ?_ (Measure.addHaar_sphere_of_ne_zero μ 0 hc.ne')
    rintro _ ⟨x, hx, rfl⟩
    exact mem_sphere_zero_iff_norm.mpr hx
  have hdet (x : E) : (g' x).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h0)
    have h1 := hlo x v
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv
    rw [hv, inner_zero_right] at h1
    exact hv0 (inner_self_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h1 hm)
      real_inner_self_nonneg))
  have hint := lintegral_abs_det_fderiv_eq_addHaar_image μ hs hd
    ((monotone_injective hm (monotone_strong hg hlo)).injOn)
  rw [himg, lintegral_eq_zero_iff' (aemeasurable_ofReal_abs_det_fderivWithin μ hs hd),
    Filter.EventuallyEq, ae_restrict_iff' hs] at hint
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hint] with x hx hxs
  have h0 := hx hxs
  simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero, abs_nonpos_iff] at h0
  exact hdet x h0

/-- Almost every point is off every seam. -/
theorem seam_ae {ι : Type*} [Fintype ι] {g : ι → E → E} {g' : ι → E → E →L[ℝ] E} {a : ι → ℝ}
    (hc : 0 < c) (ha : ∀ i, 0 < a i) (hg : ∀ i x, HasFDerivAt (g i) (g' i x) x)
    (hconv : ∀ i x v, a i * ⟪v, v⟫ ≤ ⟪v, g' i x v⟫) : ∀ᵐ x ∂μ, ∀ i, ‖g i x‖ ≠ c := by
  rw [ae_all_iff]
  intro i
  rw [ae_iff]
  simpa only [ne_eq, not_not] using seam_null μ hc (ha i) (hg i) (hconv i)

/-- Equation (3): for almost every point of `s`, W² ≤ LT for the derivative of `G` on every
orthonormal frame. -/
theorem weightedField_ae_skew_trace {ι : Type*} [Fintype ι] {p : ι → ℝ} {g : ι → E → E}
    {g' : ι → E → E →L[ℝ] E} {a : ι → ℝ} {m M : ι → E → ℝ} {s : Set E} {L : ℝ} (hc : 0 < c)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (hg : ∀ i x, HasFDerivAt (g i) (g' i x) x)
    (ha : ∀ i, 0 < a i) (hconv : ∀ i x v, a i * ⟪v, v⟫ ≤ ⟪v, g' i x v⟫)
    (hb : ∀ i, ∀ x ∈ s, Bounds (g' i x : E →ₗ[ℝ] E) (m i x) (M i x))
    (hm : ∀ i, ∀ x ∈ s, 0 < m i x) (hmM : ∀ i, ∀ x ∈ s, m i x ≤ M i x)
    (hL : ∀ i, ∀ x ∈ s, M i x ≤ L) (hk : (∀ i, ∀ x ∈ s, M i x / m i x ≤ K) ∨ finrank ℝ E = 2) :
    ∀ᵐ x ∂μ, x ∈ s → DifferentiableAt ℝ (weightedField p c g) x ∧
      ∀ e v : E, ‖e‖ = 1 → ‖v‖ = 1 → ⟪e, v⟫ = 0 →
        W (fderiv ℝ (weightedField p c g) x) e v ^ 2 ≤
          L * T (fderiv ℝ (weightedField p c g) x) e v := by
  filter_upwards [seam_ae μ hc ha hg hconv] with x hx hxs
  exact weightedField_skew_trace hc hp hp1 (fun i => hg i x) hx (fun i => hb i x hxs)
    (fun i => hm i x hxs) (fun i => hmM i x hxs) (fun i => hL i x hxs)
    (hk.imp (fun hk i => hk i x hxs) id)

/-- Equation (3) from the losses: for globally strongly convex C² losses, for almost every
point of `s`, W² ≤ LT for the derivative of `G` on every orthonormal frame. -/
theorem weightedField_ae_losses {ι : Type*} [Fintype ι] {p : ι → ℝ} {f : ι → E → ℝ}
    {a : ι → ℝ} {m M : ι → E → ℝ} {s : Set E} {L : ℝ} (hc : 0 < c) (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (hf : ∀ i, ContDiff ℝ 2 (f i)) (ha : ∀ i, 0 < a i)
    (hconv : ∀ i x v, a i * ⟪v, v⟫ ≤ fderiv ℝ (fderiv ℝ (f i)) x v v)
    (hlo : ∀ i, ∀ x ∈ s, ∀ v, m i x * ⟪v, v⟫ ≤ fderiv ℝ (fderiv ℝ (f i)) x v v)
    (hhi : ∀ i, ∀ x ∈ s, ∀ v, fderiv ℝ (fderiv ℝ (f i)) x v v ≤ M i x * ⟪v, v⟫)
    (hm : ∀ i, ∀ x ∈ s, 0 < m i x) (hmM : ∀ i, ∀ x ∈ s, m i x ≤ M i x)
    (hL : ∀ i, ∀ x ∈ s, M i x ≤ L) (hk : (∀ i, ∀ x ∈ s, M i x / m i x ≤ K) ∨ finrank ℝ E = 2) :
    ∀ᵐ x ∂μ, x ∈ s → DifferentiableAt ℝ (weightedField p c fun i => gradient (f i)) x ∧
      ∀ e v : E, ‖e‖ = 1 → ‖v‖ = 1 → ⟪e, v⟫ = 0 →
        W (fderiv ℝ (weightedField p c fun i => gradient (f i)) x) e v ^ 2 ≤
          L * T (fderiv ℝ (weightedField p c fun i => gradient (f i)) x) e v := by
  have hgr (i : ι) (x : E) := jacobian_gradient (hf i).contDiffAt (x := x)
  have hq (i : ι) (x v : E) :
      ⟪v, fderiv ℝ (gradient (f i)) x v⟫ = fderiv ℝ (fderiv ℝ (f i)) x v v := by
    rw [real_inner_comm]
    exact (hgr i x).2.1 v v
  refine weightedField_ae_skew_trace μ hc hp hp1 (fun i x => (hgr i x).1) ha
    (fun i x v => (hconv i x v).trans_eq (hq i x v).symm)
    (fun i x hx => ⟨(hgr i x).2.2, fun v => (hlo i x hx v).trans_eq (hq i x v).symm,
      fun v => (hq i x v).trans_le (hhi i x hx v)⟩) hm hmM hL hk

end Seam

section Line

open Filter Set
open scoped Topology

/-- In dimension one a periodic solution of an autonomous equation never passes a point where
the field is positive. -/
theorem monotone_periodic_pos {F : ℝ → ℝ} {γ : ℝ → ℝ} {P t₀ : ℝ} (hP : 0 < P)
    (hγ : ∀ t, HasDerivAt γ (F (γ t)) t) (hper : ∀ t, γ (t + P) = γ t) : F (γ t₀) ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hcont : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  set y := γ t₀
  -- Just after t₀ the solution lies strictly above y.
  have hright : ∀ᶠ r in 𝓝[>] t₀, 0 < slope γ t₀ r :=
    ((hγ t₀).tendsto_slope.mono_left (nhdsGT_le_nhdsNE t₀)).eventually (lt_mem_nhds hpos)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hright
  have hup (r : ℝ) (hr : r ∈ Ioo t₀ u) : y < γ r := by
    have h : 0 < slope γ t₀ r := hsub hr
    rw [slope_def_field] at h
    exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hr.1)).mp h)
  set a := min ((t₀ + u) / 2) (t₀ + P)
  have ha0 : t₀ < a := lt_min (by linarith [mem_Ioi.mp hu]) (by linarith)
  have hau : a < u := (min_le_left _ _).trans_lt (by linarith [mem_Ioi.mp hu])
  have haP : a ≤ t₀ + P := min_le_right _ _
  set S := Icc a (t₀ + P) ∩ {s | γ s ≤ y}
  have hS : IsClosed S := isClosed_Icc.inter (isClosed_le hcont continuous_const)
  have hne : S.Nonempty := ⟨t₀ + P, ⟨haP, le_rfl⟩, (hper t₀).le⟩
  have hbdd : BddBelow S := ⟨a, fun s hs => hs.1.1⟩
  have hs0 := hS.csInf_mem hne hbdd
  set s₀ := sInf S
  have hs0a : a ≤ s₀ := hs0.1.1
  -- Before its first return to y the solution stays strictly above y.
  have habove (r : ℝ) (hr : r ∈ Ioo t₀ s₀) : y < γ r := by
    rcases lt_or_ge r a with hra | hra
    · exact hup r ⟨hr.1, hra.trans hau⟩
    · by_contra hle
      push Not at hle
      exact (csInf_le hbdd ⟨⟨hra, hr.2.le.trans hs0.1.2⟩, hle⟩).not_gt hr.2
  have hev : ∀ᶠ r in 𝓝[<] s₀, r ∈ Ioo t₀ s₀ := Ioo_mem_nhdsLT (ha0.trans_le hs0a)
  have hys : γ s₀ = y := le_antisymm hs0.2
    (ge_of_tendsto ((hcont.tendsto s₀).mono_left nhdsWithin_le_nhds)
      (hev.mono fun r hr => (habove r hr).le))
  have hleft : F (γ s₀) ≤ 0 := by
    refine le_of_tendsto ((hγ s₀).tendsto_slope.mono_left (nhdsLT_le_nhdsNE s₀))
      (hev.mono fun r hr => ?_)
    rw [slope_def_field]
    exact div_nonpos_of_nonneg_of_nonpos (by linarith [habove r hr]) (by linarith [hr.2])
  rw [hys] at hleft
  exact hleft.not_gt hpos

/-- Section 2.2, case d = 1: every periodic solution of an autonomous scalar equation is
constant. -/
theorem monotone_periodic_const {F : ℝ → ℝ} {γ : ℝ → ℝ} {P : ℝ} (hP : 0 < P)
    (hγ : ∀ t, HasDerivAt γ (F (γ t)) t) (hper : ∀ t, γ (t + P) = γ t) (t : ℝ) :
    γ t = γ 0 := by
  have hz (s : ℝ) : F (γ s) = 0 := by
    refine le_antisymm (monotone_periodic_pos hP hγ hper) ?_
    have h := monotone_periodic_pos (F := fun z => -F (-z)) (γ := fun r => -γ r) (t₀ := s) hP
      (fun r => by simpa only [neg_neg] using (hγ r).fun_neg) (fun r => by simp only [hper r])
    simpa using h
  exact is_const_of_deriv_eq_zero (fun s => (hγ s).differentiableAt)
    (fun s => by rw [(hγ s).deriv, hz s]) t 0

end Line

section Inward

variable {c m : ℝ} {g : E → E}

/-- Clipping multiplies a vector by a scalar in (0, 1]. -/
theorem clip_scalar (hc : 0 < c) (g : E) : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ clip c g = t • g :=
  ⟨c / max c ‖g‖, div_pos hc (hc.trans_le (le_max_left _ _)),
    (div_le_one (hc.trans_le (le_max_left _ _))).mpr (le_max_left _ _), rfl⟩

/-- The radial estimate xᵀ∇f(x) ≥ m‖x‖² − ‖x‖‖∇f(0)‖ of Section 2.2. -/
theorem inward_sample (hmono : ∀ x y, m * ‖x - y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫) (x : E) :
    m * ‖x‖ ^ 2 - ‖x‖ * ‖g 0‖ ≤ ⟪x, g x⟫ := by
  have h1 := hmono x 0
  rw [sub_zero, inner_sub_left] at h1
  have h2 : -(‖g 0‖ * ‖x‖) ≤ ⟪g 0, x⟫ := (abs_le.mp (abs_real_inner_le_norm (g 0) x)).1
  rw [real_inner_comm, mul_comm ‖x‖]
  linarith

/-- Outside a ball of radius R₀ the clipped field points outward, so −G points strictly inward
on every sphere of radius at least R₀ centred at 0. -/
theorem inward_field {ι : Type*} [Fintype ι] {p : ι → ℝ} {g : ι → E → E} {m : ι → ℝ}
    (hc : 0 < c) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (hm : ∀ i, 0 < m i)
    (hmono : ∀ i x y, m i * ‖x - y‖ ^ 2 ≤ ⟪g i x - g i y, x - y⟫) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ x : E, R₀ ≤ ‖x‖ → 0 < ⟪x, weightedField p c g x⟫ := by
  have hnn : ∀ j ∈ Finset.univ, 0 ≤ ‖g j 0‖ / m j :=
    fun j _ => div_nonneg (norm_nonneg _) (hm j).le
  refine ⟨1 + ∑ i, ‖g i 0‖ / m i, by linarith [Finset.sum_nonneg hnn], fun x hx => ?_⟩
  have hi (i : ι) : 0 < ⟪x, clip c (g i x)⟫ := by
    have hR : ‖g i 0‖ / m i < ‖x‖ := by
      linarith [Finset.single_le_sum hnn (Finset.mem_univ i)]
    have hx0 : 0 < ‖x‖ := (hnn i (Finset.mem_univ i)).trans_lt hR
    have h1 : ‖g i 0‖ < m i * ‖x‖ := by rwa [div_lt_iff₀ (hm i), mul_comm] at hR
    have h3 : 0 < ⟪x, g i x⟫ := by
      nlinarith [inward_sample (hmono i) x, mul_pos hx0 (sub_pos.mpr h1)]
    obtain ⟨t, ht, -, hct⟩ := clip_scalar hc (g i x)
    rw [hct, real_inner_smul_right]
    exact mul_pos ht h3
  obtain ⟨j, hj⟩ : ∃ j, 0 < p j := by
    by_contra hneg
    simp only [not_exists, not_lt] at hneg
    linarith [Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) => hneg i]
  rw [weightedField, inner_sum]
  simp only [real_inner_smul_right]
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hp i) (hi i).le)
    ⟨j, Finset.mem_univ j, mul_pos hj (hi j)⟩

/-- Clipping is the metric projection onto the closed ball of radius c. -/
theorem clip_variational (hc : 0 < c) (g z : E) (hz : ‖z‖ ≤ c) :
    ⟪g - clip c g, z - clip c g⟫ ≤ 0 := by
  rcases le_total ‖g‖ c with h | h
  · rw [clip_of_le hc h, sub_self, inner_zero_left]
  · have hn : 0 < ‖g‖ := hc.trans_le h
    have e1 : g - (c / ‖g‖) • g = (1 - c / ‖g‖) • g := by rw [sub_smul, one_smul]
    rw [clip_of_ge h, e1, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    have h1 : 0 ≤ 1 - c / ‖g‖ := sub_nonneg.mpr ((div_le_one hn).mpr h)
    have h2 : ⟪g, z⟫ ≤ ‖g‖ * c :=
      (real_inner_le_norm g z).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg g))
    have h3 : c / ‖g‖ * ‖g‖ ^ 2 = ‖g‖ * c := by
      field_simp
    rw [h3]
    exact mul_nonpos_of_nonneg_of_nonpos h1 (by linarith)

/-- Clipping is firmly nonexpansive. -/
theorem clip_firm (hc : 0 < c) (a b : E) :
    ‖clip c a - clip c b‖ ^ 2 ≤ ⟪a - b, clip c a - clip c b⟫ := by
  have h1 := clip_variational hc a (clip c b) (clip_norm_le hc.le b)
  have h2 := clip_variational hc b (clip c a) (clip_norm_le hc.le a)
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right] at h1 h2 ⊢
  linarith

/-- Clipping is 1-Lipschitz. -/
theorem clip_lipschitz (hc : 0 < c) : LipschitzWith 1 (clip c : E → E) := by
  refine LipschitzWith.mk_one fun a b => ?_
  rw [dist_eq_norm, dist_eq_norm]
  have h := (clip_firm hc a b).trans (real_inner_le_norm _ _)
  rcases (norm_nonneg (clip c a - clip c b)).eq_or_lt with h0 | h0
  · rw [← h0]
    exact norm_nonneg _
  · rw [sq] at h
    exact le_of_mul_le_mul_right h h0

variable {ι : Type*} [Fintype ι] {p : ι → ℝ}

/-- The clipped field is bounded by c. -/
theorem weightedField_norm_le (hc : 0 < c) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (g : ι → E → E) (x : E) : ‖weightedField p c g x‖ ≤ c :=
  calc ‖∑ i, p i • clip c (g i x)‖
      ≤ ∑ i, ‖p i • clip c (g i x)‖ := norm_sum_le _ _
    _ ≤ ∑ i, p i * c := Finset.sum_le_sum fun i _ => by
        rw [norm_smul, Real.norm_of_nonneg (hp i)]
        exact mul_le_mul_of_nonneg_left (clip_norm_le hc.le _) (hp i)
    _ = c := by rw [← Finset.sum_mul, hp1, one_mul]

/-- On a set where every gradient is k-Lipschitz, the clipped field is k-Lipschitz. -/
theorem weightedField_lipschitzOn (hc : 0 < c) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    {g : ι → E → E} {s : Set E} {k : NNReal} (hg : ∀ i, LipschitzOnWith k (g i) s) :
    LipschitzOnWith k (weightedField p c g) s := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [dist_eq_norm, weightedField, weightedField, ← Finset.sum_sub_distrib]
  calc ‖∑ i, (p i • clip c (g i x) - p i • clip c (g i y))‖
      ≤ ∑ i, ‖p i • clip c (g i x) - p i • clip c (g i y)‖ := norm_sum_le _ _
    _ ≤ ∑ i, p i * (k * dist x y) := Finset.sum_le_sum fun i _ => by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hp i), ← dist_eq_norm]
        refine mul_le_mul_of_nonneg_left ?_ (hp i)
        refine ((clip_lipschitz hc).dist_le_mul _ _).trans ?_
        rw [NNReal.coe_one, one_mul]
        exact (hg i).dist_le_mul x hx y hy
    _ = k * dist x y := by rw [← Finset.sum_mul, hp1, one_mul]

/-- Locally Lipschitz gradients give a locally Lipschitz clipped field. -/
theorem weightedField_locallyLipschitz (hc : 0 < c) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    {g : ι → E → E} (hg : ∀ i, LocallyLipschitz (g i)) :
    LocallyLipschitz (weightedField p c g) := by
  intro x
  choose k t ht hk using fun i => hg i x
  refine ⟨∑ i, k i, ⋂ i, t i, Filter.iInter_mem.mpr ht,
    weightedField_lipschitzOn hc hp hp1 fun i => ((hk i).mono (Set.iInter_subset _ i)).weaken ?_⟩
  exact Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i)

/-- On a convex set where every Hessian has operator norm at most k, the clipped field is
k-Lipschitz. -/
theorem local_lipschitz_hessian (hc : 0 < c) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    {g : ι → E → E} {g' : ι → E → E →L[ℝ] E} {s : Set E} {k : NNReal} (hs : Convex ℝ s)
    (hg : ∀ i, ∀ x ∈ s, HasFDerivWithinAt (g i) (g' i x) s x)
    (hk : ∀ i, ∀ x ∈ s, ‖g' i x‖₊ ≤ k) : LipschitzOnWith k (weightedField p c g) s :=
  weightedField_lipschitzOn hc hp hp1 fun i =>
    hs.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le (hg i) (hk i)

/-- Section 1.1: with C¹ gradients the clipped field is locally Lipschitz and bounded by c. -/
theorem local_lipschitz (hc : 0 < c) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    {g : ι → E → E} (hg : ∀ i, ContDiff ℝ 1 (g i)) :
    LocallyLipschitz (weightedField p c g) ∧ ∀ x, ‖weightedField p c g x‖ ≤ c :=
  ⟨weightedField_locallyLipschitz hc hp hp1 fun i => (hg i).locallyLipschitz,
    weightedField_norm_le hc hp hp1 g⟩

end Inward

end Clipping
