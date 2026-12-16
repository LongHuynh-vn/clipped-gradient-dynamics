module

public import Clipping.DynamicsOrbit

@[expose] public section
noncomputable section
namespace Clipping
open Matrix WithLp Set Filter NormedSpace
open scoped Topology NNReal Matrix.Norms.L2Operator

/-- The vertical unit vector e₃. -/
def verticalDir : Coord := ![0, 0, 1]

/-- The horizontal part (x₁, x₂, 0) of a point. -/
def planarPart (x : Coord) : Coord := ![x 0, x 1, 0]

/-- The vertical rate λ(x): the average over the eight frames of the vertical diagonal entry of
(I - v vᵀ) H_η divided by ‖g‖, where g is the unrotated gradient and v = g / ‖g‖. -/
def verticalRate (η : ℝ) (x : Coord) : ℝ :=
  (1 / 8) * ∑ p : Frame, vertical η (normalize (gradient η seed (toLp 2 ((frame p)ᵀ *ᵥ x)))) /
    ‖gradient η seed (toLp 2 ((frame p)ᵀ *ᵥ x))‖

/-- The squared Euclidean length is the dot product. -/
theorem length3_sq (x : Coord) : length3 x ^ 2 = x ⬝ᵥ x := by
  rw [length3, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp

/-- Each frame fixes the vertical axis up to sign: (U)ᵀ e₃ = d e₃ and (U z)₃ = d z₃ with
d² = 1. -/
theorem frame_axis (p : Frame) :
    ∃ d : ℝ, d ^ 2 = 1 ∧ (frame p)ᵀ *ᵥ verticalDir = d • verticalDir ∧
      ∀ z : Coord, (frame p *ᵥ z) 2 = d * z 2 := by
  obtain ⟨j, k⟩ := p
  refine ⟨![1, -1] k, ?_, ?_, fun z => ?_⟩
  · fin_cases k <;> norm_num
  · funext i
    fin_cases j <;> fin_cases k <;> fin_cases i <;>
      simp [frame, U, verticalDir, mulVec, dotProduct, Fin.sum_univ_three]
  · fin_cases j <;> fin_cases k <;>
      simp [frame, U, mulVec, dotProduct, Fin.sum_univ_three]

/-- A sample gradient is the rotated copy of the unrotated gradient g = u + H_η Uᵀ x, and the two
have the same length. -/
theorem sample_gradient (η : ℝ) (p : Frame) (x : Coord) :
    sampleGrad η p x = frame p *ᵥ (gradient η seed (toLp 2 ((frame p)ᵀ *ᵥ x))).ofLp ∧
    length3 (sampleGrad η p x) = ‖gradient η seed (toLp 2 ((frame p)ᵀ *ᵥ x))‖ := by
  have h : sampleGrad η p x = frame p *ᵥ (gradient η seed (toLp 2 ((frame p)ᵀ *ᵥ x))).ofLp := by
    simp [sampleGrad, gradient, real_extension]
  refine ⟨h, ?_⟩
  rw [h, frame_length]
  rfl

/-- Derivative of the third component of g / ‖g‖ along a line g + s w, at s = 0. -/
theorem normalize_line {g w : Coord} (hg : length3 g ≠ 0) :
    HasDerivAt (fun s : ℝ => (length3 (g + s • w))⁻¹ * (g + s • w) 2)
      ((w 2 - g 2 * (g ⬝ᵥ w) / length3 g ^ 2) / length3 g) 0 := by
  have hq : ∀ s : ℝ, (g + s • w) ⬝ᵥ (g + s • w) =
      g ⬝ᵥ g + 2 * (g ⬝ᵥ w) * s + (w ⬝ᵥ w) * s ^ 2 := by
    intro s
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm w g]
    ring
  have hl : ∀ y : Coord, length3 y = √(y ⬝ᵥ y) := fun y => by
    rw [← length3_sq, Real.sqrt_sq (show 0 ≤ length3 y from norm_nonneg _)]
  have hpos : 0 < g ⬝ᵥ g := by
    rw [← length3_sq]
    exact pow_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg)) 2
  have h1 : HasDerivAt (fun s : ℝ => g ⬝ᵥ g + 2 * (g ⬝ᵥ w) * s + (w ⬝ᵥ w) * s ^ 2)
      (2 * (g ⬝ᵥ w)) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).const_mul (2 * (g ⬝ᵥ w))).const_add (g ⬝ᵥ g)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (w ⬝ᵥ w))
    convert h using 1
    · funext s
      simp
    · simp
  have h2 := h1.sqrt (by simpa using hpos.ne')
  have h3 := h2.fun_inv (by simpa using (Real.sqrt_pos.mpr hpos).ne')
  have h4 : HasDerivAt (fun s : ℝ => (g + s • w) 2) (w 2) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).mul_const (w 2)).const_add (g 2)
    convert h using 1
    · funext s
      simp
    · simp
  have h5 := h3.mul h4
  have hfun : (fun s : ℝ => (length3 (g + s • w))⁻¹ * (g + s • w) 2) =
      fun s => (√(g ⬝ᵥ g + 2 * (g ⬝ᵥ w) * s + (w ⬝ᵥ w) * s ^ 2))⁻¹ * (g + s • w) 2 := by
    funext s
    rw [hl, hq]
  rw [hfun]
  convert h5 using 1
  have hs : 0 < √(g ⬝ᵥ g) := Real.sqrt_pos.mpr hpos
  have hsq : √(g ⬝ᵥ g) ^ 2 = g ⬝ᵥ g := Real.sq_sqrt hpos.le
  simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_smul, Pi.add_apply, Pi.zero_apply, hl g]
  field_simp
  rw [hsq]
  ring

/-- The vertical diagonal entry of (I - v vᵀ) H_η for v = z / ‖z‖, written out:
(H e₃)₃ - z₃ ⟪z, H e₃⟫ / ‖z‖². -/
theorem vertical_formula (η : ℝ) (z : Coord) :
    vertical η (normalize (toLp 2 z)) =
      (H η *ᵥ verticalDir) 2 - z 2 * (z ⬝ᵥ (H η *ᵥ verticalDir)) / length3 z ^ 2 := by
  have hn : normalize (toLp 2 z : V ℝ) = toLp 2 ((length3 z)⁻¹ • z) := by
    rw [NormedSpace.normalize, toLp_smul]
    rfl
  rw [vertical, hn, proj]
  simp [Matrix.mul_apply, Fin.sum_univ_three, vecMulVec_apply, Matrix.one_apply, mulVec,
    dotProduct, verticalDir]
  ring

/-- The frames are orthogonal: they preserve the dot product. -/
theorem frame_dot (p : Frame) (u v : Coord) : (frame p *ᵥ u) ⬝ᵥ (frame p *ᵥ v) = u ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, frame, frame_orthogonal,
    one_mulVec]

/-- Proposition 3, vertical variation: on the saturated ball, the third component of the unit
field has derivative -λ(x) in the direction e₃. -/
theorem unit_vertical_deriv {η : ℝ} (hη : 0 ≤ η) (hc : η ≤ cap) {x : Coord}
    (hx : length3 x ≤ η) :
    HasDerivAt (fun s : ℝ => unitField η (x + s • verticalDir) 2) (-verticalRate η x) 0 := by
  have hF : ∀ y, unitField η y 2 =
      (-1 / 8) * ∑ p : Frame, (length3 (sampleGrad η p y))⁻¹ * sampleGrad η p y 2 := by
    intro y
    simp [unitField, descent, Finset.sum_apply]
  have hline : ∀ (p : Frame) (s : ℝ), sampleGrad η p (x + s • verticalDir) =
      sampleGrad η p x + s • (frame p *ᵥ (H η *ᵥ ((frame p)ᵀ *ᵥ verticalDir))) := by
    intro p s
    simp only [sampleGrad, mulVec_add, mulVec_smul]
    abel
  have hterm : ∀ p : Frame, HasDerivAt (fun s : ℝ =>
      (length3 (sampleGrad η p (x + s • verticalDir)))⁻¹ *
        sampleGrad η p (x + s • verticalDir) 2)
      (vertical η (normalize (gradient η seed (toLp 2 ((frame p)ᵀ *ᵥ x)))) /
        ‖gradient η seed (toLp 2 ((frame p)ᵀ *ᵥ x))‖) 0 := by
    intro p
    have hsat := all_saturated hη hc x hx p
    simp only [hline]
    refine (normalize_line (w := frame p *ᵥ (H η *ᵥ ((frame p)ᵀ *ᵥ verticalDir)))
      (by linarith)).congr_deriv ?_
    obtain ⟨d, hd2, hdT, hd⟩ := frame_axis p
    obtain ⟨hs1, hs2⟩ := sample_gradient η p x
    generalize hz : (gradient η seed (toLp 2 ((frame p)ᵀ *ᵥ x))) = gz at hs1 hs2
    rw [← hs2, hs1, frame_length, show gz = toLp 2 gz.ofLp from rfl, vertical_formula, hdT,
      mulVec_smul, frame_dot, hd, hd]
    simp only [Pi.smul_apply, smul_eq_mul, dotProduct_smul]
    generalize gz.ofLp = z
    have hd2' : d * d = 1 := by rw [← sq]; exact hd2
    congr 1
    linear_combination ((H η *ᵥ verticalDir) 2 -
      z 2 * (z ⬝ᵥ (H η *ᵥ verticalDir)) / length3 z ^ 2) * hd2'
  have hsum := (HasDerivAt.fun_sum (u := Finset.univ) fun p _ => hterm p).const_mul (-1 / 8)
  convert hsum using 1
  · funext s
    rw [hF]
  · rw [verticalRate]
    ring

/-- Section 3.3, last paragraph of the proof of Proposition 3: on the saturated ball the vertical
rate is at least (a² - (44·11 + 2) η) / (1 + 11 η), which exceeds 4 for η ≤ 10⁻¹⁰. -/
theorem vertical_rate_bound {η : ℝ} (hη : 0 ≤ η) (hc : η ≤ cap) {x : Coord}
    (hx : length3 x ≤ η) :
    (a^2 - (44 * 11 + 2) * η) / (1 + 11 * η) ≤ verticalRate η x ∧ 4 < verticalRate η x := by
  have hterm : ∀ p : Frame, (a^2 - (44 * 11 + 2) * η) / (1 + 11 * η) ≤
      vertical η (normalize (gradient η seed (toLp 2 ((frame p)ᵀ *ᵥ x)))) /
        ‖gradient η seed (toLp 2 ((frame p)ᵀ *ᵥ x))‖ := by
    intro p
    have ho : frame p * (frame p)ᵀ = 1 :=
      (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp (frame_orthogonal p.1 p.2)
    generalize hy : (toLp 2 ((frame p)ᵀ *ᵥ x) : V ℝ) = y
    have hy' : ‖y‖ ≤ η := by
      rw [← hy]
      change length3 ((frame p)ᵀ *ᵥ x) ≤ η
      rw [← frame_length p, mulVec_mulVec, ho, one_mulVec]
      exact hx
    obtain ⟨hpos, hlow, -⟩ := vertical_contraction hη hc y hy'
    obtain ⟨hg, hs, -, -⟩ := real_normalization hη hc y hy'
    have hup : ‖gradient η seed y‖ ≤ 1 + 11 * η := by
      have h := norm_le_insert' (gradient η seed y) seed
      rw [unit_seed.1] at h
      linarith
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    nlinarith
  have hsum := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => hterm p
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hcard : (Fintype.card Frame : ℝ) = 8 := by simp
  rw [hcard] at hsum
  have h1 : (a^2 - (44 * 11 + 2) * η) / (1 + 11 * η) ≤ verticalRate η x := by
    rw [verticalRate]
    linarith
  refine ⟨h1, lt_of_lt_of_le ?_ h1⟩
  rw [lt_div_iff₀ (by positivity), a_sq]
  have := sqrt_two_bounds.1
  unfold cap at hc
  nlinarith

/-- The unit field is smooth at every point where no sample gradient vanishes; in particular on
the saturated ball. -/
theorem unit_contDiffAt {η : ℝ} {x : Coord} (hx : ∀ p, length3 (sampleGrad η p x) ≠ 0)
    {n : WithTop ℕ∞} : ContDiffAt ℝ n (unitField η) x := by
  have hA : ∀ p, ContDiff ℝ n (sampleGrad η p) := by
    intro p
    obtain ⟨A, hA⟩ : ∃ A : Coord →L[ℝ] Coord, ∀ y, A y = (frame p * (H η * (frame p)ᵀ)) *ᵥ y :=
      ⟨LinearMap.toContinuousLinearMap (Matrix.mulVecLin _), fun y => rfl⟩
    have he : sampleGrad η p = fun y => frame p *ᵥ seed.ofLp + A y := by
      funext y
      rw [hA, sampleGrad, mulVec_add, ← mulVec_mulVec, ← mulVec_mulVec]
    rw [he]
    exact contDiff_const.add A.contDiff
  obtain ⟨L, hL⟩ : ∃ L : Coord ≃L[ℝ] V ℝ, ⇑L = toLp 2 :=
    ⟨(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm, rfl⟩
  have hl : ∀ p, ContDiffAt ℝ n (fun y => length3 (sampleGrad η p y)) x := by
    intro p
    have he : (fun y => length3 (sampleGrad η p y)) = fun y => ‖L (sampleGrad η p y)‖ := by
      funext y
      rw [hL]
      rfl
    rw [he]
    refine ContDiffAt.norm ℝ (L.contDiff.comp (hA p)).contDiffAt ?_
    rw [hL]
    exact norm_ne_zero_iff.mp (hx p)
  unfold unitField descent
  exact (ContDiffAt.sum fun p _ => ((hl p).inv (hx p)).smul (hA p).contDiffAt).const_smul _

/-- Section 3.3, block form of the derivative on the plane: at a point x of the saturated ball
with x₃ = 0, the derivative of the unit field maps the plane x₃ = 0 into itself and maps e₃ to
-λ(x) e₃. The reflection S gives the block form. -/
theorem unit_block {η : ℝ} (hη : 0 ≤ η) (hc : η ≤ cap) {x : Coord} (hx2 : x 2 = 0)
    (hx : length3 x ≤ η) :
    HasFDerivAt (unitField η) (fderiv ℝ (unitField η) x) x ∧
    (∀ v : Coord, v 2 = 0 → fderiv ℝ (unitField η) x v 2 = 0) ∧
    fderiv ℝ (unitField η) x verticalDir = -verticalRate η x • verticalDir := by
  have hsat : ∀ p, length3 (sampleGrad η p x) ≠ 0 := fun p =>
    (lt_trans (by norm_num) (all_saturated hη hc x hx p)).ne'
  have hd : HasFDerivAt (unitField η) (fderiv ℝ (unitField η) x) x :=
    ((unit_contDiffAt (n := 1) hsat).differentiableAt one_ne_zero).hasFDerivAt
  have hcomp : ∀ (v : Coord) (i : Fin 3), HasDerivAt (fun s : ℝ => unitField η (x + s • v) i)
      (fderiv ℝ (unitField η) x v i) 0 := by
    intro v i
    have hl : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    exact hasDerivAt_pi.1 (hd.comp_hasDerivAt_of_eq 0 hl (by simp)) i
  have hf (w : Coord) : frame (0, 1) *ᵥ w = ![w 0, w 1, -w 2] := by
    funext i
    fin_cases i <;> simp [frame, U, mulVec] <;> rfl
  refine ⟨hd, fun v hv => ?_, ?_⟩
  · have hz : (fun s : ℝ => unitField η (x + s • v) 2) = fun _ => 0 := by
      funext s
      exact horizontal_field _ η _ (by simp [hx2, hv])
    have h := hcomp v 2
    rw [hz] at h
    exact h.unique (hasDerivAt_const 0 0)
  · have hS : ∀ s : ℝ, unitField η (x + (-s) • verticalDir) =
        frame (0, 1) *ᵥ unitField η (x + s • verticalDir) := by
      intro s
      rw [← unit_equivariant, hf]
      congr 1
      funext i
      fin_cases i <;> simp [verticalDir, hx2]
    have heven : ∀ i : Fin 3, i ≠ 2 → fderiv ℝ (unitField η) x verticalDir i = 0 := by
      intro i hi
      have h2 := (hcomp verticalDir i).comp_of_eq 0 (hasDerivAt_neg (x := (0 : ℝ))) (by simp)
      have he : ((fun s : ℝ => unitField η (x + s • verticalDir) i) ∘ Neg.neg) =
          fun s : ℝ => unitField η (x + s • verticalDir) i := by
        funext s
        simp only [Function.comp_apply]
        rw [show -s = (-s) by rfl, hS, hf]
        fin_cases i
        · rfl
        · rfl
        · exact absurd rfl hi
      rw [he] at h2
      have := h2.unique (hcomp verticalDir i)
      linarith
    have hv := (hcomp verticalDir 2).unique (unit_vertical_deriv hη hc hx)
    funext i
    fin_cases i
    · simpa [verticalDir] using heven 0 (by decide)
    · simpa [verticalDir] using heven 1 (by decide)
    · simpa [verticalDir] using hv

/-- A point is its horizontal part plus x₃ e₃. -/
theorem planar_split (x : Coord) : planarPart x + x 2 • verticalDir = x := by
  funext i
  fin_cases i <;> simp [planarPart, verticalDir]

/-- Nonlinear vertical contraction: on the saturated ball, x₃ F₃(x) ≤ -4 x₃². The third
component vanishes on the plane and decreases at rate at least 4 along every vertical segment
of the ball. -/
theorem unit_vertical_sign {η : ℝ} (hη : 0 ≤ η) (hc : η ≤ cap) {x : Coord}
    (hx : length3 x ≤ η) : x 2 * unitField η x 2 ≤ -4 * x 2 ^ 2 := by
  have hsq : ∀ s : ℝ, length3 (planarPart x + s • verticalDir) ^ 2 = x 0 ^ 2 + x 1 ^ 2 + s ^ 2 :=
    fun s => by
      rw [length3_sq]
      simp [planarPart, verticalDir, dotProduct, Fin.sum_univ_three]
      ring
  have hlen : ∀ s : ℝ, |s| ≤ |x 2| → length3 (planarPart x + s • verticalDir) ≤ η := by
    intro s hs
    have h1 := hsq s
    have h2 := hsq (x 2)
    rw [planar_split] at h2
    have h3 : s ^ 2 ≤ x 2 ^ 2 := sq_le_sq.mpr hs
    have h4 : length3 (planarPart x + s • verticalDir) ^ 2 ≤ η ^ 2 := by
      nlinarith [pow_le_pow_left₀ (show 0 ≤ length3 x from norm_nonneg _) hx 2]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hη two_ne_zero).mp h4
  set h : ℝ → ℝ := fun s => unitField η (planarPart x + s • verticalDir) 2 with hh
  have hderiv : ∀ s : ℝ, |s| ≤ |x 2| →
      HasDerivAt h (-verticalRate η (planarPart x + s • verticalDir)) s := by
    intro s hs
    have h1 := (unit_vertical_deriv hη hc (hlen s hs)).comp_of_eq s
      ((hasDerivAt_id s).sub_const s) (by simp)
    convert h1 using 1
    · funext t
      simp only [hh, Function.comp_apply, id_eq, add_assoc, ← add_smul, add_sub_cancel]
    · simp
  have h0 : h 0 = 0 := horizontal_field _ η _ (by simp [planarPart])
  have hx' : h (x 2) = unitField η x 2 := by simp only [hh, planar_split]
  have hcont : ContinuousOn h (Icc (-|x 2|) |x 2|) := fun s hs =>
    (hderiv s (abs_le.mpr hs)).continuousAt.continuousWithinAt
  rcases lt_trichotomy (x 2) 0 with hneg | hzero | hpos
  · obtain ⟨s, hs, hsd⟩ := exists_hasDerivAt_eq_slope h
      (fun s => -verticalRate η (planarPart x + s • verticalDir)) hneg
      (hcont.mono (Icc_subset_Icc (by rw [abs_of_neg hneg, neg_neg]) (abs_nonneg _)))
      (fun s hs => hderiv s
        (by rw [abs_of_neg hneg, abs_le]; constructor <;> linarith [hs.1, hs.2]))
    have hb := (vertical_rate_bound hη hc
      (hlen s (by rw [abs_of_neg hneg, abs_le]; constructor <;> linarith [hs.1, hs.2]))).2
    rw [h0, hx', eq_div_iff (by linarith)] at hsd
    nlinarith
  · simp [hzero]
  · obtain ⟨s, hs, hsd⟩ := exists_hasDerivAt_eq_slope h
      (fun s => -verticalRate η (planarPart x + s • verticalDir)) hpos
      (hcont.mono (Icc_subset_Icc (by rw [abs_of_pos hpos]; linarith) (by rw [abs_of_pos hpos])))
      (fun s hs => hderiv s
        (by rw [abs_of_pos hpos, abs_le]; constructor <;> linarith [hs.1, hs.2]))
    have hb := (vertical_rate_bound hη hc
      (hlen s (by rw [abs_of_pos hpos, abs_le]; constructor <;> linarith [hs.1, hs.2]))).2
    rw [h0, hx', eq_div_iff (by linarith)] at hsd
    nlinarith

/-- On the saturated ball the vertical rate is minus the vertical diagonal entry of the derivative
of the unit field. -/
theorem vertical_rate_fderiv {η : ℝ} (hη : 0 ≤ η) (hc : η ≤ cap) {x : Coord}
    (hx : length3 x ≤ η) :
    verticalRate η x = -(fderiv ℝ (unitField η) x verticalDir 2) := by
  have hsat : ∀ p, length3 (sampleGrad η p x) ≠ 0 := fun p =>
    (lt_trans (by norm_num) (all_saturated hη hc x hx p)).ne'
  have hd : HasFDerivAt (unitField η) (fderiv ℝ (unitField η) x) x :=
    ((unit_contDiffAt (n := 1) hsat).differentiableAt one_ne_zero).hasFDerivAt
  have hl : HasDerivAt (fun s : ℝ => x + s • verticalDir) verticalDir 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const verticalDir).const_add x
  have h := hasDerivAt_pi.1 (hd.comp_hasDerivAt_of_eq 0 hl (by simp)) 2
  have := h.unique (unit_vertical_deriv hη hc hx)
  linarith

/-- The Euclidean length is continuous. -/
theorem length3_continuous : Continuous length3 :=
  continuous_norm.comp (PiLp.continuous_toLp 2 _)

/-- The vertical rate is continuous on the saturated ball. -/
theorem vertical_rate_continuousOn {η : ℝ} (hη : 0 ≤ η) (hc : η ≤ cap) :
    ContinuousOn (verticalRate η) {x | length3 x ≤ η} := by
  intro x hx
  have hsat : ∀ p, length3 (sampleGrad η p x) ≠ 0 := fun p =>
    (lt_trans (by norm_num) (all_saturated hη hc x hx p)).ne'
  have hd : ContinuousAt (fderiv ℝ (unitField η)) x :=
    ((unit_contDiffAt (n := 2) hsat).fderiv_right (m := 1) (by norm_num)).continuousAt
  have hf : ContinuousAt (fun y => -(fderiv ℝ (unitField η) y verticalDir 2)) x :=
    ((continuous_apply 2).continuousAt.comp (hd.clm_apply continuousAt_const)).neg
  exact hf.continuousWithinAt.congr (fun y hy => vertical_rate_fderiv hη hc hy)
    (vertical_rate_fderiv hη hc hx)

/-- Every gradient is saturated on the larger ball ‖x‖ ≤ 2η as well: its length exceeds 1/2. -/
theorem wide_saturated {η : ℝ} (hη : 0 ≤ η) (hc : η ≤ cap) (x : Coord)
    (hx : length3 x ≤ 2 * η) (p : Frame) : 1 / 2 < length3 (sampleGrad η p x) := by
  have ho : frame p * (frame p)ᵀ = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp (frame_orthogonal p.1 p.2)
  have hz : ‖η‖ ≤ 1 / 48 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hη]
    unfold cap at hc
    linarith
  rw [(sample_gradient η p x).2]
  generalize hy : (toLp 2 ((frame p)ᵀ *ᵥ x) : V ℝ) = y
  have hy' : ‖y‖ ≤ 2 * η := by
    rw [← hy]
    change length3 ((frame p)ᵀ *ᵥ x) ≤ 2 * η
    rw [← frame_length p, mulVec_mulVec, ho, one_mulVec]
    exact hx
  have hg := gradient_deviation hz seed y
  have hh := norm_sub_norm_le seed (gradient η seed y)
  rw [norm_sub_rev, unit_seed.1] at hh
  unfold cap at hc
  linarith

/-- On the ball ‖x‖ ≤ 2η the clipped field at any cap c ≤ 1/2 is c times the unit field. -/
theorem clipped_wide {η c : ℝ} (hη : 0 ≤ η) (hc : η ≤ cap) (hc1 : c ≤ 1 / 2) (x : Coord)
    (hx : length3 x ≤ 2 * η) : clippedField c η x = c • unitField η x := by
  symm
  unfold clippedField unitField descent
  rw [smul_comm c, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  dsimp only
  rw [max_eq_right (hc1.trans (wide_saturated hη hc x hx p).le), smul_smul, div_eq_mul_inv]

/-- On the ball ‖x‖ ≤ 2η the field of the eight losses multiplied by 2c is c times the unit
field, at any cap c > 0. -/
theorem cap_wide {η c : ℝ} (hη : 0 ≤ η) (hc : η ≤ cap) (hc0 : 0 < c) (x : Coord)
    (hx : length3 x ≤ 2 * η) : flowCapField c η x = c • unitField η x := by
  rw [flow_cap_scale hc0, clipped_wide hη hc (by norm_num) x hx, smul_smul]
  congr 1
  ring

/-- A field equal to k F_η on the ball ‖x‖ ≤ 2η has derivative k DF_η at every point of the
saturated ball ‖x‖ ≤ η. -/
theorem fderiv_wide {η k : ℝ} (hη : 0 < η) (hc : η ≤ cap) {G : Coord → Coord}
    (hG : ∀ x, length3 x ≤ 2 * η → G x = k • unitField η x) {x : Coord} (hx : length3 x ≤ η) :
    HasFDerivAt G (k • fderiv ℝ (unitField η) x) x ∧
      fderiv ℝ G x = k • fderiv ℝ (unitField η) x := by
  have hev : G =ᶠ[𝓝 x] fun y => k • unitField η y := by
    filter_upwards [(isOpen_lt length3_continuous continuous_const).mem_nhds
      (show length3 x < 2 * η by linarith)] with y hy
    exact hG y hy.le
  have hsat : ∀ p, length3 (sampleGrad η p x) ≠ 0 := fun p =>
    (lt_trans (by norm_num) (all_saturated hη.le hc x hx p)).ne'
  have hd : HasFDerivAt (unitField η) (fderiv ℝ (unitField η) x) x :=
    ((unit_contDiffAt (n := 1) hsat).differentiableAt one_ne_zero).hasFDerivAt
  have h := (hd.const_smul k).congr_of_eventuallyEq hev
  exact ⟨h, h.fderiv⟩

/-- Along a continuous curve in the saturated ball, the integral of the vertical rate over
[0, t] is at least 4 t for t ≥ 0. -/
theorem vertical_rate_integral {η : ℝ} (hη : 0 ≤ η) (hc : η ≤ cap) {γ : ℝ → Coord}
    (hγc : Continuous γ) (hA : ∀ t, length3 (γ t) ≤ η) :
    Continuous (fun t => verticalRate η (γ t)) ∧
      ∀ t, 0 ≤ t → 4 * t ≤ ∫ s in (0)..t, verticalRate η (γ s) := by
  have hcont : Continuous (fun t => verticalRate η (γ t)) :=
    (vertical_rate_continuousOn hη hc).comp_continuous hγc hA
  refine ⟨hcont, fun t ht => ?_⟩
  have h : ∫ _ in (0)..t, (4 : ℝ) ≤ ∫ s in (0)..t, verticalRate η (γ s) :=
    intervalIntegral.integral_mono_on ht intervalIntegrable_const
      (hcont.intervalIntegrable 0 t) fun s _ => (vertical_rate_bound hη hc (hA s)).2.le
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  linarith

/-- Section 3.3, vertical variational equation: let G equal k F_η on the ball ‖x‖ ≤ 2η and let γ
be a continuous curve in the annulus. The derivative DG(γ t) maps the plane x₃ = 0 into itself
and maps e₃ to -k λ(γ t) e₃, so along any solution of the variational equation v' = DG(γ t) v
the vertical component is v₃(t) = v₃(0) exp(-k ∫₀ᵗ λ(γ s) ds). -/
theorem vertical_variational {η k : ℝ} (hη : 0 < η) (hc : η ≤ cap) {G : Coord → Coord}
    (hG : ∀ x, length3 x ≤ 2 * η → G x = k • unitField η x) {γ : ℝ → Coord}
    (hγc : Continuous γ) (hA : ∀ t, γ t ∈ planarAnnulus η) :
    (∀ t, (∀ v : Coord, v 2 = 0 → fderiv ℝ G (γ t) v 2 = 0) ∧
      fderiv ℝ G (γ t) verticalDir = -(k * verticalRate η (γ t)) • verticalDir) ∧
    ∀ v : ℝ → Coord, (∀ t, HasDerivAt v (fderiv ℝ G (γ t) (v t)) t) →
      ∀ t, v t 2 = v 0 2 * Real.exp (-(k * ∫ s in (0)..t, verticalRate η (γ s))) := by
  have hblock : ∀ t, (∀ v : Coord, v 2 = 0 → fderiv ℝ G (γ t) v 2 = 0) ∧
      fderiv ℝ G (γ t) verticalDir = -(k * verticalRate η (γ t)) • verticalDir := by
    intro t
    obtain ⟨-, hplane, hvert⟩ := unit_block hη.le hc (hA t).1 (hA t).2.2
    rw [(fderiv_wide hη hc hG (hA t).2.2).2]
    refine ⟨fun v hv => ?_, ?_⟩
    · show (k • fderiv ℝ (unitField η) (γ t) v) 2 = 0
      rw [Pi.smul_apply, hplane v hv, smul_zero]
    · show k • fderiv ℝ (unitField η) (γ t) verticalDir = _
      rw [hvert, smul_smul, mul_neg]
  refine ⟨hblock, fun v hv => ?_⟩
  obtain ⟨hcont, -⟩ := vertical_rate_integral hη.le hc hγc fun t => (hA t).2.2
  have hw : ∀ t, HasDerivAt (fun s => v s 2) (-(k * verticalRate η (γ t)) * v t 2) t := by
    intro t
    have h := hasDerivAt_pi.1 (hv t) 2
    convert h using 1
    obtain ⟨hplane, hvert⟩ := hblock t
    have hsplit := planar_split (v t)
    have hlin : fderiv ℝ G (γ t) (v t) = fderiv ℝ G (γ t) (planarPart (v t)) +
        v t 2 • fderiv ℝ G (γ t) verticalDir := by
      conv_lhs => rw [← hsplit]
      rw [map_add, map_smul]
    rw [hlin, hvert, Pi.add_apply, hplane _ (by simp [planarPart])]
    simp [verticalDir]
    ring
  set Λ : ℝ → ℝ := fun t => ∫ s in (0)..t, verticalRate η (γ s) with hΛ
  have hΛd : ∀ t, HasDerivAt Λ (verticalRate η (γ t)) t := fun t =>
    (hcont.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hφ : ∀ t, HasDerivAt (fun s => v s 2 * Real.exp (k * Λ s)) 0 t := by
    intro t
    have h := (hw t).mul (((hΛd t).const_mul k).exp)
    convert h using 1
    ring
  have hconst := is_const_of_deriv_eq_zero (fun t => (hφ t).differentiableAt)
    (fun t => (hφ t).deriv)
  intro t
  have h := hconst t 0
  simp only [hΛ, intervalIntegral.integral_same, mul_zero, Real.exp_zero, mul_one] at h
  rw [← h, mul_assoc, ← Real.exp_add]
  simp

/-- Section 3.3, vertical multiplier: for a continuous curve in the saturated ball and k, T > 0,
the vertical multiplier exp(-k ∫₀ᵀ λ(γ t) dt) lies in (0, exp(-4 k T)], so in (0, 1). -/
theorem vertical_multiplier {η k T : ℝ} (hη : 0 ≤ η) (hc : η ≤ cap) (hk : 0 < k) (hT : 0 < T)
    {γ : ℝ → Coord} (hγc : Continuous γ) (hA : ∀ t, length3 (γ t) ≤ η) :
    0 < Real.exp (-(k * ∫ t in (0)..T, verticalRate η (γ t))) ∧
    Real.exp (-(k * ∫ t in (0)..T, verticalRate η (γ t))) ≤ Real.exp (-(4 * k * T)) ∧
    Real.exp (-(4 * k * T)) < 1 := by
  obtain ⟨-, hint⟩ := vertical_rate_integral hη hc hγc hA
  have h := hint T hT.le
  refine ⟨Real.exp_pos _, Real.exp_le_exp.mpr ?_, Real.exp_lt_one_iff.mpr ?_⟩
  · nlinarith
  · have : 0 < 4 * k * T := by positivity
    linarith

/-- Proposition 3, vertical part of the linearization along the periodic orbit, for the flow of
the eight losses multiplied by 2c at any cap c > 0 (and for the clipped flow at cap c ≤ 1/2,
which has the same derivative there). Along a solution γ in the annulus, the derivative of the
field maps the plane x₃ = 0 into itself and maps e₃ to -c λ(γ t) e₃; the vertical component of
every solution of the variational equation is v₃(0) exp(-c ∫₀ᵗ λ(γ s) ds) and decays at least like
exp(-4 c t); the vertical multiplier over a time T > 0 lies in (0, exp(-4 c T)] ⊂ (0, 1). -/
theorem orbit_vertical {η c T : ℝ} (hη : 0 < η) (hc : η ≤ cap) (hc0 : 0 < c) (hT : 0 < T)
    {γ : ℝ → Coord} (hγ : ∀ t, HasDerivAt γ (flowCapField c η (γ t)) t)
    (hA : ∀ t, γ t ∈ planarAnnulus η) :
    (∀ t, (∀ v : Coord, v 2 = 0 → fderiv ℝ (flowCapField c η) (γ t) v 2 = 0) ∧
      fderiv ℝ (flowCapField c η) (γ t) verticalDir =
        -(c * verticalRate η (γ t)) • verticalDir ∧
      (c ≤ 1 / 2 → fderiv ℝ (clippedField c η) (γ t) = fderiv ℝ (flowCapField c η) (γ t))) ∧
    (∀ v : ℝ → Coord, (∀ t, HasDerivAt v (fderiv ℝ (flowCapField c η) (γ t) (v t)) t) →
      ∀ t, 0 ≤ t → v t 2 = v 0 2 * Real.exp (-(c * ∫ s in (0)..t, verticalRate η (γ s))) ∧
        |v t 2| ≤ |v 0 2| * Real.exp (-(4 * c * t))) ∧
    0 < Real.exp (-(c * ∫ t in (0)..T, verticalRate η (γ t))) ∧
    Real.exp (-(c * ∫ t in (0)..T, verticalRate η (γ t))) ≤ Real.exp (-(4 * c * T)) ∧
    Real.exp (-(4 * c * T)) < 1 := by
  have hγc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  have hG : ∀ x, length3 x ≤ 2 * η → flowCapField c η x = c • unitField η x :=
    cap_wide hη.le hc hc0
  obtain ⟨hblock, hsol⟩ := vertical_variational hη hc hG hγc hA
  obtain ⟨-, hint⟩ := vertical_rate_integral hη.le hc hγc fun t => (hA t).2.2
  refine ⟨fun t => ⟨(hblock t).1, (hblock t).2, fun hc1 => ?_⟩, fun v hv t ht => ?_,
    vertical_multiplier hη.le hc hc0 hT hγc fun t => (hA t).2.2⟩
  · rw [(fderiv_wide hη hc (clipped_wide hη.le hc hc1) (hA t).2.2).2,
      (fderiv_wide hη hc hG (hA t).2.2).2]
  · have h := hsol v hv t
    refine ⟨h, ?_⟩
    rw [h, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
    nlinarith [hint t ht]

end Clipping
