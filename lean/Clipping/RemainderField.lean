module

public import Clipping.Equivariance
public import Clipping.Remainder

@[expose] public section
noncomputable section
namespace Clipping
open Matrix WithLp

/-- The horizontal direction (x, y, 0). -/
def planeDir (x y : ℝ) : Coord := ![x, y, 0]

/-- The clockwise quarter turn (y, -x, 0) of the horizontal direction (x, y, 0). -/
def planeTurn (x y : ℝ) : Coord := planeDir y (-x)

/-- Bilinear product of the direction (v₁, v₂, 0) with the complex gradient
u + η s H_η w at the horizontal direction w = (w₁, w₂, 0). -/
def complexFieldNum (v₁ v₂ w₁ w₂ : ℝ) (η s : ℂ) : ℂ :=
  ((a / Real.sqrt D : ℝ) : ℂ) * v₁ +
    η * s * (v₁ * (((a : ℂ)^2 - 1) * w₁ + η * w₂) + v₂ * (η * w₁ + (1 - η^2) * w₂))

/-- Bilinear square of the complex gradient u + η s H_η w, minus one. -/
def complexFieldGap (w₁ w₂ : ℝ) (η s : ℂ) : ℂ :=
  2 * η * s * ((a / Real.sqrt D : ℝ) : ℂ) * ((D : ℂ) * w₁ + η * w₂) +
    (η * s)^2 * ((((a : ℂ)^2 - 1) * w₁ + η * w₂)^2 + (η * w₁ + (1 - η^2) * w₂)^2 +
      (2 * (a : ℂ) * w₁)^2)

/-- One component of one normalized complex gradient, with the principal square root. -/
def complexFieldTerm (v₁ v₂ w₁ w₂ : ℝ) (η s : ℂ) : ℂ :=
  complexFieldNum v₁ v₂ w₁ w₂ η s / Complex.sqrt (1 + complexFieldGap w₁ w₂ η s)

/-- Complex extension of the component along (v₁, v₂, 0) of the unit field at η s (x, y, 0):
the negative average over the four quarter turns, each counted for both reflections. -/
def complexField (v₁ v₂ x y : ℝ) (η s : ℂ) : ℂ :=
  -(1 / 4) * (complexFieldTerm v₁ v₂ x y η s + complexFieldTerm v₂ (-v₁) y (-x) η s +
    complexFieldTerm (-v₁) (-v₂) (-x) (-y) η s + complexFieldTerm (-v₂) v₁ (-y) x η s)

/-- The explicit scalars are the bilinear products of the complex gradient of the
complexified seed. -/
theorem branch_gradient (v₁ v₂ w₁ w₂ : ℝ) (η s : ℂ) :
    let u : V ℂ := toLp 2 ![((a / Real.sqrt D : ℝ) : ℂ), 0, ((1 / Real.sqrt D : ℝ) : ℂ)]
    let g := gradient η u ((η * s) • (toLp 2 ![(w₁ : ℂ), (w₂ : ℂ), 0] : V ℂ))
    ‖u‖ = 1 ∧ u.ofLp ⬝ᵥ u.ofLp = 1 ∧
    ![(v₁ : ℂ), (v₂ : ℂ), 0] ⬝ᵥ g.ofLp = complexFieldNum v₁ v₂ w₁ w₂ η s ∧
    g.ofLp ⬝ᵥ g.ofLp = 1 + complexFieldGap w₁ w₂ η s := by
  intro u g
  have hd : 0 < D := by unfold D; positivity
  have hε : ((Real.sqrt D : ℝ) : ℂ)⁻¹^2 * ((a : ℂ)^2 + 1) = 1 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, inv_pow, Real.sq_sqrt hd.le]
    unfold D
    norm_cast
    exact inv_mul_cancel₀ (by positivity)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := unit_seed.1
    rw [EuclideanSpace.norm_eq] at h ⊢
    simpa [seed, u, Fin.sum_univ_three, div_pow] using h
  · simp [u, dotProduct, Fin.sum_univ_three]
    linear_combination hε
  · simp [g, u, gradient, extensionH, H, shear, mulVec, dotProduct, Fin.sum_univ_three,
      complexFieldNum]
    ring
  · have hD : (D : ℂ) = (a : ℂ)^2 + 1 := by unfold D; push_cast; ring
    simp [g, u, gradient, extensionH, H, shear, mulVec, dotProduct, Fin.sum_univ_three,
      complexFieldGap, hD]
    linear_combination hε

/-- On the polydisc |η| ≤ 1/48, |s| ≤ 6/5 the bilinear square stays in the disc |w - 1| < 1
and each normalized component is smaller than 3. -/
theorem branch_bound {v₁ v₂ w₁ w₂ : ℝ} {η s : ℂ} (hv : v₁^2 + v₂^2 = 1)
    (hw : w₁^2 + w₂^2 = 1) (hη : ‖η‖ ≤ 1 / 48) (hs : ‖s‖ ≤ 6 / 5) :
    ‖complexFieldGap w₁ w₂ η s‖ < 1 ∧ ‖complexFieldTerm v₁ v₂ w₁ w₂ η s‖ < 3 := by
  obtain ⟨hu, hu', hnum, hsq⟩ := branch_gradient v₁ v₂ w₁ w₂ η s
  have hunit (p q : ℝ) (h : p^2 + q^2 = 1) :
      ‖(toLp 2 ![(p : ℂ), (q : ℂ), 0] : V ℂ)‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three, h]
  have hx : ‖(η * s) • (toLp 2 ![(w₁ : ℂ), (w₂ : ℂ), 0] : V ℂ)‖ ≤ ‖η‖ * (6 / 5) := by
    rw [norm_smul, hunit w₁ w₂ hw, mul_one, norm_mul]
    exact mul_le_mul_of_nonneg_left hs (norm_nonneg _)
  have hdev := complex_deviation hη
    (toLp 2 ![((a / Real.sqrt D : ℝ) : ℂ), 0, ((1 / Real.sqrt D : ℝ) : ℂ)]) _ hx
  have hr : Complex.sqrt (1 + complexFieldGap w₁ w₂ η s) ^ 2 =
      1 + complexFieldGap w₁ w₂ η s := by
    have h := Complex.cpow_nat_inv_pow (1 + complexFieldGap w₁ w₂ η s) two_ne_zero
    rw [Nat.cast_ofNat] at h
    exact h
  rw [← hsq] at hr
  obtain ⟨hb, hpos, -, hlt⟩ := complex_normalization hu hu' hdev hr
  constructor
  · rw [hsq, add_sub_cancel_left] at hb
    exact hb.trans_lt (by norm_num)
  · have hbil := bilinear_bound (toLp 2 ![(v₁ : ℂ), (v₂ : ℂ), 0])
      (gradient η (toLp 2 ![((a / Real.sqrt D : ℝ) : ℂ), 0, ((1 / Real.sqrt D : ℝ) : ℂ)])
        ((η * s) • (toLp 2 ![(w₁ : ℂ), (w₂ : ℂ), 0] : V ℂ)))
    rw [hunit v₁ v₂ hv, one_mul, hnum] at hbil
    rw [complexFieldTerm, norm_div, ← hsq]
    exact (div_le_div_of_nonneg_right hbil hpos.le).trans_lt hlt

/-- Each normalized component is holomorphic in η and in s where the bilinear square stays
in the disc |w - 1| < 1. -/
theorem holo_term (v₁ v₂ : ℝ) {w₁ w₂ : ℝ} {η s : ℂ}
    (hg : ‖complexFieldGap w₁ w₂ η s‖ < 1) :
    DifferentiableAt ℂ (fun z => complexFieldTerm v₁ v₂ w₁ w₂ z s) η ∧
    DifferentiableAt ℂ (fun z => complexFieldTerm v₁ v₂ w₁ w₂ η z) s := by
  have hmem := Complex.mem_slitPlane_of_norm_lt_one hg
  have hne : Complex.sqrt (1 + complexFieldGap w₁ w₂ η s) ≠ 0 := by
    rw [Complex.sqrt, Ne, Complex.cpow_eq_zero_iff]
    exact fun h => Complex.slitPlane_ne_zero hmem h.1
  have h1 : DifferentiableAt ℂ (fun z => 1 + complexFieldGap w₁ w₂ z s) η := by
    unfold complexFieldGap
    fun_prop
  have h2 : DifferentiableAt ℂ (fun z => 1 + complexFieldGap w₁ w₂ η z) s := by
    unfold complexFieldGap
    fun_prop
  unfold complexFieldTerm
  exact ⟨DifferentiableAt.fun_div (by unfold complexFieldNum; fun_prop)
      (DifferentiableAt.fun_comp' η (Complex.differentiableAt_sqrt hmem) h1) hne,
    DifferentiableAt.fun_div (by unfold complexFieldNum; fun_prop)
      (DifferentiableAt.fun_comp' s (Complex.differentiableAt_sqrt hmem) h2) hne⟩

/-- The complex field component is bounded by 3 and holomorphic in each variable on the
polydisc |η| ≤ 1/48, |s| ≤ 6/5. -/
theorem holo_field {v₁ v₂ x y : ℝ} {η s : ℂ} (hv : v₁^2 + v₂^2 = 1) (hu : x^2 + y^2 = 1)
    (hη : ‖η‖ ≤ 1 / 48) (hs : ‖s‖ ≤ 6 / 5) :
    ‖complexField v₁ v₂ x y η s‖ ≤ 3 ∧
    DifferentiableAt ℂ (fun z => complexField v₁ v₂ x y z s) η ∧
    DifferentiableAt ℂ (fun z => complexField v₁ v₂ x y η z) s := by
  have hv' : v₂^2 + (-v₁)^2 = 1 := by linarith [neg_sq v₁]
  have hv'' : (-v₁)^2 + (-v₂)^2 = 1 := by linarith [neg_sq v₁, neg_sq v₂]
  have hv''' : (-v₂)^2 + v₁^2 = 1 := by linarith [neg_sq v₂]
  have hu' : y^2 + (-x)^2 = 1 := by linarith [neg_sq x]
  have hu'' : (-x)^2 + (-y)^2 = 1 := by linarith [neg_sq x, neg_sq y]
  have hu''' : (-y)^2 + x^2 = 1 := by linarith [neg_sq y]
  obtain ⟨g1, b1⟩ := branch_bound hv hu hη hs
  obtain ⟨g2, b2⟩ := branch_bound hv' hu' hη hs
  obtain ⟨g3, b3⟩ := branch_bound hv'' hu'' hη hs
  obtain ⟨g4, b4⟩ := branch_bound hv''' hu''' hη hs
  obtain ⟨d1, e1⟩ := holo_term v₁ v₂ g1
  obtain ⟨d2, e2⟩ := holo_term v₂ (-v₁) g2
  obtain ⟨d3, e3⟩ := holo_term (-v₁) (-v₂) g3
  obtain ⟨d4, e4⟩ := holo_term (-v₂) v₁ g4
  unfold complexField
  refine ⟨?_, by fun_prop, by fun_prop⟩
  rw [norm_mul, norm_neg]
  have h4 : ‖complexFieldTerm v₁ v₂ x y η s + complexFieldTerm v₂ (-v₁) y (-x) η s +
      complexFieldTerm (-v₁) (-v₂) (-x) (-y) η s +
      complexFieldTerm (-v₂) v₁ (-y) x η s‖ ≤ _ :=
    norm_add₄_le
  have hq : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
  rw [hq]
  linarith

/-- For real arguments the complex field component is the component of the unit field. -/
theorem complexField_real (v₁ v₂ x y η s : ℝ) :
    complexField v₁ v₂ x y η s =
      ((planeDir v₁ v₂ ⬝ᵥ unitField η ((η * s) • planeDir x y) : ℝ) : ℂ) := by
  have hd : 0 < D := by unfold D; positivity
  have hε : ((Real.sqrt D : ℝ) : ℂ)⁻¹^2 * ((a : ℂ)^2 + 1) = 1 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, inv_pow, Real.sq_sqrt hd.le]
    unfold D
    norm_cast
    exact inv_mul_cancel₀ (by positivity)
  have hD : (D : ℂ) = (a : ℂ)^2 + 1 := by unfold D; push_cast; ring
  have term (p₁ p₂ w₁ w₂ : ℝ) :
      complexFieldTerm p₁ p₂ w₁ w₂ η s =
        (((length3 (seed.ofLp + H η *ᵥ ((η * s) • planeDir w₁ w₂)))⁻¹ *
          (planeDir p₁ p₂ ⬝ᵥ (seed.ofLp + H η *ᵥ ((η * s) • planeDir w₁ w₂))) : ℝ) : ℂ) := by
    set G : Coord := seed.ofLp + H η *ᵥ ((η * s) • planeDir w₁ w₂) with hG
    have hlen : length3 G ^ 2 = G ⬝ᵥ G := by
      rw [length3, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp
    have hGv : G = ![a / Real.sqrt D + η * s * ((a^2 - 1) * w₁ + η * w₂),
        η * s * (η * w₁ + (1 - η^2) * w₂), 1 / Real.sqrt D + η * s * (2 * a * w₁)] := by
      rw [hG, mulVec_smul]
      funext i
      fin_cases i <;> simp [seed, H, planeDir] <;> first | ring1 | exact Or.inl (by ring1)
    have hnum : complexFieldNum p₁ p₂ w₁ w₂ η s = ((planeDir p₁ p₂ ⬝ᵥ G : ℝ) : ℂ) := by
      rw [hGv]
      simp [complexFieldNum, planeDir, dotProduct, Fin.sum_univ_three]
      ring
    have hgap : 1 + complexFieldGap w₁ w₂ η s = ((length3 G ^ 2 : ℝ) : ℂ) := by
      rw [hlen, hGv]
      simp [complexFieldGap, dotProduct, Fin.sum_univ_three, hD]
      linear_combination -hε
    have hsqrt : Complex.sqrt (1 + complexFieldGap w₁ w₂ η s) = ((length3 G : ℝ) : ℂ) := by
      rw [hgap, Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr (sq_nonneg _)),
        Complex.ofReal_re, Real.sqrt_sq (show 0 ≤ length3 G from norm_nonneg _)]
    rw [complexFieldTerm, hnum, hsqrt]
    push_cast
    rw [div_eq_inv_mul]
  have hf0 (k : Fin 2) (p q : ℝ) : (frame (0, k))ᵀ *ᵥ planeDir p q = planeDir p q := by
    fin_cases k <;> funext i <;> fin_cases i <;>
      simp [frame, U, planeDir, mulVec, dotProduct, Fin.sum_univ_three]
  have hf1 (k : Fin 2) (p q : ℝ) : (frame (1, k))ᵀ *ᵥ planeDir p q = planeDir q (-p) := by
    fin_cases k <;> funext i <;> fin_cases i <;>
      simp [frame, U, planeDir, mulVec, dotProduct, Fin.sum_univ_three]
  have hf2 (k : Fin 2) (p q : ℝ) : (frame (2, k))ᵀ *ᵥ planeDir p q = planeDir (-p) (-q) := by
    fin_cases k <;> funext i <;> fin_cases i <;>
      simp [frame, U, planeDir, mulVec, dotProduct, Fin.sum_univ_three]
  have hf3 (k : Fin 2) (p q : ℝ) : (frame (3, k))ᵀ *ᵥ planeDir p q = planeDir (-q) p := by
    fin_cases k <;> funext i <;> fin_cases i <;>
      simp [frame, U, planeDir, mulVec, dotProduct, Fin.sum_univ_three]
  have hsample (fr : Frame) :
      (length3 (sampleGrad η fr ((η * s) • planeDir x y)))⁻¹ *
        (planeDir v₁ v₂ ⬝ᵥ sampleGrad η fr ((η * s) • planeDir x y)) =
      (length3 (seed.ofLp + H η *ᵥ ((η * s) • ((frame fr)ᵀ *ᵥ planeDir x y))))⁻¹ *
        (((frame fr)ᵀ *ᵥ planeDir v₁ v₂) ⬝ᵥ
          (seed.ofLp + H η *ᵥ ((η * s) • ((frame fr)ᵀ *ᵥ planeDir x y)))) := by
    rw [sampleGrad, frame_length, dotProduct_mulVec, ← mulVec_transpose, mulVec_smul]
  unfold unitField descent
  rw [dotProduct_smul, dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul, hsample, Fintype.sum_prod_type, Fin.sum_univ_four,
    Fin.sum_univ_two, hf0, hf1, hf2, hf3]
  unfold complexField
  rw [term, term, term, term]
  push_cast
  ring

/-- Coefficients of 1, η, η², η³ in the expansion of one normalized component. -/
def complexFieldJet (v₁ v₂ w₁ w₂ : ℝ) (s : ℂ) : Fin 4 → ℂ :=
  let u₁ : ℂ := ((a / Real.sqrt D : ℝ) : ℂ)
  let z₁ : ℂ := 2 * s * u₁ * D * w₁
  let z₂ : ℂ := 2 * s * u₁ * w₂ + s^2 * (D^2 * w₁^2 + w₂^2)
  let z₃ : ℂ := 2 * s^2 * a^2 * w₁ * w₂
  let b₁ : ℂ := -z₁ / 2
  let b₂ : ℂ := -z₂ / 2 + 3 * z₁^2 / 8
  let b₃ : ℂ := -z₃ / 2 + 3 * z₁ * z₂ / 4 - 5 * z₁^3 / 16
  let α₀ : ℂ := u₁ * v₁
  let α₁ : ℂ := s * ((a^2 - 1) * v₁ * w₁ + v₂ * w₂)
  let α₂ : ℂ := s * (v₁ * w₂ + v₂ * w₁)
  let α₃ : ℂ := -(s * v₂ * w₂)
  ![α₀, α₀ * b₁ + α₁, α₀ * b₂ + α₁ * b₁ + α₂, α₀ * b₃ + α₁ * b₂ + α₂ * b₁ + α₃]

/-- Third-order expansion in η of one normalized component, by the binomial series. -/
theorem jet_term (v₁ v₂ w₁ w₂ : ℝ) (s : ℂ) :
    jet_approx (fun η => complexFieldTerm v₁ v₂ w₁ w₂ η s) (complexFieldJet v₁ v₂ w₁ w₂ s 0)
      (complexFieldJet v₁ v₂ w₁ w₂ s 1) (complexFieldJet v₁ v₂ w₁ w₂ s 2)
      (complexFieldJet v₁ v₂ w₁ w₂ s 3) := by
  have hD : (D : ℂ) = (a : ℂ)^2 + 1 := by unfold D; push_cast; ring
  have hA : jet_approx (fun η => complexFieldNum v₁ v₂ w₁ w₂ η s)
      (((a / Real.sqrt D : ℝ) : ℂ) * v₁) (s * (((a : ℂ)^2 - 1) * v₁ * w₁ + v₂ * w₂))
      (s * (v₁ * w₂ + v₂ * w₁)) (-(s * v₂ * w₂)) :=
    jet_polynomial (h := fun _ => 0) continuousAt_const
      (fun η => by unfold complexFieldNum; ring)
  have hZ : jet_approx (fun η => complexFieldGap w₁ w₂ η s) 0
      (2 * s * ((a / Real.sqrt D : ℝ) : ℂ) * D * w₁)
      (2 * s * ((a / Real.sqrt D : ℝ) : ℂ) * w₂ + s^2 * ((D : ℂ)^2 * w₁^2 + w₂^2))
      (2 * s^2 * (a : ℂ)^2 * w₁ * w₂) :=
    jet_polynomial (h := fun η => s^2 * (w₁^2 - w₂^2 - 2 * η * w₁ * w₂ + η^2 * w₂^2))
      (by fun_prop) (fun η => by unfold complexFieldGap; rw [hD]; ring)
  have hT := jet_mul hA (binom_jet hZ)
  simp only [mul_one] at hT
  have hfun : (fun η => complexFieldTerm v₁ v₂ w₁ w₂ η s) = fun η =>
      complexFieldNum v₁ v₂ w₁ w₂ η s * (Complex.sqrt (1 + complexFieldGap w₁ w₂ η s))⁻¹ := by
    funext η
    rw [complexFieldTerm, div_eq_mul_inv]
  rw [hfun]
  exact hT

/-- The radial component begins at s η³ (1/2 - C(p) s²). -/
theorem jet_radial {x y : ℝ} (hu : x^2 + y^2 = 1) (s : ℂ) :
    jet_approx (fun η => complexField x y x y η s) 0 0 0
      (s * (1 / 2 - damping x y * s^2)) := by
  have hd : 0 < D := by unfold D; positivity
  have hε : ((Real.sqrt D : ℝ) : ℂ)⁻¹^2 * ((a : ℂ)^2 + 1) = 1 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, inv_pow, Real.sq_sqrt hd.le]
    unfold D
    norm_cast
    exact inv_mul_cancel₀ (by positivity)
  have hD : (D : ℂ) = (a : ℂ)^2 + 1 := by unfold D; push_cast; ring
  have hxy : (x : ℂ)^2 + (y : ℂ)^2 = 1 := by exact_mod_cast hu
  have e0 : -(1 / 4) * (complexFieldJet x y x y s 0 + complexFieldJet y (-x) y (-x) s 0 +
      complexFieldJet (-x) (-y) (-x) (-y) s 0 + complexFieldJet (-y) x (-y) x s 0) = 0 := by
    simp only [complexFieldJet, Matrix.cons_val]
    push_cast
    ring
  have e1 : -(1 / 4) * (complexFieldJet x y x y s 1 + complexFieldJet y (-x) y (-x) s 1 +
      complexFieldJet (-x) (-y) (-x) (-y) s 1 + complexFieldJet (-y) x (-y) x s 1) = 0 := by
    simp only [complexFieldJet, Matrix.cons_val, hD]
    push_cast
    linear_combination (s * (a : ℂ)^2 * ((x : ℂ)^2 + (y : ℂ)^2) / 2) * hε
  have e2 : -(1 / 4) * (complexFieldJet x y x y s 2 + complexFieldJet y (-x) y (-x) s 2 +
      complexFieldJet (-x) (-y) (-x) (-y) s 2 + complexFieldJet (-y) x (-y) x s 2) = 0 := by
    simp only [complexFieldJet, Matrix.cons_val, hD]
    push_cast
    ring
  have e3 : -(1 / 4) * (complexFieldJet x y x y s 3 + complexFieldJet y (-x) y (-x) s 3 +
      complexFieldJet (-x) (-y) (-x) (-y) s 3 + complexFieldJet (-y) x (-y) x s 3) =
      s * (1 / 2 - damping x y * s^2) := by
    have hca : ((cubic x y : ℝ) : ℂ) + ((cubic (-y) x : ℝ) : ℂ) =
        -2 * ((damping x y : ℝ) : ℂ) := by
      have h := cubic_average hu
      exact_mod_cast (by linarith : cubic x y + cubic (-y) x = -2 * damping x y)
    simp only [cubic] at hca
    push_cast at hca
    simp only [hD] at hca
    simp only [complexFieldJet, Matrix.cons_val]
    push_cast
    simp only [hD]
    linear_combination
      (-(1 / 2) * ((3 / 2 * s^3 * (a : ℂ)^2 * ((a : ℂ)^2 + 1) *
          (((a : ℂ)^2 - 1) * (x : ℂ)^2 + (y : ℂ)^2) * (x : ℂ)^2 +
        3 / 2 * s^3 * (a : ℂ)^2 * (x : ℂ)^2 * (((a : ℂ)^2 + 1)^2 * (x : ℂ)^2 + (y : ℂ)^2) -
        5 / 2 * s^3 * (a : ℂ)^4 * ((a : ℂ)^2 + 1) * (x : ℂ)^4 *
          (((Real.sqrt D : ℝ) : ℂ)⁻¹^2 * ((a : ℂ)^2 + 1) + 1)) +
        (3 / 2 * s^3 * (a : ℂ)^2 * ((a : ℂ)^2 + 1) *
          (((a : ℂ)^2 - 1) * (y : ℂ)^2 + (x : ℂ)^2) * (y : ℂ)^2 +
        3 / 2 * s^3 * (a : ℂ)^2 * (y : ℂ)^2 * (((a : ℂ)^2 + 1)^2 * (y : ℂ)^2 + (x : ℂ)^2) -
        5 / 2 * s^3 * (a : ℂ)^4 * ((a : ℂ)^2 + 1) * (y : ℂ)^4 *
          (((Real.sqrt D : ℝ) : ℂ)⁻¹^2 * ((a : ℂ)^2 + 1) + 1)))) * hε +
      s / 2 * hxy + s^3 / 2 * hca
  have t1 := jet_term x y x y s
  have t2 := jet_term y (-x) y (-x) s
  have t3 := jet_term (-x) (-y) (-x) (-y) s
  have t4 := jet_term (-y) x (-y) x s
  unfold jet_approx at t1 t2 t3 t4 ⊢
  refine ((((t1.add t2).add t3).add t4).const_mul_left (-(1 / 4))).congr_left fun η => ?_
  unfold complexField
  linear_combination (-1) * e0 - η * e1 - η^2 * e2 - η^3 * e3

/-- The angular component begins at s η² ω. -/
theorem jet_angular {x y : ℝ} (hu : x^2 + y^2 = 1) (s : ℂ) :
    ∃ c, jet_approx (fun η => complexField y (-x) x y η s) 0 0 (s * omega) c := by
  have hd : 0 < D := by unfold D; positivity
  have hε : ((Real.sqrt D : ℝ) : ℂ)⁻¹^2 * ((a : ℂ)^2 + 1) = 1 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, inv_pow, Real.sq_sqrt hd.le]
    unfold D
    norm_cast
    exact inv_mul_cancel₀ (by positivity)
  have hE : ((Real.sqrt D : ℝ) : ℂ)⁻¹^2 = ((a : ℂ)^2 + 1)⁻¹ := eq_inv_of_mul_eq_one_left hε
  have hD : (D : ℂ) = (a : ℂ)^2 + 1 := by unfold D; push_cast; ring
  have hxy : (x : ℂ)^2 + (y : ℂ)^2 = 1 := by exact_mod_cast hu
  have e0 : -(1 / 4) * (complexFieldJet y (-x) x y s 0 + complexFieldJet (-x) (-y) y (-x) s 0 +
      complexFieldJet (-y) (-(-x)) (-x) (-y) s 0 + complexFieldJet (-(-x)) y (-y) x s 0) =
      0 := by
    simp only [complexFieldJet, Matrix.cons_val]
    push_cast
    ring
  have e1 : -(1 / 4) * (complexFieldJet y (-x) x y s 1 + complexFieldJet (-x) (-y) y (-x) s 1 +
      complexFieldJet (-y) (-(-x)) (-x) (-y) s 1 + complexFieldJet (-(-x)) y (-y) x s 1) =
      0 := by
    simp only [complexFieldJet, Matrix.cons_val, hD]
    push_cast
    ring
  have e2 : -(1 / 4) * (complexFieldJet y (-x) x y s 2 + complexFieldJet (-x) (-y) y (-x) s 2 +
      complexFieldJet (-y) (-(-x)) (-x) (-y) s 2 + complexFieldJet (-(-x)) y (-y) x s 2) =
      s * omega := by
    have hω : (omega : ℂ) = (a : ℂ)^2 / 2 * ((a : ℂ)^2 + 1)⁻¹ := by
      unfold omega
      push_cast
      rw [hD, div_mul_eq_div_div, div_eq_mul_inv]
    simp only [complexFieldJet, Matrix.cons_val, hD, hω]
    push_cast
    linear_combination (s * (a : ℂ)^2 * ((Real.sqrt D : ℝ) : ℂ)⁻¹^2 / 2) * hxy +
      (s * (a : ℂ)^2 / 2) * hE
  have t1 := jet_term y (-x) x y s
  have t2 := jet_term (-x) (-y) y (-x) s
  have t3 := jet_term (-y) (-(-x)) (-x) (-y) s
  have t4 := jet_term (-(-x)) y (-y) x s
  refine ⟨-(1 / 4) * (complexFieldJet y (-x) x y s 3 + complexFieldJet (-x) (-y) y (-x) s 3 +
      complexFieldJet (-y) (-(-x)) (-x) (-y) s 3 + complexFieldJet (-(-x)) y (-y) x s 3), ?_⟩
  unfold jet_approx at t1 t2 t3 t4 ⊢
  refine ((((t1.add t2).add t3).add t4).const_mul_left (-(1 / 4))).congr_left fun η => ?_
  unfold complexField
  linear_combination (-1) * e0 - η * e1 - η^2 * e2

end Clipping
