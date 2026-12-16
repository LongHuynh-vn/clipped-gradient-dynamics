module

public import Clipping.Flow
public import Clipping.RemainderDrift
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section
noncomputable section
namespace Clipping
open Matrix WithLp Set Filter
open scoped Topology

/-- The horizontal annulus x₃ = 0, η/5 ≤ ‖x‖ ≤ η of Proposition 3. -/
def planarAnnulus (η : ℝ) : Set Coord := {x | x 2 = 0 ∧ η / 5 ≤ length3 x ∧ length3 x ≤ η}

/-- Polar form of a nonzero horizontal point: x = ‖x‖ (p₁, p₂, 0) with p₁² + p₂² = 1. -/
theorem polar_point {x : Coord} (hx : x 2 = 0) (hr : 0 < length3 x) :
    (x 0 / length3 x)^2 + (x 1 / length3 x)^2 = 1 ∧
    x = length3 x • planeDir (x 0 / length3 x) (x 1 / length3 x) := by
  have hd : length3 x ^ 2 = x 0^2 + x 1^2 + x 2^2 := by
    rw [length3, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
    simp [sq_abs]
  rw [hx] at hd
  constructor
  · rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (by positivity)]
    linarith
  · funext i
    fin_cases i <;> simp [planeDir, hx] <;> field_simp

/-- At x = η s p the unit field splits into the radial part s η³ P p and the angular part
s η² Q q, where q is the clockwise quarter turn of p. -/
theorem polar_field {x y η s : ℝ} (hu : x^2 + y^2 = 1) (hη : 0 < η) (hs : 0 < s) :
    unitField η ((η * s) • planeDir x y) =
      (s * η^3 * driftP x y η s) • planeDir x y + (s * η^2 * driftQ x y η s) • planeTurn x y := by
  have h2 : unitField η ((η * s) • planeDir x y) 2 = 0 :=
    horizontal_field _ η _ (by simp [planeDir])
  set F := unitField η ((η * s) • planeDir x y) with hF
  have hp : s * η^3 * driftP x y η s = x * F 0 + y * F 1 := by
    rw [driftP, ← hF, mul_div_cancel₀ _ (by positivity)]
    simp [planeDir, dotProduct, Fin.sum_univ_three, h2]
  have hq : s * η^2 * driftQ x y η s = y * F 0 - x * F 1 := by
    rw [driftQ, ← hF, mul_div_cancel₀ _ (by positivity)]
    simp [planeTurn, planeDir, dotProduct, Fin.sum_univ_three, h2]
    ring
  rw [hp, hq]
  funext i
  fin_cases i
  · simp [planeDir, planeTurn]
    linear_combination (-(F 0)) * hu
  · simp [planeDir, planeTurn]
    linear_combination (-(F 1)) * hu
  · simp [planeDir, planeTurn, h2]

/-- Cartesian form of the drifts: at z = η s p, ⟪z, F_η(z)⟫ = s² η⁴ P and the clockwise angular
component z₂ F₁ − z₁ F₂ equals s² η³ Q. -/
theorem polar_signs {x y η s : ℝ} (hu : x^2 + y^2 = 1) (hη : 0 < η) (hs : 0 < s) :
    let z := (η * s) • planeDir x y
    z ⬝ᵥ unitField η z = s^2 * η^4 * driftP x y η s ∧
    z 1 * unitField η z 0 - z 0 * unitField η z 1 = s^2 * η^3 * driftQ x y η s := by
  intro z
  have h := polar_field hu hη hs
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [z] at h0 h1 h2 ⊢
  simp [planeDir, planeTurn, dotProduct, Fin.sum_univ_three] at h0 h1 h2 ⊢
  rw [h0, h1]
  constructor
  · linear_combination (η * s * (s * η ^ 3 * driftP x y η s)) * hu
  · linear_combination (η * s * (s * η ^ 2 * driftQ x y η s)) * hu

/-- The unit field is continuous on the saturated ball ‖x‖ ≤ η. -/
theorem planar_continuous {η : ℝ} (hη : 0 ≤ η) (hc : η ≤ cap) {x : Coord}
    (hx : length3 x ≤ η) : ContinuousAt (unitField η) x := by
  have hs : ∀ p, Continuous (sampleGrad η p) := fun p => by
    have h1 : Continuous fun z : Coord => H η *ᵥ ((frame p)ᵀ *ᵥ z) :=
      continuous_const.matrix_mulVec (continuous_const.matrix_mulVec continuous_id)
    have h2 : Continuous fun z : Coord => seed.ofLp + H η *ᵥ ((frame p)ᵀ *ᵥ z) :=
      continuous_const.add h1
    exact continuous_const.matrix_mulVec h2
  have hl : Continuous length3 := by
    unfold length3
    exact continuous_norm.comp (PiLp.continuous_toLp 2 _)
  have hp : ∀ p, ContinuousAt (fun z => (length3 (sampleGrad η p z))⁻¹ • sampleGrad η p z) x := by
    intro p
    have h0 : length3 (sampleGrad η p x) ≠ 0 :=
      (lt_trans (by norm_num) (all_saturated hη hc x hx p)).ne'
    exact ((hl.comp (hs p)).continuousAt.inv₀ h0).smul (hs p).continuousAt
  exact ContinuousAt.const_smul (tendsto_finsetSum Finset.univ fun p _ => hp p) (-1 / 8 : ℝ)

/-- Section 3.1: the plane x₃ = 0 is invariant under the eight-loss clipped flow, by the
reflection symmetry and uniqueness of solutions. -/
theorem planar_invariant {c : ℝ} (hc : 0 < c) (η k : ℝ) {γ : ℝ → Coord}
    (hγ : ∀ t, HasDerivAt γ (k • clippedField c η (γ t)) t) (h0 : γ 0 2 = 0) :
    ∀ t, γ t 2 = 0 := by
  obtain ⟨S, hS⟩ : ∃ S : Coord →L[ℝ] Coord, ∀ x, S x = frame (0, 1) *ᵥ x :=
    ⟨LinearMap.toContinuousLinearMap (Matrix.mulVecLin (frame (0, 1))), fun x => rfl⟩
  have hf (w : Coord) : frame (0, 1) *ᵥ w = ![w 0, w 1, -w 2] := by
    funext i
    fin_cases i <;> simp [frame, U, mulVec] <;> rfl
  have hδ : ∀ t, HasDerivAt (fun s => S (γ s)) (k • clippedField c η (S (γ t))) t := by
    intro t
    have h := S.hasFDerivAt.comp_hasDerivAt t (hγ t)
    rwa [map_smul, hS, ← clipped_equivariant, ← hS] at h
  have hδ0 : S (γ 0) = γ 0 := by
    rw [hS, hf]
    funext i
    fin_cases i <;> simp [h0]
  have he := (flow_eight hc η k (γ 0)).unique ⟨rfl, hγ⟩ ⟨hδ0, hδ⟩
  intro t
  have ht := congrFun (congrFun he t) 2
  simp only [hS, hf] at ht
  change γ t 2 = -γ t 2 at ht
  linarith

/-- Proposition 3 on the annulus: the unit field points strictly inward on the outer circle,
strictly outward on the inner circle, and its clockwise angular component exceeds 0.4 η ‖x‖². -/
theorem annulus_boundary {η : ℝ} (hη : 0 < η) (hc : η ≤ cap) {x : Coord}
    (hx : x ∈ planarAnnulus η) :
    (length3 x = η → x ⬝ᵥ unitField η x < 0) ∧ (length3 x = η / 5 → 0 < x ⬝ᵥ unitField η x) ∧
    0.4 * η * length3 x ^ 2 < x 1 * unitField η x 0 - x 0 * unitField η x 1 := by
  obtain ⟨h2, hlo, hhi⟩ := hx
  have hr : 0 < length3 x := lt_of_lt_of_le (by positivity) hlo
  obtain ⟨hu, hxe⟩ := polar_point h2 hr
  set r := length3 x with hrdef
  set s := r / η with hsdef
  have hrs : r = η * s := by rw [hsdef]; field_simp
  have hs0 : 0 < s := by positivity
  have hs1 : 1 / 5 ≤ s := by rw [hsdef, le_div_iff₀ hη]; linarith
  have hs2 : s ≤ 1 := by rw [hsdef, div_le_one hη]; exact hhi
  have hxe' : x = (η * s) • planeDir (x 0 / r) (x 1 / r) := by rw [← hrs]; exact hxe
  obtain ⟨hP, hQ⟩ := polar_signs hu hη hs0
  rw [← hxe'] at hP hQ
  obtain ⟨hp1, hp5, -, hq⟩ := drift_signs hη hc hu hs1 hs2
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · have h1 : s = 1 := by rw [hsdef, h, div_self hη.ne']
    rw [hP]
    have := hp5 h1
    have : 0 < s^2 * η^4 := by positivity
    nlinarith
  · have h1 : s = 1 / 5 := by rw [hsdef, h]; field_simp
    rw [hP]
    exact mul_pos (by positivity) (hp1 h1)
  · have h3 : 0.4 * η * r^2 = s^2 * η^3 * 0.4 := by rw [hrs]; ring
    rw [hQ, h3]
    exact mul_lt_mul_of_pos_left hq (by positivity)

/-- Proposition 3: the annulus is forward invariant for the doubled clipped flow at cap 1/2. -/
theorem annulus_invariant {η : ℝ} (hη : 0 < η) (hc : η ≤ cap) {γ : ℝ → Coord}
    (hγ : ∀ t, HasDerivAt γ ((2 : ℝ) • clippedField (1 / 2) η (γ t)) t)
    (h0 : γ 0 ∈ planarAnnulus η) : ∀ t, 0 ≤ t → γ t ∈ planarAnnulus η := by
  have hpl := planar_invariant (by norm_num) η 2 hγ h0.1
  have hlen : ∀ x : Coord, length3 x ^ 2 = x ⬝ᵥ x := fun x => by
    rw [length3, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct]
  set G : Coord → Coord := fun x => (2 : ℝ) • clippedField (1 / 2) η x with hG
  have hρ : ∀ t, HasDerivAt (fun s => γ s ⬝ᵥ γ s) (2 * (γ t ⬝ᵥ G (γ t))) t := by
    intro t
    have hi : ∀ i, HasDerivAt (fun s => γ s i) (G (γ t) i) t := fun i => hasDerivAt_pi.1 (hγ t) i
    have h := ((hi 0).mul (hi 0)).add (((hi 1).mul (hi 1)).add ((hi 2).mul (hi 2)))
    convert h using 1
    · funext s
      simp [dotProduct, Fin.sum_univ_three, add_assoc]
    · simp [dotProduct, Fin.sum_univ_three]
      ring
  have hcont : Continuous fun s => γ s ⬝ᵥ γ s :=
    continuous_iff_continuousAt.mpr fun s => (hρ s).continuousAt
  have hon : ∀ t, γ t 2 = 0 → length3 (γ t) ≤ η → G (γ t) = unitField η (γ t) := fun t _ h =>
    saturated_rescaling hη.le hc _ h
  have hη5 : η / 5 ≤ η := by linarith
  have hnn : ∀ x : Coord, 0 ≤ length3 x := fun x => norm_nonneg _
  intro t ht
  have hup : ∀ s ∈ Icc 0 t, γ s ⬝ᵥ γ s ≤ η^2 := by
    refine image_le_of_deriv_right_lt_deriv_boundary (f := fun s => γ s ⬝ᵥ γ s)
      (B := fun _ => η^2) (B' := fun _ => 0) hcont.continuousOn
      (fun s _ => (hρ s).hasDerivWithinAt) ?_ (fun _ => hasDerivAt_const _ _) ?_
    · rw [← hlen]
      exact pow_le_pow_left₀ (hnn _) h0.2.2 2
    · intro s _ hs
      have hl : length3 (γ s) = η := by
        rw [← hlen] at hs
        exact (sq_eq_sq₀ (hnn _) hη.le).mp hs
      have hA : γ s ∈ planarAnnulus η := ⟨hpl s, hl ▸ hη5, hl.le⟩
      rw [hon s (hpl s) hl.le]
      linarith [(annulus_boundary hη hc hA).1 hl]
  have hdown : ∀ s ∈ Icc 0 t, -(γ s ⬝ᵥ γ s) ≤ -(η / 5)^2 := by
    refine image_le_of_deriv_right_lt_deriv_boundary (f := fun s => -(γ s ⬝ᵥ γ s))
      (B := fun _ => -(η / 5)^2) (B' := fun _ => 0) hcont.neg.continuousOn
      (fun s _ => (hρ s).neg.hasDerivWithinAt) ?_ (fun _ => hasDerivAt_const _ _) ?_
    · rw [← hlen, neg_le_neg_iff]
      exact pow_le_pow_left₀ (by positivity) h0.2.1 2
    · intro s _ hs
      have hl : length3 (γ s) = η / 5 := by
        rw [neg_inj, ← hlen] at hs
        exact (sq_eq_sq₀ (hnn _) (by positivity)).mp hs
      have hA : γ s ∈ planarAnnulus η := ⟨hpl s, hl.ge, hl ▸ hη5⟩
      rw [hon s (hpl s) hA.2.2]
      linarith [(annulus_boundary hη hc hA).2.1 hl]
  have hmem : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
  have h1 := hup t hmem
  have h2 := hdown t hmem
  rw [← hlen] at h1 h2
  refine ⟨hpl t, ?_, ?_⟩
  · exact (pow_le_pow_iff_left₀ (by positivity) (hnn _) two_ne_zero).mp (by linarith)
  · exact (pow_le_pow_iff_left₀ (hnn _) hη.le two_ne_zero).mp h1

/-- Proposition 3: along a solution that starts in the annulus, the clockwise angular velocity
stays above 0.4 η for all forward time. -/
theorem annulus_angular {η : ℝ} (hη : 0 < η) (hc : η ≤ cap) {γ : ℝ → Coord}
    (hγ : ∀ t, HasDerivAt γ ((2 : ℝ) • clippedField (1 / 2) η (γ t)) t)
    (h0 : γ 0 ∈ planarAnnulus η) (t : ℝ) (ht : 0 ≤ t) :
    0.4 * η * length3 (γ t) ^ 2 < γ t 1 * deriv γ t 0 - γ t 0 * deriv γ t 1 := by
  have hA := annulus_invariant hη hc hγ h0 t ht
  rw [(hγ t).deriv, saturated_rescaling hη.le hc _ hA.2.2]
  exact (annulus_boundary hη hc hA).2.2

end Clipping
