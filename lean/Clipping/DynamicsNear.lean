module

public import Clipping.DynamicsVertical
public import Clipping.ODEGlobal
public import Mathlib.Analysis.ODE.Gronwall

@[expose] public section
noncomputable section
namespace Clipping
open Matrix WithLp Set Filter
open scoped Topology NNReal Matrix.Norms.L2Operator

/-- The neighbourhood of the annulus off the plane: horizontal part at least η/5 in length, the
point in the saturated ball ‖x‖ ≤ η, and |x₃| ≤ η³ / 1000. -/
def nearAnnulus (η : ℝ) : Set Coord :=
  {x | η / 5 ≤ length3 (planarPart x) ∧ length3 x ≤ η ∧ |x 2| ≤ η ^ 3 / 1000}

/-- The Euclidean length satisfies the triangle inequality. -/
theorem length3_add_le (u v : Coord) : length3 (u + v) ≤ length3 u + length3 v := by
  unfold length3
  rw [toLp_add]
  exact norm_add_le _ _

/-- The Euclidean length is absolutely homogeneous. -/
theorem length3_smul (c : ℝ) (u : Coord) : length3 (c • u) = |c| * length3 u := by
  unfold length3
  rw [toLp_smul, norm_smul, Real.norm_eq_abs]

/-- The sup norm is at most the Euclidean length. -/
theorem norm_le_length3 (v : Coord) : ‖v‖ ≤ length3 v :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => PiLp.norm_apply_le (toLp 2 v) i

/-- The Euclidean length is at most twice the sup norm. -/
theorem length3_le_two_norm (v : Coord) : length3 v ≤ 2 * ‖v‖ := by
  have h : ∀ i, v i ^ 2 ≤ ‖v‖ ^ 2 := fun i => by
    have h1 := norm_le_pi_norm v i
    rw [Real.norm_eq_abs] at h1
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rwa [sq_abs] at h2
  have hs : length3 v ^ 2 ≤ (2 * ‖v‖) ^ 2 := by
    rw [length3_sq]
    simp only [dotProduct, Fin.sum_univ_three]
    nlinarith [h 0, h 1, h 2, sq_nonneg ‖v‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hs

/-- Cauchy-Schwarz for the dot product and the Euclidean length. -/
theorem dot_abs_le (u v : Coord) : |u ⬝ᵥ v| ≤ length3 u * length3 v := by
  have h := abs_real_inner_le_norm (toLp 2 u : V ℝ) (toLp 2 v)
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  have h2 : |u ⬝ᵥ v| ≤ ‖(toLp 2 u : V ℝ)‖ * ‖(toLp 2 v : V ℝ)‖ := by
    simpa [dotProduct_comm] using h
  exact h2

/-- Properties of the horizontal part: it is linear, lies in the plane, is no longer than the
point, and differs from the point by |x₃|. -/
theorem planar_part_props (x y : Coord) (c : ℝ) :
    planarPart (x - y) = planarPart x - planarPart y ∧ planarPart (c • x) = c • planarPart x ∧
    planarPart x 2 = 0 ∧ length3 (planarPart x) ≤ length3 x ∧
    length3 (x - planarPart x) = |x 2| := by
  refine ⟨?_, ?_, by simp [planarPart], ?_, ?_⟩
  · funext i
    fin_cases i <;> simp [planarPart]
  · funext i
    fin_cases i <;> simp [planarPart]
  · have h : length3 (planarPart x) ^ 2 ≤ length3 x ^ 2 := by
      rw [length3_sq, length3_sq]
      simp [planarPart, dotProduct, Fin.sum_univ_three]
      nlinarith [sq_nonneg (x 2)]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h
  · have he : x - planarPart x = x 2 • verticalDir := by
      funext i
      fin_cases i <;> simp [planarPart, verticalDir]
    rw [he, length3_smul]
    have h1 : length3 verticalDir = 1 := by
      have h : length3 verticalDir ^ 2 = 1 := by
        rw [length3_sq]
        simp [verticalDir, dotProduct, Fin.sum_univ_three]
      nlinarith [show 0 ≤ length3 verticalDir from norm_nonneg _]
    rw [h1, mul_one]

/-- Normalization g ↦ g / ‖g‖ is 2-Lipschitz on vectors of length at least 1/2, since there it
is twice the clipping at cap 1/2. -/
theorem normalize_lipschitz {g h : Coord} (hg : 1 / 2 ≤ length3 g) (hh : 1 / 2 ≤ length3 h) :
    length3 ((length3 g)⁻¹ • g - (length3 h)⁻¹ • h) ≤ 2 * length3 (g - h) := by
  have key : ∀ y : Coord, 1 / 2 ≤ length3 y →
      (toLp 2 ((length3 y)⁻¹ • y) : V ℝ) = (2 : ℝ) • clip (1 / 2) (toLp 2 y : V ℝ) := by
    intro y hy
    rw [clip_of_ge (show (1 / 2 : ℝ) ≤ ‖(toLp 2 y : V ℝ)‖ from hy), smul_smul, toLp_smul]
    congr 1
    change (length3 y)⁻¹ = 2 * (1 / 2 / length3 y)
    field_simp
  show ‖(toLp 2 ((length3 g)⁻¹ • g - (length3 h)⁻¹ • h) : V ℝ)‖ ≤ 2 * ‖(toLp 2 (g - h) : V ℝ)‖
  rw [toLp_sub, toLp_sub, key g hg, key h hh, ← smul_sub, norm_smul]
  have h1 := (clip_lipschitz (E := V ℝ) (c := 1 / 2) (by norm_num)).dist_le_mul
    (toLp 2 g) (toLp 2 h)
  simp only [dist_eq_norm, NNReal.coe_one, one_mul] at h1
  norm_num
  linarith

/-- Each sample gradient is 11-Lipschitz in the Euclidean length. -/
theorem sample_lipschitz {η : ℝ} (hz : ‖η‖ ≤ 1 / 48) (p : Frame) (x y : Coord) :
    length3 (sampleGrad η p x - sampleGrad η p y) ≤ 11 * length3 (x - y) := by
  have ho : frame p * (frame p)ᵀ = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp (frame_orthogonal p.1 p.2)
  have he : sampleGrad η p x - sampleGrad η p y =
      frame p *ᵥ (H η *ᵥ ((frame p)ᵀ *ᵥ (x - y))) := by
    simp only [sampleGrad, ← mulVec_sub, add_sub_add_left_eq_sub]
  rw [he, frame_length]
  have hH : ‖H η‖ < 11 := by rw [← real_extension]; exact operator_bound η hz
  have h1 := Matrix.l2_opNorm_mulVec (H η) ((frame p)ᵀ *ᵥ (x - y))
  have h2 : length3 ((frame p)ᵀ *ᵥ (x - y)) = length3 (x - y) := by
    rw [← frame_length p, mulVec_mulVec, ho, one_mulVec]
  calc length3 (H η *ᵥ ((frame p)ᵀ *ᵥ (x - y)))
      ≤ ‖H η‖ * length3 ((frame p)ᵀ *ᵥ (x - y)) := h1
    _ ≤ 11 * length3 (x - y) := by
      rw [h2]
      exact mul_le_mul_of_nonneg_right hH.le (norm_nonneg _)

/-- The unit field is 22-Lipschitz on the saturated ball, in the Euclidean length. -/
theorem unit_lipschitz_ball {η : ℝ} (hη : 0 ≤ η) (hc : η ≤ cap) {x y : Coord}
    (hx : length3 x ≤ η) (hy : length3 y ≤ η) :
    length3 (unitField η x - unitField η y) ≤ 22 * length3 (x - y) := by
  have hz : ‖η‖ ≤ 1 / 48 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hη]
    unfold cap at hc
    linarith
  have hsum : ∀ f : Frame → Coord, length3 (∑ p, f p) ≤ ∑ p, length3 (f p) := fun f => by
    unfold length3
    rw [toLp_sum]
    exact norm_sum_le _ _
  have he : unitField η x - unitField η y = (-1 / 8 : ℝ) • ∑ p : Frame,
      ((length3 (sampleGrad η p x))⁻¹ • sampleGrad η p x -
        (length3 (sampleGrad η p y))⁻¹ • sampleGrad η p y) := by
    simp only [unitField, descent, Finset.sum_sub_distrib, smul_sub]
  have hterm : ∀ p : Frame, length3 ((length3 (sampleGrad η p x))⁻¹ • sampleGrad η p x -
      (length3 (sampleGrad η p y))⁻¹ • sampleGrad η p y) ≤ 22 * length3 (x - y) := fun p =>
    (normalize_lipschitz (all_saturated hη hc x hx p).le (all_saturated hη hc y hy p).le).trans
      (by linarith [sample_lipschitz hz p x y])
  rw [he, length3_smul]
  have h1 := (hsum _).trans (Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => hterm p)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  have hcard : (Fintype.card Frame : ℝ) = 8 := by simp
  rw [hcard] at h1
  rw [show |(-1 / 8 : ℝ)| = 1 / 8 by norm_num]
  linarith

/-- Proposition 3, radial drift in Cartesian form: on the annulus in the plane, with r = ‖x‖,
(1/2 - 0.008) η² r² - C_hi r⁴ ≤ ⟪x, F_η(x)⟫ ≤ (1/2 + 0.008) η² r² - C_lo r⁴. -/
theorem planar_drift_bounds {η : ℝ} (hη : 0 < η) (hc : η ≤ cap) {x : Coord} (hx2 : x 2 = 0)
    (hlo : η / 5 ≤ length3 x) (hhi : length3 x ≤ η) :
    x ⬝ᵥ unitField η x ≤ 0.508 * η ^ 2 * length3 x ^ 2 - cLo * length3 x ^ 4 ∧
    0.492 * η ^ 2 * length3 x ^ 2 - cHi * length3 x ^ 4 ≤ x ⬝ᵥ unitField η x := by
  have hr : 0 < length3 x := lt_of_lt_of_le (by positivity) hlo
  obtain ⟨hu, hxe⟩ := polar_point hx2 hr
  set r := length3 x with hrdef
  set s := r / η with hsdef
  have hrs : r = η * s := by rw [hsdef]; field_simp
  have hs0 : 0 < s := by positivity
  have hs1 : 1 / 5 ≤ s := by rw [hsdef, le_div_iff₀ hη]; linarith
  have hs2 : s ≤ 1 := by rw [hsdef, div_le_one hη]; exact hhi
  have hxe' : x = (η * s) • planeDir (x 0 / r) (x 1 / r) := by rw [← hrs]; exact hxe
  obtain ⟨hP, -⟩ := polar_signs hu hη hs0
  rw [← hxe'] at hP
  obtain ⟨hp, -, -⟩ := drift_radial hη hc hu hs1 hs2
  obtain ⟨hlo', hhi'⟩ := damping_bounds hu
  have he := (error_bounds hc).1
  rw [abs_le] at hp
  have hm : 0 ≤ s ^ 2 * η ^ 4 := by positivity
  have h4 : r ^ 4 = s ^ 2 * η ^ 4 * s ^ 2 := by rw [hrs]; ring
  have h2 : η ^ 2 * r ^ 2 = s ^ 2 * η ^ 4 := by rw [hrs]; ring
  rw [hP, h4, mul_assoc 0.508, h2, mul_assoc 0.492, h2]
  generalize driftP (x 0 / r) (x 1 / r) η s = P at hp
  constructor
  · have h5 : P ≤ 0.508 - cLo * s ^ 2 := by nlinarith [sq_nonneg s]
    nlinarith [mul_le_mul_of_nonneg_left h5 hm]
  · have h5 : 0.492 - cHi * s ^ 2 ≤ P := by nlinarith [sq_nonneg s]
    nlinarith [mul_le_mul_of_nonneg_left h5 hm]

/-- Numerical bounds on the constants: 4.828 < a², C_lo > 1.207 and C_hi < 8.25. -/
theorem constant_bounds : 4.828 < a ^ 2 ∧ a ^ 2 < 4.83 ∧ 1.207 < cLo ∧ cHi < 8.25 := by
  obtain ⟨h1, h2⟩ := sqrt_two_bounds
  have ha : a ^ 2 = 2 + 2 * Real.sqrt 2 := a_sq
  have hlo : 4.828 < a ^ 2 := by rw [ha]; linarith
  have hhi : a ^ 2 < 4.83 := by rw [ha]; linarith
  refine ⟨hlo, hhi, ?_, ?_⟩
  · unfold cLo
    linarith
  · unfold cHi D
    nlinarith

/-- Proposition 3 off the plane, boundary behaviour of the neighbourhood: at a point of the
neighbourhood the unit field points strictly inward on the sphere ‖x‖ = η, strictly outward
(horizontally) on the cylinder ‖x'‖ = η/5, and strictly toward the plane on |x₃| = η³/1000. -/
theorem near_boundary {η : ℝ} (hη : 0 < η) (hc : η ≤ cap) {x : Coord}
    (hx : x ∈ nearAnnulus η) :
    (length3 x = η → x ⬝ᵥ unitField η x < 0) ∧
    (length3 (planarPart x) = η / 5 → 0 < planarPart x ⬝ᵥ unitField η x) ∧
    (|x 2| = η ^ 3 / 1000 → x 2 * unitField η x 2 < 0) := by
  obtain ⟨hlo, hhi, hv⟩ := hx
  obtain ⟨-, -, hp2, hple, hdiff⟩ := planar_part_props x x 0
  have hsign := unit_vertical_sign hη.le hc hhi
  set r := length3 (planarPart x) with hrdef
  have hr0 : 0 ≤ r := norm_nonneg _
  have hrη : r ≤ η := hple.trans hhi
  have hpert : |planarPart x ⬝ᵥ (unitField η x - unitField η (planarPart x))| ≤
      22 * r * |x 2| := by
    refine (dot_abs_le _ _).trans ?_
    have h := unit_lipschitz_ball hη.le hc hhi (hple.trans hhi)
    rw [hdiff] at h
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h hr0 |>.trans_eq (by ring)
  have hsplit : planarPart x ⬝ᵥ unitField η x = planarPart x ⬝ᵥ unitField η (planarPart x) +
      planarPart x ⬝ᵥ (unitField η x - unitField η (planarPart x)) := by
    rw [dotProduct_sub]
    ring
  have hdot : x ⬝ᵥ unitField η x = planarPart x ⬝ᵥ unitField η x + x 2 * unitField η x 2 := by
    simp [planarPart, dotProduct, Fin.sum_univ_three]
  obtain ⟨hd1, hd2⟩ := planar_drift_bounds hη hc hp2 hlo hrη
  obtain ⟨-, -, hlo', hhi'⟩ := constant_bounds
  have hcap : η ≤ 1 / 10 ^ 10 := hc
  have hv0 : 0 ≤ |x 2| := abs_nonneg _
  rw [abs_le] at hpert
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hsq : r ^ 2 + x 2 ^ 2 = η ^ 2 := by
      rw [← h, length3_sq, length3_sq]
      simp [planarPart, dotProduct, Fin.sum_univ_three]
      ring
    have hx2 : x 2 ^ 2 ≤ (η ^ 3 / 1000) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ hv0 hv 2
    have hη6 : (η ^ 3 / 1000) ^ 2 ≤ 0.01 * η ^ 2 := by
      have : η ^ 4 ≤ 1 := pow_le_one₀ hη.le (by linarith)
      nlinarith [sq_nonneg η]
    have hr2 : 0.99 * η ^ 2 ≤ r ^ 2 := by linarith
    have hneg : 0.508 * η ^ 2 - cLo * r ^ 2 ≤ -0.68 * η ^ 2 := by nlinarith
    have hA : 0.508 * η ^ 2 * r ^ 2 - cLo * r ^ 4 ≤ -0.68 * 0.99 * η ^ 4 := by
      have : 0.508 * η ^ 2 * r ^ 2 - cLo * r ^ 4 = r ^ 2 * (0.508 * η ^ 2 - cLo * r ^ 2) := by
        ring
      rw [this]
      nlinarith [mul_le_mul_of_nonneg_left hneg (sq_nonneg r), sq_nonneg η]
    have hB : 22 * r * |x 2| ≤ 0.022 * η ^ 4 := by
      have := mul_le_mul hrη hv hv0 hη.le
      nlinarith
    have hη4 : 0 < η ^ 4 := by positivity
    rw [hdot, hsplit]
    nlinarith [sq_nonneg (x 2)]
  · have hr4 : r ^ 4 = η ^ 4 / 625 := by rw [h]; ring
    have hr2 : r ^ 2 = η ^ 2 / 25 := by rw [h]; ring
    have hB : 22 * r * |x 2| ≤ 0.0044 * η ^ 4 := by
      rw [h]
      nlinarith
    have hη4 : 0 < η ^ 4 := by positivity
    rw [hsplit]
    rw [hr4, hr2] at hd2
    nlinarith
  · have hne : x 2 ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at h
      have : 0 < η ^ 3 / 1000 := by positivity
      linarith
    have : 0 < x 2 ^ 2 := by positivity
    linarith

/-- Membership in the neighbourhood in squared form. -/
theorem near_iff {η : ℝ} (hη : 0 ≤ η) (x : Coord) :
    x ∈ nearAnnulus η ↔ (η / 5) ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 ∧ x ⬝ᵥ x ≤ η ^ 2 ∧
      x 2 ^ 2 ≤ (η ^ 3 / 1000) ^ 2 := by
  have h1 : length3 (planarPart x) ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [length3_sq]
    simp [planarPart, dotProduct, Fin.sum_univ_three]
    ring
  change (η / 5 ≤ length3 (planarPart x) ∧ length3 x ≤ η ∧ |x 2| ≤ η ^ 3 / 1000) ↔ _
  rw [← h1, ← length3_sq, ← sq_abs (x 2),
    pow_le_pow_iff_left₀ (by positivity) (show (0 : ℝ) ≤ length3 (planarPart x) from
      norm_nonneg _) two_ne_zero,
    pow_le_pow_iff_left₀ (show (0 : ℝ) ≤ length3 x from norm_nonneg _) hη two_ne_zero,
    pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) two_ne_zero]

/-- Forward invariance from strict boundary behaviour: if finitely many differentiable functions
are nonpositive at time 0, and whenever all are nonpositive at a time t ≥ 0 each one that
vanishes has negative derivative, then all stay nonpositive for t ≥ 0. -/
theorem forward_of_boundary {ι : Type*} [Finite ι] {f f' : ι → ℝ → ℝ}
    (hf : ∀ i t, HasDerivAt (f i) (f' i t) t) (h0 : ∀ i, f i 0 ≤ 0)
    (hb : ∀ t, 0 ≤ t → (∀ j, f j t ≤ 0) → ∀ i, f i t = 0 → f' i t < 0) :
    ∀ t, 0 ≤ t → ∀ i, f i t ≤ 0 := by
  intro b hb0
  have hcont : ∀ i, Continuous (f i) := fun i =>
    continuous_iff_continuousAt.mpr fun t => (hf i t).continuousAt
  set S := {t : ℝ | ∀ i, f i t ≤ 0} with hS
  have hSc : IsClosed S := by
    have he : S = ⋂ i, {t | f i t ≤ 0} := by
      ext t
      simp [hS]
    rw [he]
    exact isClosed_iInter fun i => isClosed_le (hcont i) continuous_const
  have hsub := IsClosed.Icc_subset_of_forall_mem_nhdsWithin (a := 0) (b := b) (s := S)
    (hSc.inter isClosed_Icc) h0 (fun t ht => ?_)
  · exact hsub ⟨hb0, le_rfl⟩
  · have hall : ∀ i, ∀ᶠ u in 𝓝[>] t, f i u ≤ 0 := by
      intro i
      rcases (ht.1 i).lt_or_eq with hlt | heq
      · exact (((hcont i).continuousAt.eventually (gt_mem_nhds hlt)).filter_mono
          nhdsWithin_le_nhds).mono fun u hu => hu.le
      · have hd := hb t ht.2.1 ht.1 i heq
        have hs := hasDerivWithinAt_iff_tendsto_slope.mp
          ((hf i t).hasDerivWithinAt (s := Ioi t))
        rw [sdiff_singleton_eq_self (fun h => lt_irrefl t h)] at hs
        filter_upwards [hs.eventually (Iio_mem_nhds hd), self_mem_nhdsWithin] with u hu hut
        rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hut), zero_mul] at hu
        linarith
    exact Filter.eventually_all.mpr hall

/-- Theorem 1(2) off the plane, forward invariance: for every field G equal to k F_η on the
saturated ball (k > 0), each solution of ẋ = G(x) starting in the neighbourhood stays in it for
all forward time. -/
theorem near_forward {η k : ℝ} {G : Coord → Coord} (hη : 0 < η) (hc : η ≤ cap) (hk : 0 < k)
    (hG : ∀ x, length3 x ≤ η → G x = k • unitField η x) {δ : ℝ → Coord}
    (hδ : ∀ t, HasDerivAt δ (G (δ t)) t) (h0 : δ 0 ∈ nearAnnulus η) :
    ∀ t, 0 ≤ t → δ t ∈ nearAnnulus η := by
  have hi : ∀ t (j : Fin 3), HasDerivAt (fun s => δ s j) (G (δ t) j) t := fun t j =>
    hasDerivAt_pi.1 (hδ t) j
  let f : Fin 3 → ℝ → ℝ := ![fun t => δ t ⬝ᵥ δ t - η ^ 2,
    fun t => (η / 5) ^ 2 - (δ t 0 ^ 2 + δ t 1 ^ 2), fun t => δ t 2 ^ 2 - (η ^ 3 / 1000) ^ 2]
  let f' : Fin 3 → ℝ → ℝ := ![fun t => 2 * (δ t ⬝ᵥ G (δ t)),
    fun t => -(2 * (δ t 0 * G (δ t) 0 + δ t 1 * G (δ t) 1)),
    fun t => 2 * (δ t 2 * G (δ t) 2)]
  have hf : ∀ i t, HasDerivAt (f i) (f' i t) t := by
    intro i t
    fin_cases i
    · have h := (((hi t 0).mul (hi t 0)).add (((hi t 1).mul (hi t 1)).add
        ((hi t 2).mul (hi t 2)))).sub_const (η ^ 2)
      convert h using 1
      · funext s
        simp [f, dotProduct, Fin.sum_univ_three, add_assoc]
      · simp [f', dotProduct, Fin.sum_univ_three]
        ring
    · have h := (((hi t 0).pow 2).add ((hi t 1).pow 2)).const_sub ((η / 5) ^ 2)
      convert h using 1
      · simp [f]
      · simp [f']
        ring
    · have h := ((hi t 2).pow 2).sub_const ((η ^ 3 / 1000) ^ 2)
      convert h using 1
      · simp [f]
      · simp [f']
        ring
  have hmem : ∀ t, δ t ∈ nearAnnulus η ↔ ∀ i, f i t ≤ 0 := by
    intro t
    rw [near_iff hη.le, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
    simp only [f, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, sub_nonpos,
      IsEmpty.forall_iff, and_true]
    tauto
  have hb : ∀ t, 0 ≤ t → (∀ j, f j t ≤ 0) → ∀ i, f i t = 0 → f' i t < 0 := by
    intro t _ hall i hi0
    have hN := (hmem t).mpr hall
    obtain ⟨hsph, hcyl, hslab⟩ := near_boundary hη hc hN
    have hGe := hG _ hN.2.1
    fin_cases i
    · have hl : length3 (δ t) = η := by
        have h1 : δ t ⬝ᵥ δ t = η ^ 2 := by simp [f] at hi0; linarith
        rw [← length3_sq] at h1
        exact (pow_left_inj₀ (norm_nonneg _) hη.le two_ne_zero).mp h1
      have := hsph hl
      show 2 * (δ t ⬝ᵥ G (δ t)) < 0
      rw [hGe, dotProduct_smul, smul_eq_mul]
      nlinarith
    · have hl : length3 (planarPart (δ t)) = η / 5 := by
        have h1 : δ t 0 ^ 2 + δ t 1 ^ 2 = (η / 5) ^ 2 := by simp [f] at hi0; linarith
        have h2 : length3 (planarPart (δ t)) ^ 2 = (η / 5) ^ 2 := by
          rw [length3_sq, ← h1]
          simp [planarPart, dotProduct, Fin.sum_univ_three]
          ring
        exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2
      have := hcyl hl
      simp [planarPart, dotProduct, Fin.sum_univ_three] at this
      show -(2 * (δ t 0 * G (δ t) 0 + δ t 1 * G (δ t) 1)) < 0
      rw [hGe, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      nlinarith
    · have hl : |δ t 2| = η ^ 3 / 1000 := by
        have h1 : δ t 2 ^ 2 = (η ^ 3 / 1000) ^ 2 := by simp [f] at hi0; linarith
        rw [← sq_abs] at h1
        exact (pow_left_inj₀ (abs_nonneg _) (by positivity) two_ne_zero).mp h1
      have := hslab hl
      show 2 * (δ t 2 * G (δ t) 2) < 0
      rw [hGe, Pi.smul_apply, smul_eq_mul]
      nlinarith
  intro t ht
  exact (hmem t).mpr (forward_of_boundary hf (fun i => ((hmem 0).mp h0) i) hb t ht)

/-- Theorem 1(2) off the plane, vertical decay: for every field G equal to k F_η on the saturated
ball (k > 0), along a solution that stays in the ball for t ≥ 0, |x₃(t)| ≤ |x₃(0)| exp(-4 k t). -/
theorem near_vertical {η k : ℝ} {G : Coord → Coord} (hη : 0 < η) (hc : η ≤ cap) (hk : 0 < k)
    (hG : ∀ x, length3 x ≤ η → G x = k • unitField η x) {δ : ℝ → Coord}
    (hδ : ∀ t, HasDerivAt δ (G (δ t)) t) (hin : ∀ t, 0 ≤ t → length3 (δ t) ≤ η) :
    ∀ t, 0 ≤ t → |δ t 2| ≤ |δ 0 2| * Real.exp (-(4 * k * t)) := by
  set ψ : ℝ → ℝ := fun t => Real.exp (8 * k * t) * δ t 2 ^ 2 with hψ
  have hd : ∀ t, HasDerivAt ψ (Real.exp (8 * k * t) * (8 * k) * δ t 2 ^ 2 +
      Real.exp (8 * k * t) * (2 * δ t 2 * G (δ t) 2)) t := by
    intro t
    have h1 := ((hasDerivAt_id t).const_mul (8 * k)).exp
    have h2 := (hasDerivAt_pi.1 (hδ t) 2).pow 2
    convert h1.mul h2 using 1
    · funext s
      simp [hψ]
    · simp
  have hneg : ∀ t, 0 ≤ t → deriv ψ t ≤ 0 := by
    intro t ht
    rw [(hd t).deriv, hG _ (hin t ht), Pi.smul_apply, smul_eq_mul]
    have := unit_vertical_sign hη.le hc (hin t ht)
    have he := Real.exp_pos (8 * k * t)
    have h3 : 0 ≤ k * (-4 * δ t 2 ^ 2 - δ t 2 * unitField η (δ t) 2) :=
      mul_nonneg hk.le (by linarith)
    nlinarith [mul_nonneg he.le h3]
  have hanti : AntitoneOn ψ (Ici 0) := antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    (fun t ht => hneg t (by rw [interior_Ici] at ht; exact le_of_lt ht))
  intro t ht
  have h := hanti (show (0 : ℝ) ∈ Ici 0 from le_rfl) (show t ∈ Ici 0 from ht) ht
  simp only [hψ, mul_zero, Real.exp_zero, one_mul] at h
  have h2 : δ t 2 ^ 2 ≤ (|δ 0 2| * Real.exp (-(4 * k * t))) ^ 2 := by
    rw [mul_pow, sq_abs, sq (Real.exp _), ← Real.exp_add]
    have h3 := mul_le_mul_of_nonneg_right h (Real.exp_pos (-(8 * k * t))).le
    rw [mul_comm (Real.exp _) _, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      mul_one] at h3
    convert h3 using 3
    ring
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) two_ne_zero).mp
    (by rw [sq_abs]; exact h2)

/-- The horizontal part is the point minus its vertical component. -/
theorem planar_eq_sub (x : Coord) : planarPart x = x - x 2 • verticalDir :=
  eq_sub_of_add_eq (planar_split x)

/-- Theorem 1(2) off the plane, attraction: let G be globally Lipschitz and equal to k F_η on the
saturated ball (k > 0), and let γ attract the planar solutions of ẋ = G(x) that start in the
annulus, at the rate of `orbit_exists`. Every solution starting in the neighbourhood then comes
within (η log 5 + 2 |x₃(0)|) exp(-η² k t / 600) of γ at every time t ≥ 0. The proof compares the
horizontal part with the planar solution restarted from it at time 23 t / 24 (Grönwall, with
the Lipschitz constant 44 k in the sup norm) and uses the decay of x₃. -/
theorem near_attract {η k : ℝ} {K : ℝ≥0} {G : Coord → Coord} (hη : 0 < η) (hc : η ≤ cap)
    (hk : 0 < k) (hGl : LipschitzWith K G) (hG : ∀ x, length3 x ≤ η → G x = k • unitField η x)
    {γ : ℝ → Coord}
    (hatt : ∀ α : ℝ → Coord, (∀ t, HasDerivAt α (G (α t)) t) → α 0 ∈ planarAnnulus η →
      ∀ t, 0 ≤ t → ∃ s, length3 (α t - γ s) ≤
        η * Real.log 5 * Real.exp (-(η ^ 2 * k * t / 25)))
    {δ : ℝ → Coord} (hδ : ∀ t, HasDerivAt δ (G (δ t)) t) (h0 : δ 0 ∈ nearAnnulus η) :
    ∀ t, 0 ≤ t → ∃ s, length3 (δ t - γ s) ≤
      (η * Real.log 5 + 2 * |δ 0 2|) * Real.exp (-(η ^ 2 * k * t / 600)) := by
  have hN := near_forward hη hc hk hG hδ h0
  have hv := near_vertical hη hc hk hG hδ (fun t ht => (hN t ht).2.1)
  have hcap : η ≤ 1 / 10 ^ 10 := hc
  intro t ht
  set t₀ := 23 * t / 24 with ht₀
  have ht₀0 : 0 ≤ t₀ := by positivity
  have hβA : ∀ s, 0 ≤ s → planarPart (δ s) ∈ planarAnnulus η := fun s hs =>
    ⟨(planar_part_props (δ s) 0 0).2.2.1, (hN s hs).1,
      (planar_part_props (δ s) 0 0).2.2.2.1.trans (hN s hs).2.1⟩
  obtain ⟨α₀, ⟨hα0, hαd⟩, -⟩ := ode_lipschitz_existsUnique hGl (planarPart (δ t₀))
  have hαd' : ∀ s, HasDerivAt (fun u => α₀ (u - t₀)) (G (α₀ (s - t₀))) s := fun s =>
    HasDerivAt.comp_sub_const s t₀ (hαd (s - t₀))
  have hαA : ∀ s, t₀ ≤ s → α₀ (s - t₀) ∈ planarAnnulus η := fun s hs =>
    annulus_forward hη hc hk hGl hG hαd (by rw [hα0]; exact hβA t₀ ht₀0) (s - t₀) (by linarith)
  have hβd : ∀ s, HasDerivAt (fun u => planarPart (δ u)) (planarPart (G (δ s))) s := by
    intro s
    have h1 := (hδ s).sub ((hasDerivAt_pi.1 (hδ s) 2).smul_const verticalDir)
    convert h1 using 1
    · funext u
      rw [planar_eq_sub]
      rfl
    · rw [planar_eq_sub]
  have hK : (0 : ℝ) ≤ 44 * k := by positivity
  have hlip : LipschitzOnWith ⟨44 * k, hK⟩ G {x | length3 x ≤ η} := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [dist_eq_norm, dist_eq_norm, hG x hx, hG y hy, ← smul_sub]
    refine (norm_le_length3 _).trans ?_
    rw [length3_smul, abs_of_pos hk]
    have h1 := unit_lipschitz_ball hη.le hc hx hy
    have h2 := length3_le_two_norm (x - y)
    show k * length3 (unitField η x - unitField η y) ≤ 44 * k * ‖x - y‖
    nlinarith
  set ε := 22 * k * |δ 0 2| * Real.exp (-(4 * k * t₀)) with hε
  have hbound : ∀ s ∈ Ico t₀ t,
      dist (planarPart (G (δ s))) (G (planarPart (δ s))) ≤ ε := by
    intro s hs
    have hs0 : 0 ≤ s := ht₀0.trans hs.1
    have hδB := (hN s hs0).2.1
    have hβB : length3 (planarPart (δ s)) ≤ η := (hβA s hs0).2.2
    rw [dist_eq_norm, hG _ hδB, hG _ hβB]
    have hFβ : planarPart (unitField η (planarPart (δ s))) = unitField η (planarPart (δ s)) := by
      have h2 : unitField η (planarPart (δ s)) 2 = 0 :=
        horizontal_field _ η _ (planar_part_props (δ s) 0 0).2.2.1
      rw [planar_eq_sub (unitField η _), h2, zero_smul, sub_zero]
    have he : planarPart (k • unitField η (δ s)) - k • unitField η (planarPart (δ s)) =
        k • planarPart (unitField η (δ s) - unitField η (planarPart (δ s))) := by
      rw [(planar_part_props _ (unitField η (planarPart (δ s))) k).1,
        (planar_part_props (unitField η (δ s)) 0 k).2.1, hFβ, smul_sub]
    refine (norm_le_length3 _).trans ?_
    rw [he, length3_smul, abs_of_pos hk]
    have h1 := (planar_part_props (unitField η (δ s) - unitField η (planarPart (δ s))) 0 0).2.2.2.1
    have h2 := unit_lipschitz_ball hη.le hc hδB hβB
    rw [(planar_part_props (δ s) 0 0).2.2.2.2] at h2
    have h4 := hv s hs0
    have h5 : Real.exp (-(4 * k * s)) ≤ Real.exp (-(4 * k * t₀)) :=
      Real.exp_le_exp.mpr (by nlinarith [hs.1])
    have h6 := mul_le_mul_of_nonneg_left h5 (abs_nonneg (δ 0 2))
    have h7 : 0 ≤ length3 (planarPart (unitField η (δ s) - unitField η (planarPart (δ s)))) :=
      norm_nonneg _
    rw [hε]
    nlinarith
  have hgr := dist_le_of_approx_trajectories_ODE_of_mem (v := fun _ => G)
    (s := fun _ => {x | length3 x ≤ η}) (K := ⟨44 * k, hK⟩) (f := fun u => planarPart (δ u))
    (f' := fun u => planarPart (G (δ u))) (g := fun u => α₀ (u - t₀))
    (g' := fun u => G (α₀ (u - t₀))) (a := t₀) (b := t) (εf := ε) (εg := 0) (δ := 0)
    (fun _ _ => hlip) (fun u _ => (hβd u).continuousAt.continuousWithinAt)
    (fun u _ => (hβd u).hasDerivWithinAt) hbound
    (fun u hu => (hβA u (ht₀0.trans hu.1)).2.2)
    (fun u _ => (hαd' u).continuousAt.continuousWithinAt) (fun u _ => (hαd' u).hasDerivWithinAt)
    (fun u _ => by simp) (fun u hu => (hαA u hu.1).2.2) (by simp [hα0]) t
    ⟨by linarith, le_rfl⟩
  replace hgr : dist (planarPart (δ t)) (α₀ (t - t₀)) ≤
      gronwallBound 0 (44 * k) (ε + 0) (t - t₀) := hgr
  rw [gronwallBound_of_K_ne_0 (show (44 * k : ℝ) ≠ 0 by positivity)] at hgr
  simp only [zero_mul, zero_add, add_zero] at hgr
  obtain ⟨s, hs⟩ := hatt α₀ hαd (by rw [hα0]; exact hβA t₀ ht₀0) (t - t₀) (by linarith)
  refine ⟨s, ?_⟩
  have hsplit : δ t - γ s = (δ t - planarPart (δ t)) +
      ((planarPart (δ t) - α₀ (t - t₀)) + (α₀ (t - t₀) - γ s)) := by abel
  have hE1 : Real.exp (-(4 * k * t)) ≤ Real.exp (-(η ^ 2 * k * t / 600)) := by
    apply Real.exp_le_exp.mpr
    have : η ^ 2 ≤ 1 := pow_le_one₀ hη.le (by linarith)
    nlinarith [mul_nonneg hk.le ht]
  have hE2 : Real.exp (-(2 * k * t)) ≤ Real.exp (-(η ^ 2 * k * t / 600)) := by
    apply Real.exp_le_exp.mpr
    have : η ^ 2 ≤ 1 := pow_le_one₀ hη.le (by linarith)
    nlinarith [mul_nonneg hk.le ht]
  have hE3 : Real.exp (-(η ^ 2 * k * (t - t₀) / 25)) = Real.exp (-(η ^ 2 * k * t / 600)) := by
    congr 1
    rw [ht₀]
    ring
  have hd1 : length3 (δ t - planarPart (δ t)) ≤ |δ 0 2| * Real.exp (-(η ^ 2 * k * t / 600)) := by
    rw [(planar_part_props (δ t) 0 0).2.2.2.2]
    exact (hv t ht).trans (mul_le_mul_of_nonneg_left hE1 (abs_nonneg _))
  have hd2 : length3 (planarPart (δ t) - α₀ (t - t₀)) ≤
      |δ 0 2| * Real.exp (-(η ^ 2 * k * t / 600)) := by
    refine (length3_le_two_norm _).trans ?_
    rw [← dist_eq_norm]
    have hexp : ε / (44 * k) * (Real.exp (44 * k * (t - t₀)) - 1) ≤
        |δ 0 2| / 2 * Real.exp (-(2 * k * t)) := by
      have he : ε / (44 * k) = |δ 0 2| / 2 * Real.exp (-(4 * k * t₀)) := by
        rw [hε]
        field_simp
        ring
      rw [he]
      have h1 : Real.exp (-(4 * k * t₀)) * Real.exp (44 * k * (t - t₀)) =
          Real.exp (-(2 * k * t)) := by
        rw [← Real.exp_add, ht₀]
        congr 1
        ring
      have h2 : 0 ≤ |δ 0 2| / 2 * Real.exp (-(4 * k * t₀)) := by positivity
      nlinarith [Real.exp_pos (-(4 * k * t₀))]
    nlinarith [abs_nonneg (δ 0 2), Real.exp_pos (-(2 * k * t))]
  have hd3 : length3 (α₀ (t - t₀) - γ s) ≤
      η * Real.log 5 * Real.exp (-(η ^ 2 * k * t / 600)) := by
    rw [← hE3]
    exact hs
  rw [hsplit]
  refine (length3_add_le _ _).trans ?_
  refine (add_le_add hd1 ((length3_add_le _ _).trans (add_le_add hd2 hd3))).trans ?_
  apply le_of_eq
  ring

/-- The planar annulus lies in the neighbourhood. -/
theorem planar_near {η : ℝ} (hη : 0 ≤ η) {x : Coord} (hx : x ∈ planarAnnulus η) :
    x ∈ nearAnnulus η := by
  have he : planarPart x = x := by rw [planar_eq_sub, hx.1, zero_smul, sub_zero]
  refine ⟨by rw [he]; exact hx.2.1, hx.2.2, ?_⟩
  rw [hx.1, abs_zero]
  positivity

/-- A periodic solution in the annulus of a field equal to k F_η (k > 0) on the saturated ball
stays strictly inside the annulus: its length lies in [m, M] with η/5 < m and M < η. At a
maximum (minimum) of the length the radial derivative vanishes, while the field points strictly
inward on the outer circle and strictly outward on the inner one. -/
theorem orbit_interior {η k T : ℝ} {G : Coord → Coord} (hη : 0 < η) (hc : η ≤ cap) (hk : 0 < k)
    (hG : ∀ x, length3 x ≤ η → G x = k • unitField η x) (hT : 0 < T) {γ : ℝ → Coord}
    (hγ : ∀ t, HasDerivAt γ (G (γ t)) t) (hp : Function.Periodic γ T)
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
  have hdotG : ∀ t, γ t ⬝ᵥ G (γ t) = k * (γ t ⬝ᵥ unitField η (γ t)) := fun t => by
    rw [hG _ (hA t).2.2, dotProduct_smul, smul_eq_mul]
  have hpl : ∀ t, planarPart (γ t) = γ t := fun t => by
    rw [planar_eq_sub, (hA t).1, zero_smul, sub_zero]
  obtain ⟨t₁, ht₁, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le) hfc.continuousOn
  obtain ⟨t₂, ht₂, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT.le) hfc.continuousOn
  have hmax' : IsMaxOn f univ t₁ := fun t _ => hglob t₁ ht₁ t (fun s hs => hmax hs)
  have hmin' : IsMinOn f univ t₂ := fun t _ => hglob' t₂ ht₂ t (fun s hs => hmin hs)
  have hz1 := (hmax'.isLocalMax univ_mem).hasDerivAt_eq_zero (hfd t₁)
  have hz2 := (hmin'.isLocalMin univ_mem).hasDerivAt_eq_zero (hfd t₂)
  obtain ⟨hout, -, -⟩ := near_boundary hη hc (planar_near hη.le (hA t₁))
  obtain ⟨-, hin, -⟩ := near_boundary hη hc (planar_near hη.le (hA t₂))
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

/-- The neighbourhood contains the closed ball of radius min (η - M) (m - η/5) (η³/1000) around
any point y of the plane with m ≤ ‖y‖ ≤ M. -/
theorem near_of_close {η m M : ℝ} {x y : Coord} (hy2 : y 2 = 0) (hm : m ≤ length3 y)
    (hM : length3 y ≤ M)
    (hx : length3 (x - y) ≤ min (min (η - M) (m - η / 5)) (η ^ 3 / 1000)) :
    x ∈ nearAnnulus η := by
  have h1 : length3 (x - y) ≤ η - M := (min_le_left _ _).trans (min_le_left _ _) |>.trans' hx
  have h2 : length3 (x - y) ≤ m - η / 5 := (min_le_left _ _).trans (min_le_right _ _) |>.trans' hx
  have h3 : length3 (x - y) ≤ η ^ 3 / 1000 := hx.trans (min_le_right _ _)
  have hpy : planarPart y = y := by rw [planar_eq_sub, hy2, zero_smul, sub_zero]
  have hsym : length3 (y - x) = length3 (x - y) := by
    rw [← neg_sub, show -(x - y) = (-1 : ℝ) • (x - y) by simp, length3_smul]
    simp
  refine ⟨?_, ?_, ?_⟩
  · have e : y = planarPart x + planarPart (y - x) := by
      rw [(planar_part_props y x 0).1, hpy]
      abel
    have h4 := length3_add_le (planarPart x) (planarPart (y - x))
    have h5 := (planar_part_props (y - x) 0 0).2.2.2.1
    rw [← e] at h4
    rw [hsym] at h5
    linarith
  · have h4 := length3_add_le y (x - y)
    rw [add_sub_cancel] at h4
    linarith
  · have h4 : |x 2| = |(x - y) 2| := by simp [hy2]
    have h5 := (norm_le_pi_norm (x - y) 2).trans (norm_le_length3 (x - y))
    rw [Real.norm_eq_abs] at h5
    linarith

/-- Theorem 1(2) off the plane (Proposition 3 in three dimensions), at any cap c > 0. The periodic
orbit γ of `orbit_exists` (for the eight losses multiplied by 2c, and for the unscaled losses at
cap c ≤ 1/2) lies strictly inside the annulus and has vertical multiplier
exp(-c ∫₀ᵀ λ(γ t) dt) in (0, exp(-4 c T)] ⊂ (0, 1). Every solution of either flow that starts in
the neighbourhood {η/5 ≤ ‖x'‖, ‖x‖ ≤ η, |x₃| ≤ η³/1000} stays in it (so in the saturated ball),
satisfies |x₃(t)| ≤ |x₃(0)| exp(-4 c t), and comes within
(η log 5 + 2 |x₃(0)|) exp(-η² c t / 600) of the orbit at every time t ≥ 0. The neighbourhood
contains every point within some distance ρ > 0 of the orbit. -/
theorem orbit_near {η c : ℝ} (hη : 0 < η) (hc : η ≤ cap) (hc0 : 0 < c) :
    ∃ γ : ℝ → Coord, ∃ T > 0, (∀ t, HasDerivAt γ (flowCapField c η (γ t)) t) ∧
      (c ≤ 1 / 2 → ∀ t, HasDerivAt γ (clippedField c η (γ t)) t) ∧
      Function.Periodic γ T ∧ (∀ t, γ t ∈ planarAnnulus η) ∧ (∀ t ∈ Ioo 0 T, γ t ≠ γ 0) ∧
      (∀ t, η / 5 < length3 (γ t) ∧ length3 (γ t) < η) ∧
      0 < Real.exp (-(c * ∫ t in (0)..T, verticalRate η (γ t))) ∧
      Real.exp (-(c * ∫ t in (0)..T, verticalRate η (γ t))) ≤ Real.exp (-(4 * c * T)) ∧
      Real.exp (-(4 * c * T)) < 1 ∧
      (∀ δ : ℝ → Coord, ((∀ t, HasDerivAt δ (flowCapField c η (δ t)) t) ∨
          (c ≤ 1 / 2 ∧ ∀ t, HasDerivAt δ (clippedField c η (δ t)) t)) →
        δ 0 ∈ nearAnnulus η → ∀ t, 0 ≤ t →
          δ t ∈ nearAnnulus η ∧ |δ t 2| ≤ |δ 0 2| * Real.exp (-(4 * c * t)) ∧
          ∃ s, length3 (δ t - γ s) ≤
            (η * Real.log 5 + 2 * |δ 0 2|) * Real.exp (-(η ^ 2 * c * t / 600))) ∧
      ∃ ρ > 0, ∀ x : Coord, (∃ s, length3 (x - γ s) ≤ ρ) → x ∈ nearAnnulus η := by
  obtain ⟨γ, T, hT, hd, hd', hp, hA, hmin, hatt⟩ := orbit_exists hη hc hc0
  have hγc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  obtain ⟨hm1, hm2, hm3⟩ := vertical_multiplier hη.le hc hc0 hT hγc fun t => (hA t).2.2
  obtain ⟨m, M, hm, hM, hmM⟩ := orbit_interior hη hc hc0
    (fun x hx => cap_wide hη.le hc hc0 x (by linarith)) hT hd hp hA
  have hρ : 0 < min (min (η - M) (m - η / 5)) (η ^ 3 / 1000) :=
    lt_min (lt_min (by linarith) (by linarith)) (by positivity)
  have htube : ∃ ρ > 0, ∀ x : Coord, (∃ s, length3 (x - γ s) ≤ ρ) → x ∈ nearAnnulus η :=
    ⟨_, hρ, fun x ⟨s, hs⟩ => near_of_close (hA s).1 (hmM s).1 (hmM s).2 hs⟩
  have hint : ∀ t, η / 5 < length3 (γ t) ∧ length3 (γ t) < η := fun t =>
    ⟨hm.trans_le (hmM t).1, (hmM t).2.trans_lt hM⟩
  have key : ∀ (K : ℝ≥0) (G : Coord → Coord), LipschitzWith K G →
      (∀ x, length3 x ≤ η → G x = c • unitField η x) →
      (∀ α : ℝ → Coord, (∀ t, HasDerivAt α (G (α t)) t) → α 0 ∈ planarAnnulus η →
        ∀ t, 0 ≤ t → ∃ s, length3 (α t - γ s) ≤
          η * Real.log 5 * Real.exp (-(η ^ 2 * c * t / 25))) →
      ∀ δ : ℝ → Coord, (∀ t, HasDerivAt δ (G (δ t)) t) → δ 0 ∈ nearAnnulus η → ∀ t, 0 ≤ t →
        δ t ∈ nearAnnulus η ∧ |δ t 2| ≤ |δ 0 2| * Real.exp (-(4 * c * t)) ∧
        ∃ s, length3 (δ t - γ s) ≤
          (η * Real.log 5 + 2 * |δ 0 2|) * Real.exp (-(η ^ 2 * c * t / 600)) := by
    intro K G hGl hG hatt' δ hδ h0 t ht
    have hN := near_forward hη hc hc0 hG hδ h0
    exact ⟨hN t ht, near_vertical hη hc hc0 hG hδ (fun s hs => (hN s hs).2.1) t ht,
      near_attract hη hc hc0 hGl hG hatt' hδ h0 t ht⟩
  refine ⟨γ, T, hT, hd, hd', hp, hA, hmin, hint, hm1, hm2, hm3, fun δ hδ h0 => ?_, htube⟩
  rcases hδ with h | ⟨h1, h⟩
  · obtain ⟨K, hK⟩ := (flow_eight_lipschitz (c := 1 / 2) (by norm_num) η).1
    have he : flowCapField c η = fun x => (2 * c) • clippedField (1 / 2) η x :=
      funext (flow_cap_scale hc0 η)
    have hl : LipschitzWith (‖2 * c‖₊ * K) (flowCapField c η) := by
      rw [he]
      exact (lipschitzWith_smul (2 * c)).comp hK
    exact key _ _ hl (fun x hx => cap_wide hη.le hc hc0 x (by linarith))
      (fun α hα hα0 => (hatt α (Or.inl hα) hα0).1) δ h h0
  · obtain ⟨K, hK⟩ := (flow_eight_lipschitz hc0 η).1
    exact key K _ hK (planar_saturated hη.le hc h1)
      (fun α hα hα0 => (hatt α (Or.inr ⟨h1, hα⟩) hα0).1) δ h h0

end Clipping
