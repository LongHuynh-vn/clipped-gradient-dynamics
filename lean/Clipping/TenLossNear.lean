module

public import Clipping.TenLossOrbit

@[expose] public section
noncomputable section
namespace Clipping
open Matrix WithLp Set Filter
open scoped Topology NNReal

/-- The vertical component is at most the Euclidean length. -/
theorem abs_vert_le (v : Coord) : |v 2| ≤ length3 v := by
  have h := (norm_le_pi_norm v 2).trans (norm_le_length3 v)
  rwa [Real.norm_eq_abs] at h

/-- Vertical contraction for a perturbed unit field F_η + R, where R has zero vertical component on
the plane and is ε-Lipschitz on the saturated ball with ε ≤ 1: x₃ (F_η + R)₃(x) ≤ -3 x₃². -/
theorem shift_vertical_sign {η ε : ℝ} {R : Coord → Coord} (hη : 0 ≤ η) (hc : η ≤ cap)
    (hε : ε ≤ 1) (hR0 : ∀ x, x 2 = 0 → length3 x ≤ η → R x 2 = 0)
    (hR2 : ∀ x y, length3 x ≤ η → length3 y ≤ η → length3 (R x - R y) ≤ ε * length3 (x - y))
    {x : Coord} (hx : length3 x ≤ η) :
    x 2 * (unitField η x + R x) 2 ≤ -3 * x 2 ^ 2 := by
  obtain ⟨-, -, hp2, hple, hdiff⟩ := planar_part_props x x 0
  have hF := unit_vertical_sign hη hc hx
  have h0 := hR0 _ hp2 (hple.trans hx)
  have hR := hR2 x (planarPart x) hx (hple.trans hx)
  rw [hdiff] at hR
  have h3 : |R x 2| ≤ |x 2| := by
    have h := abs_vert_le (R x - R (planarPart x))
    rw [Pi.sub_apply, h0, sub_zero] at h
    have h5 : ε * |x 2| ≤ |x 2| := mul_le_of_le_one_left (abs_nonneg _) hε
    linarith
  have h4 : x 2 * R x 2 ≤ x 2 ^ 2 := by
    have h6 : |x 2 * R x 2| ≤ |x 2| * |x 2| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    have h7 : |x 2| * |x 2| = x 2 ^ 2 := by rw [← sq, sq_abs]
    linarith [le_abs_self (x 2 * R x 2)]
  rw [Pi.add_apply, mul_add]
  linarith

/-- A field equal to k (F_η + R) on the saturated ball, with R radial on the annulus, equals
k (F_η - η² κ x) on the annulus. -/
theorem shift_on_annulus {η k : ℝ} {κ : ℝ → ℝ} {R G : Coord → Coord}
    (hR1 : ∀ x ∈ planarAnnulus η, R x = -(η ^ 2 * κ (Real.log (length3 x / η))) • x)
    (hG : ∀ x, length3 x ≤ η → G x = k • (unitField η x + R x)) :
    ∀ x ∈ planarAnnulus η, G x = k • shiftUnit η κ x := by
  intro x hx
  rw [hG x hx.2.2, hR1 x hx, shiftUnit, neg_smul, ← sub_eq_add_neg]

/-- Boundary behaviour of the neighbourhood for a perturbed unit field F_η + R: R is radial with a
small shift on the annulus, has zero vertical component on the plane and is ε-Lipschitz on the
saturated ball (ε ≤ 1). At a point of the neighbourhood F_η + R points strictly inward on the
sphere ‖x‖ = η, strictly outward (horizontally) on the cylinder ‖x'‖ = η/5, and strictly toward
the plane on |x₃| = η³/1000. -/
theorem shift_boundary {η ε : ℝ} {κ : ℝ → ℝ} {R : Coord → Coord} (hη : 0 < η) (hc : η ≤ cap)
    (hκ : smallShift κ) (hε : ε ≤ 1)
    (hR0 : ∀ x, x 2 = 0 → length3 x ≤ η → R x 2 = 0)
    (hR1 : ∀ x ∈ planarAnnulus η, R x = -(η ^ 2 * κ (Real.log (length3 x / η))) • x)
    (hR2 : ∀ x y, length3 x ≤ η → length3 y ≤ η → length3 (R x - R y) ≤ ε * length3 (x - y))
    {x : Coord} (hx : x ∈ nearAnnulus η) :
    (length3 x = η → x ⬝ᵥ (unitField η x + R x) < 0) ∧
    (length3 (planarPart x) = η / 5 → 0 < planarPart x ⬝ᵥ (unitField η x + R x)) ∧
    (|x 2| = η ^ 3 / 1000 → x 2 * (unitField η x + R x) 2 < 0) := by
  obtain ⟨hlo, hhi, hv⟩ := hx
  obtain ⟨-, -, hp2, hple, hdiff⟩ := planar_part_props x x 0
  have hsign := shift_vertical_sign hη.le hc hε hR0 hR2 hhi
  have hr0 : 0 ≤ length3 (planarPart x) := norm_nonneg _
  have hrη : length3 (planarPart x) ≤ η := hple.trans hhi
  have hA : planarPart x ∈ planarAnnulus η := ⟨hp2, hlo, hrη⟩
  have hr5 : 0 < length3 (planarPart x) := lt_of_lt_of_le (by positivity) hlo
  have hlogs : Real.log (length3 (planarPart x) / η) ∈ Icc (-Real.log 5) 0 := by
    refine ⟨?_, Real.log_nonpos (by positivity) ((div_le_one hη).mpr hrη)⟩
    rw [← Real.log_inv, inv_eq_one_div]
    exact Real.log_le_log (by norm_num) ((le_div_iff₀ hη).mpr (by linarith))
  obtain ⟨-, -, hk, -⟩ := hκ _ hlogs
  have hmb : -(η ^ 2 * κ (Real.log (length3 (planarPart x) / η))) ≤ η ^ 2 / 100 := by
    have h1 := neg_le_abs (κ (Real.log (length3 (planarPart x) / η)))
    nlinarith [sq_nonneg η]
  have hmb' : -(η ^ 2 / 100) ≤ -(η ^ 2 * κ (Real.log (length3 (planarPart x) / η))) := by
    have h1 := le_abs_self (κ (Real.log (length3 (planarPart x) / η)))
    nlinarith [sq_nonneg η]
  have hRp : planarPart x ⬝ᵥ R (planarPart x) =
      -(η ^ 2 * κ (Real.log (length3 (planarPart x) / η))) * length3 (planarPart x) ^ 2 := by
    rw [hR1 _ hA, dotProduct_smul, smul_eq_mul, length3_sq]
  have hpert : |planarPart x ⬝ᵥ ((unitField η x + R x) -
      (unitField η (planarPart x) + R (planarPart x)))| ≤
      23 * length3 (planarPart x) * |x 2| := by
    refine (dot_abs_le _ _).trans ?_
    have h1 := unit_lipschitz_ball hη.le hc hhi hrη
    have h2 := hR2 x (planarPart x) hhi hrη
    rw [hdiff] at h1 h2
    have h3 : (unitField η x + R x) - (unitField η (planarPart x) + R (planarPart x)) =
        (unitField η x - unitField η (planarPart x)) + (R x - R (planarPart x)) := by abel
    rw [h3]
    have h4 := length3_add_le (unitField η x - unitField η (planarPart x))
      (R x - R (planarPart x))
    have h5 : ε * |x 2| ≤ |x 2| := mul_le_of_le_one_left (abs_nonneg _) hε
    have h6 : length3 ((unitField η x - unitField η (planarPart x)) +
        (R x - R (planarPart x))) ≤ 23 * |x 2| := by linarith
    calc length3 (planarPart x) * length3 ((unitField η x - unitField η (planarPart x)) +
          (R x - R (planarPart x)))
        ≤ length3 (planarPart x) * (23 * |x 2|) := mul_le_mul_of_nonneg_left h6 hr0
      _ = 23 * length3 (planarPart x) * |x 2| := by ring
  have hsplit : planarPart x ⬝ᵥ (unitField η x + R x) =
      planarPart x ⬝ᵥ unitField η (planarPart x) + planarPart x ⬝ᵥ R (planarPart x) +
      planarPart x ⬝ᵥ ((unitField η x + R x) -
        (unitField η (planarPart x) + R (planarPart x))) := by
    simp only [dotProduct_sub, dotProduct_add]
    ring
  have hdot : x ⬝ᵥ (unitField η x + R x) =
      planarPart x ⬝ᵥ (unitField η x + R x) + x 2 * (unitField η x + R x) 2 := by
    simp [planarPart, dotProduct, Fin.sum_univ_three]
  obtain ⟨hd1, hd2⟩ := planar_drift_bounds hη hc hp2 hlo hrη
  obtain ⟨-, -, hlo', hhi'⟩ := constant_bounds
  have hcap : η ≤ 1 / 10 ^ 10 := hc
  have hv0 : 0 ≤ |x 2| := abs_nonneg _
  rw [abs_le] at hpert
  have hη4 : 0 < η ^ 4 := by positivity
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hsq : length3 (planarPart x) ^ 2 + x 2 ^ 2 = η ^ 2 := by
      rw [← h, length3_sq, length3_sq]
      simp [planarPart, dotProduct, Fin.sum_univ_three]
      ring
    have hx2 : x 2 ^ 2 ≤ (η ^ 3 / 1000) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ hv0 hv 2
    have hη6 : (η ^ 3 / 1000) ^ 2 ≤ 0.01 * η ^ 2 := by
      have : η ^ 4 ≤ 1 := pow_le_one₀ hη.le (by linarith)
      nlinarith [sq_nonneg η]
    have hr2 : 0.99 * η ^ 2 ≤ length3 (planarPart x) ^ 2 := by linarith
    have hr2' : length3 (planarPart x) ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ hr0 hrη 2
    have hneg : 0.508 * η ^ 2 - cLo * length3 (planarPart x) ^ 2 ≤ -0.68 * η ^ 2 := by
      nlinarith
    have hA' : 0.508 * η ^ 2 * length3 (planarPart x) ^ 2 - cLo * length3 (planarPart x) ^ 4 ≤
        -0.68 * 0.99 * η ^ 4 := by
      have : 0.508 * η ^ 2 * length3 (planarPart x) ^ 2 - cLo * length3 (planarPart x) ^ 4 =
          length3 (planarPart x) ^ 2 * (0.508 * η ^ 2 - cLo * length3 (planarPart x) ^ 2) := by
        ring
      rw [this]
      nlinarith [mul_le_mul_of_nonneg_left hneg (sq_nonneg (length3 (planarPart x))),
        sq_nonneg η]
    have hB : 23 * length3 (planarPart x) * |x 2| ≤ 0.023 * η ^ 4 := by
      have := mul_le_mul hrη hv hv0 hη.le
      nlinarith
    have hC : -(η ^ 2 * κ (Real.log (length3 (planarPart x) / η))) *
        length3 (planarPart x) ^ 2 ≤ 0.01 * η ^ 4 := by
      have h1 := mul_le_mul_of_nonneg_right hmb (sq_nonneg (length3 (planarPart x)))
      have h2 := mul_le_mul_of_nonneg_left hr2' (show 0 ≤ η ^ 2 / 100 by positivity)
      nlinarith
    have hz : x 2 * (unitField η x + R x) 2 ≤ 0 := by linarith [sq_nonneg (x 2)]
    rw [hdot, hsplit, hRp]
    linarith only [hd1, hA', hC, hB, hpert.2, hz, hη4]
  · have hr4 : length3 (planarPart x) ^ 4 = η ^ 4 / 625 := by rw [h]; ring
    have hr2 : length3 (planarPart x) ^ 2 = η ^ 2 / 25 := by rw [h]; ring
    have hB : 23 * length3 (planarPart x) * |x 2| ≤ 0.0046 * η ^ 4 := by
      rw [h]
      calc 23 * (η / 5) * |x 2| ≤ 23 * (η / 5) * (η ^ 3 / 1000) :=
            mul_le_mul_of_nonneg_left hv (by positivity)
        _ = 0.0046 * η ^ 4 := by ring
    have hC : -(η ^ 2 / 100) * (η ^ 2 / 25) ≤
        -(η ^ 2 * κ (Real.log (length3 (planarPart x) / η))) * length3 (planarPart x) ^ 2 := by
      rw [hr2]
      exact mul_le_mul_of_nonneg_right hmb' (by positivity)
    have hD : cHi * (η ^ 4 / 625) ≤ 8.25 * (η ^ 4 / 625) :=
      mul_le_mul_of_nonneg_right hhi'.le (by positivity)
    rw [hsplit, hRp]
    rw [hr4, hr2] at hd2
    linarith only [hd2, hD, hC, hpert.1, hB, hη4]
  · have hne : x 2 ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at h
      have : 0 < η ^ 3 / 1000 := by positivity
      linarith
    have : 0 < x 2 ^ 2 := by positivity
    linarith

/-- Forward invariance of the neighbourhood for every field G equal to k (F_η + R) on the saturated
ball (k > 0), with R as in `shift_boundary`. -/
theorem shift_near_forward {η ε k : ℝ} {κ : ℝ → ℝ} {R G : Coord → Coord} (hη : 0 < η)
    (hc : η ≤ cap) (hκ : smallShift κ) (hε : ε ≤ 1) (hk : 0 < k)
    (hR0 : ∀ x, x 2 = 0 → length3 x ≤ η → R x 2 = 0)
    (hR1 : ∀ x ∈ planarAnnulus η, R x = -(η ^ 2 * κ (Real.log (length3 x / η))) • x)
    (hR2 : ∀ x y, length3 x ≤ η → length3 y ≤ η → length3 (R x - R y) ≤ ε * length3 (x - y))
    (hG : ∀ x, length3 x ≤ η → G x = k • (unitField η x + R x)) {δ : ℝ → Coord}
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
    obtain ⟨hsph, hcyl, hslab⟩ := shift_boundary hη hc hκ hε hR0 hR1 hR2 hN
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
      simp only [planarPart, dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul,
        add_zero] at this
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

/-- Vertical decay for a field G equal to k (F_η + R) on the saturated ball (k > 0): along a
solution that stays in the ball for t ≥ 0, |x₃(t)| ≤ |x₃(0)| exp(-3 k t). -/
theorem shift_near_vertical {η ε k : ℝ} {R G : Coord → Coord} (hη : 0 < η) (hc : η ≤ cap)
    (hε : ε ≤ 1) (hk : 0 < k) (hR0 : ∀ x, x 2 = 0 → length3 x ≤ η → R x 2 = 0)
    (hR2 : ∀ x y, length3 x ≤ η → length3 y ≤ η → length3 (R x - R y) ≤ ε * length3 (x - y))
    (hG : ∀ x, length3 x ≤ η → G x = k • (unitField η x + R x)) {δ : ℝ → Coord}
    (hδ : ∀ t, HasDerivAt δ (G (δ t)) t) (hin : ∀ t, 0 ≤ t → length3 (δ t) ≤ η) :
    ∀ t, 0 ≤ t → |δ t 2| ≤ |δ 0 2| * Real.exp (-(3 * k * t)) := by
  set ψ : ℝ → ℝ := fun t => Real.exp (6 * k * t) * δ t 2 ^ 2 with hψ
  have hd : ∀ t, HasDerivAt ψ (Real.exp (6 * k * t) * (6 * k) * δ t 2 ^ 2 +
      Real.exp (6 * k * t) * (2 * δ t 2 * G (δ t) 2)) t := by
    intro t
    have h1 := ((hasDerivAt_id t).const_mul (6 * k)).exp
    have h2 := (hasDerivAt_pi.1 (hδ t) 2).pow 2
    convert h1.mul h2 using 1
    · funext s
      simp [hψ]
    · simp
  have hneg : ∀ t, 0 ≤ t → deriv ψ t ≤ 0 := by
    intro t ht
    rw [(hd t).deriv, hG _ (hin t ht), Pi.smul_apply, smul_eq_mul]
    have := shift_vertical_sign hη.le hc hε hR0 hR2 (hin t ht)
    have he := Real.exp_pos (6 * k * t)
    have h3 : 0 ≤ k * (-3 * δ t 2 ^ 2 - δ t 2 * (unitField η (δ t) + R (δ t)) 2) :=
      mul_nonneg hk.le (by linarith)
    nlinarith [mul_nonneg he.le h3]
  have hanti : AntitoneOn ψ (Ici 0) := antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    (fun t ht => hneg t (by rw [interior_Ici] at ht; exact le_of_lt ht))
  intro t ht
  have h := hanti (show (0 : ℝ) ∈ Ici 0 from le_rfl) (show t ∈ Ici 0 from ht) ht
  simp only [hψ, mul_zero, Real.exp_zero, one_mul] at h
  have h2 : δ t 2 ^ 2 ≤ (|δ 0 2| * Real.exp (-(3 * k * t))) ^ 2 := by
    rw [mul_pow, sq_abs, sq (Real.exp _), ← Real.exp_add]
    have h3 := mul_le_mul_of_nonneg_right h (Real.exp_pos (-(6 * k * t))).le
    rw [mul_comm (Real.exp _) _, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      mul_one] at h3
    convert h3 using 3
    ring
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) two_ne_zero).mp
    (by rw [sq_abs]; exact h2)

/-- Attraction off the plane for a perturbed field: let G be globally Lipschitz and equal to
k (F_η + R) on the saturated ball (k > 0), with R as in `shift_boundary`, and let γ attract the
planar solutions of ẋ = G(x) that start in the annulus at the rate η log 5 exp(-η² k t / 25).
Every solution starting in the neighbourhood comes within
(η log 5 + 2 |x₃(0)|) exp(-η² k t / 600) of γ at every time t ≥ 0. -/
theorem shift_near_attract {η ε k : ℝ} {κ : ℝ → ℝ} {K : ℝ≥0} {R G : Coord → Coord}
    (hη : 0 < η) (hc : η ≤ cap) (hκ : smallShift κ) (hε : ε ≤ 1) (hk : 0 < k)
    (hR0 : ∀ x, x 2 = 0 → length3 x ≤ η → R x 2 = 0)
    (hR1 : ∀ x ∈ planarAnnulus η, R x = -(η ^ 2 * κ (Real.log (length3 x / η))) • x)
    (hR2 : ∀ x y, length3 x ≤ η → length3 y ≤ η → length3 (R x - R y) ≤ ε * length3 (x - y))
    (hGl : LipschitzWith K G) (hG : ∀ x, length3 x ≤ η → G x = k • (unitField η x + R x))
    {γ : ℝ → Coord}
    (hatt : ∀ α : ℝ → Coord, (∀ t, HasDerivAt α (G (α t)) t) → α 0 ∈ planarAnnulus η →
      ∀ t, 0 ≤ t → ∃ s, length3 (α t - γ s) ≤
        η * Real.log 5 * Real.exp (-(η ^ 2 * k * t / 25)))
    {δ : ℝ → Coord} (hδ : ∀ t, HasDerivAt δ (G (δ t)) t) (h0 : δ 0 ∈ nearAnnulus η) :
    ∀ t, 0 ≤ t → ∃ s, length3 (δ t - γ s) ≤
      (η * Real.log 5 + 2 * |δ 0 2|) * Real.exp (-(η ^ 2 * k * t / 600)) := by
  have hN := shift_near_forward hη hc hκ hε hk hR0 hR1 hR2 hG hδ h0
  have hv := shift_near_vertical hη hc hε hk hR0 hR2 hG hδ (fun t ht => (hN t ht).2.1)
  have hGA := shift_on_annulus hR1 hG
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
    shift_forward hη hc hκ hk hGl hGA hαd (by rw [hα0]; exact hβA t₀ ht₀0) (s - t₀)
      (by linarith)
  have hβd : ∀ s, HasDerivAt (fun u => planarPart (δ u)) (planarPart (G (δ s))) s := by
    intro s
    have h1 := (hδ s).sub ((hasDerivAt_pi.1 (hδ s) 2).smul_const verticalDir)
    convert h1 using 1
    · funext u
      rw [planar_eq_sub]
      rfl
    · rw [planar_eq_sub]
  have hΦ : ∀ x y, length3 x ≤ η → length3 y ≤ η →
      length3 ((unitField η x + R x) - (unitField η y + R y)) ≤ 23 * length3 (x - y) := by
    intro x y hx hy
    have h1 := unit_lipschitz_ball hη.le hc hx hy
    have h2 := hR2 x y hx hy
    have h3 : (unitField η x + R x) - (unitField η y + R y) =
        (unitField η x - unitField η y) + (R x - R y) := by abel
    rw [h3]
    have h4 := length3_add_le (unitField η x - unitField η y) (R x - R y)
    have h5 : ε * length3 (x - y) ≤ length3 (x - y) :=
      mul_le_of_le_one_left (norm_nonneg _) hε
    linarith
  have hK : (0 : ℝ) ≤ 46 * k := by positivity
  have hlip : LipschitzOnWith ⟨46 * k, hK⟩ G {x | length3 x ≤ η} := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [dist_eq_norm, dist_eq_norm, hG x hx, hG y hy, ← smul_sub]
    refine (norm_le_length3 _).trans ?_
    rw [length3_smul, abs_of_pos hk]
    have h1 := hΦ x y hx hy
    have h2 := length3_le_two_norm (x - y)
    show k * length3 ((unitField η x + R x) - (unitField η y + R y)) ≤ 46 * k * ‖x - y‖
    nlinarith
  set ε₁ := 23 * k * |δ 0 2| * Real.exp (-(3 * k * t₀)) with hε₁
  have hbound : ∀ s ∈ Ico t₀ t,
      dist (planarPart (G (δ s))) (G (planarPart (δ s))) ≤ ε₁ := by
    intro s hs
    have hs0 : 0 ≤ s := ht₀0.trans hs.1
    have hδB := (hN s hs0).2.1
    have hβB : length3 (planarPart (δ s)) ≤ η := (hβA s hs0).2.2
    rw [dist_eq_norm, hG _ hδB, hG _ hβB]
    have hFβ : planarPart (unitField η (planarPart (δ s)) + R (planarPart (δ s))) =
        unitField η (planarPart (δ s)) + R (planarPart (δ s)) := by
      have hF2 : unitField η (planarPart (δ s)) 2 = 0 :=
        horizontal_field _ η _ (planar_part_props (δ s) 0 0).2.2.1
      have h2 : (unitField η (planarPart (δ s)) + R (planarPart (δ s))) 2 = 0 := by
        rw [Pi.add_apply, hF2, hR0 _ (planar_part_props (δ s) 0 0).2.2.1 hβB, add_zero]
      rw [planar_eq_sub (unitField η _ + R _), h2, zero_smul, sub_zero]
    have he : planarPart (k • (unitField η (δ s) + R (δ s))) -
        k • (unitField η (planarPart (δ s)) + R (planarPart (δ s))) =
        k • planarPart ((unitField η (δ s) + R (δ s)) -
          (unitField η (planarPart (δ s)) + R (planarPart (δ s)))) := by
      rw [(planar_part_props _ (unitField η (planarPart (δ s)) + R (planarPart (δ s))) k).1,
        (planar_part_props (unitField η (δ s) + R (δ s)) 0 k).2.1, hFβ, smul_sub]
    refine (norm_le_length3 _).trans ?_
    rw [he, length3_smul, abs_of_pos hk]
    have h1 := (planar_part_props ((unitField η (δ s) + R (δ s)) -
      (unitField η (planarPart (δ s)) + R (planarPart (δ s)))) 0 0).2.2.2.1
    have h2 := hΦ _ _ hδB hβB
    rw [(planar_part_props (δ s) 0 0).2.2.2.2] at h2
    have h4 := hv s hs0
    have h5 : Real.exp (-(3 * k * s)) ≤ Real.exp (-(3 * k * t₀)) :=
      Real.exp_le_exp.mpr (by nlinarith [hs.1])
    have h6 := mul_le_mul_of_nonneg_left h5 (abs_nonneg (δ 0 2))
    have h7 : 0 ≤ length3 (planarPart ((unitField η (δ s) + R (δ s)) -
        (unitField η (planarPart (δ s)) + R (planarPart (δ s))))) := norm_nonneg _
    rw [hε₁]
    nlinarith
  have hgr := dist_le_of_approx_trajectories_ODE_of_mem (v := fun _ => G)
    (s := fun _ => {x | length3 x ≤ η}) (K := ⟨46 * k, hK⟩) (f := fun u => planarPart (δ u))
    (f' := fun u => planarPart (G (δ u))) (g := fun u => α₀ (u - t₀))
    (g' := fun u => G (α₀ (u - t₀))) (a := t₀) (b := t) (εf := ε₁) (εg := 0) (δ := 0)
    (fun _ _ => hlip) (fun u _ => (hβd u).continuousAt.continuousWithinAt)
    (fun u _ => (hβd u).hasDerivWithinAt) hbound
    (fun u hu => (hβA u (ht₀0.trans hu.1)).2.2)
    (fun u _ => (hαd' u).continuousAt.continuousWithinAt) (fun u _ => (hαd' u).hasDerivWithinAt)
    (fun u _ => by simp) (fun u hu => (hαA u hu.1).2.2) (by simp [hα0]) t
    ⟨by linarith, le_rfl⟩
  replace hgr : dist (planarPart (δ t)) (α₀ (t - t₀)) ≤
      gronwallBound 0 (46 * k) (ε₁ + 0) (t - t₀) := hgr
  rw [gronwallBound_of_K_ne_0 (show (46 * k : ℝ) ≠ 0 by positivity)] at hgr
  simp only [zero_mul, zero_add, add_zero] at hgr
  obtain ⟨s, hs⟩ := hatt α₀ hαd (by rw [hα0]; exact hβA t₀ ht₀0) (t - t₀) (by linarith)
  refine ⟨s, ?_⟩
  have hsplit : δ t - γ s = (δ t - planarPart (δ t)) +
      ((planarPart (δ t) - α₀ (t - t₀)) + (α₀ (t - t₀) - γ s)) := by abel
  have hη2 : η ^ 2 ≤ 1 := pow_le_one₀ hη.le (by linarith)
  have hE1 : Real.exp (-(3 * k * t)) ≤ Real.exp (-(η ^ 2 * k * t / 600)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hk.le ht]
  have hE2 : Real.exp (-(23 * k * t / 24)) ≤ Real.exp (-(η ^ 2 * k * t / 600)) := by
    apply Real.exp_le_exp.mpr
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
    have hexp : ε₁ / (46 * k) * (Real.exp (46 * k * (t - t₀)) - 1) ≤
        |δ 0 2| / 2 * Real.exp (-(23 * k * t / 24)) := by
      have he : ε₁ / (46 * k) = |δ 0 2| / 2 * Real.exp (-(3 * k * t₀)) := by
        rw [hε₁]
        field_simp
        ring
      rw [he]
      have h1 : Real.exp (-(3 * k * t₀)) * Real.exp (46 * k * (t - t₀)) =
          Real.exp (-(23 * k * t / 24)) := by
        rw [← Real.exp_add, ht₀]
        congr 1
        ring
      have h2 : 0 ≤ |δ 0 2| / 2 * Real.exp (-(3 * k * t₀)) := by positivity
      nlinarith [Real.exp_pos (-(3 * k * t₀))]
    nlinarith [abs_nonneg (δ 0 2), Real.exp_pos (-(23 * k * t / 24))]
  have hd3 : length3 (α₀ (t - t₀) - γ s) ≤
      η * Real.log 5 * Real.exp (-(η ^ 2 * k * t / 600)) := by
    rw [← hE3]
    exact hs
  rw [hsplit]
  refine (length3_add_le _ _).trans ?_
  refine (add_le_add hd1 ((length3_add_le _ _).trans (add_le_add hd2 hd3))).trans ?_
  apply le_of_eq
  ring

end Clipping
