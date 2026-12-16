module

public import Clipping.Field
public import Clipping.Equivariance
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
noncomputable section
namespace Clipping
open Metric Set Filter
open scoped NNReal Topology

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Global existence for a bounded time-dependent field that is continuous in time and Lipschitz
on every closed ball, uniformly in time: Picard-Lindelöf on [t₀ - n - 1, t₀ + n + 1], where the
solution stays in a ball of radius L (n + 1), and gluing by uniqueness. -/
theorem flow_exists [CompleteSpace E] {f : ℝ → E → E} {L : ℝ}
    (hb : ∀ t x, ‖f t x‖ ≤ L) (hc : ∀ x, Continuous fun t => f t x)
    (hl : ∀ (x₀ : E) (R : ℝ), ∃ K : ℝ≥0, ∀ t, LipschitzOnWith K (f t) (closedBall x₀ R))
    (t₀ : ℝ) (x₀ : E) :
    ∃ γ : ℝ → E, γ t₀ = x₀ ∧ ∀ t, HasDerivAt γ (f t (γ t)) t := by
  have hL : 0 ≤ L := (norm_nonneg _).trans (hb t₀ x₀)
  have hloc : ∀ n : ℕ, ∃ α : ℝ → E, α t₀ = x₀ ∧
      ∀ t ∈ Icc (t₀ - (n + 1)) (t₀ + (n + 1)),
        HasDerivWithinAt α (f t (α t)) (Icc (t₀ - (n + 1)) (t₀ + (n + 1))) t := by
    intro n
    obtain ⟨K, hK⟩ := hl x₀ (L * (n + 1))
    have hp : IsPicardLindelof f (tmin := t₀ - (n + 1)) (tmax := t₀ + (n + 1))
        ⟨t₀, by constructor <;> linarith⟩ x₀ ⟨L * (n + 1), by positivity⟩ 0 ⟨L, hL⟩ K :=
      { lipschitzOnWith := fun t _ => hK t
        continuousOn := fun x _ => (hc x).continuousOn
        norm_le := fun t _ x _ => hb t x
        mul_max_le := by
          simp only [NNReal.coe_zero, sub_zero, add_sub_cancel_left, sub_sub_cancel, max_self]
          exact le_rfl }
    exact hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose α hα0 hα using hloc
  have hdisp : ∀ n : ℕ, ∀ t ∈ Icc (t₀ - (n + 1)) (t₀ + (n + 1)),
      ‖α n t - x₀‖ ≤ L * |t - t₀| := by
    intro n t ht
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have h0 : t₀ ∈ Icc (t₀ - (n + 1)) (t₀ + (n + 1)) := ⟨by linarith, by linarith⟩
    have h := (convex_Icc (t₀ - (n + 1)) (t₀ + (n + 1))).norm_image_sub_le_of_norm_hasDerivWithin_le
      (hα n) (fun s _ => hb s (α n s)) h0 ht
    rwa [hα0, Real.norm_eq_abs] at h
  have hagree : ∀ m n : ℕ, m ≤ n → ∀ t ∈ Icc (t₀ - (m + 1)) (t₀ + (m + 1)),
      α m t = α n t := by
    intro m n hmn t ht
    obtain ⟨K, hK⟩ := hl x₀ (L * (m + 1))
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have hin : ∀ s ∈ Ioo (t₀ - (m + 1)) (t₀ + (m + 1)),
        s ∈ Icc (t₀ - (n + 1)) (t₀ + (n + 1)) ∧
          Icc (t₀ - (n + 1)) (t₀ + (n + 1)) ∈ 𝓝 s ∧ Icc (t₀ - (m + 1)) (t₀ + (m + 1)) ∈ 𝓝 s :=
      fun s hs => ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩,
        Icc_mem_nhds (by linarith [hs.1]) (by linarith [hs.2]), Icc_mem_nhds hs.1 hs.2⟩
    have hball : ∀ k : ℕ, ∀ s ∈ Icc (t₀ - (k + 1)) (t₀ + (k + 1)),
        |s - t₀| ≤ m + 1 → α k s ∈ closedBall x₀ (L * (m + 1)) := by
      intro k s hs hsm
      rw [mem_closedBall, dist_eq_norm]
      exact (hdisp k s hs).trans (mul_le_mul_of_nonneg_left hsm hL)
    have hm : ∀ s ∈ Ioo (t₀ - (m + 1)) (t₀ + (m + 1)), |s - t₀| ≤ m + 1 :=
      fun s hs => abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine ODE_solution_unique_of_mem_Icc (v := fun _ => f _)
      (s := fun _ => closedBall x₀ (L * (m + 1))) (K := K) (fun s _ => hK s) (t₀ := t₀)
      ⟨by linarith, by linarith⟩ (fun s hs => (hα m s hs).continuousWithinAt)
      (fun s hs => (hα m s (Ioo_subset_Icc_self hs)).hasDerivAt (hin s hs).2.2)
      (fun s hs => hball m s (Ioo_subset_Icc_self hs) (hm s hs))
      (fun s hs => (hα n s ⟨by linarith [hs.1], by linarith [hs.2]⟩).continuousWithinAt.mono
        (Icc_subset_Icc (by linarith) (by linarith)))
      (fun s hs => (hα n s (hin s hs).1).hasDerivAt (hin s hs).2.1)
      (fun s hs => hball n s (hin s hs).1 (hm s hs)) (by rw [hα0, hα0]) ht
  let N : ℝ → ℕ := fun t => ⌈|t - t₀|⌉₊
  have hN : ∀ t, |t - t₀| ≤ N t := fun t => Nat.le_ceil _
  have hglue : ∀ (n : ℕ), ∀ t ∈ Ioo (t₀ - (n + 1)) (t₀ + (n + 1)), α (N t) t = α n t := by
    intro n t ht
    have hk := abs_le.mp (hN t)
    rcases le_total (N t) n with h | h
    · exact hagree _ _ h t ⟨by linarith, by linarith⟩
    · exact (hagree _ _ h t ⟨ht.1.le, ht.2.le⟩).symm
  refine ⟨fun t => α (N t) t, hα0 _, fun t => ?_⟩
  have hk := abs_le.mp (hN t)
  have hI : Ioo (t₀ - (N t + 1)) (t₀ + (N t + 1)) ∈ 𝓝 t :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hd := (hα (N t) t ⟨by linarith, by linarith⟩).hasDerivAt
    (Icc_mem_nhds (by linarith) (by linarith))
  exact hd.congr_of_eventuallyEq (Filter.mem_of_superset hI fun s hs => hglue (N t) s hs)

/-- Uniqueness for an autonomous field that is locally Lipschitz on an open set containing one of
the two trajectories: the set of times where they agree is open and closed. -/
theorem flow_unique {f : E → E} {U : Set E} (hU : IsOpen U) (hf : LocallyLipschitzOn U f)
    {γ δ : ℝ → E} (hγ : ∀ t, HasDerivAt γ (f (γ t)) t) (hδ : ∀ t, HasDerivAt δ (f (δ t)) t)
    (hδU : ∀ t, δ t ∈ U) {t₀ : ℝ} (h0 : γ t₀ = δ t₀) : γ = δ := by
  have hγc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  have hδc : Continuous δ := continuous_iff_continuousAt.mpr fun t => (hδ t).continuousAt
  have hopen : IsOpen {t | γ t = δ t} := by
    refine isOpen_iff_mem_nhds.mpr fun t (ht : γ t = δ t) => ?_
    obtain ⟨K, V, hV, hK⟩ := hf (hδU t)
    rw [hU.nhdsWithin_eq (hδU t)] at hV
    have hγV : γ ⁻¹' V ∈ 𝓝 t := hγc.continuousAt.preimage_mem_nhds (ht ▸ hV)
    have hδV : δ ⁻¹' V ∈ 𝓝 t := hδc.continuousAt.preimage_mem_nhds hV
    exact ODE_solution_unique_of_eventually (v := fun _ => f) (s := fun _ => V) (K := K)
      (Eventually.of_forall fun _ => hK)
      (Filter.mem_of_superset hγV fun s hs => ⟨hγ s, hs⟩)
      (Filter.mem_of_superset hδV fun s hs => ⟨hδ s, hs⟩) ht
  have hclopen : IsClopen {t | γ t = δ t} := ⟨isClosed_eq hγc hδc, hopen⟩
  funext t
  have h := hclopen.eq_univ ⟨t₀, h0⟩
  exact (h ▸ mem_univ t : t ∈ {t | γ t = δ t})

/-- A bounded, locally Lipschitz autonomous field on a proper space (for instance a
finite-dimensional space) has a unique solution on all of ℝ through every point. -/
theorem flow_existsUnique [ProperSpace E] {f : E → E} {L : ℝ} (hf : LocallyLipschitz f)
    (hb : ∀ x, ‖f x‖ ≤ L) (x₀ : E) :
    ∃! γ : ℝ → E, γ 0 = x₀ ∧ ∀ t, HasDerivAt γ (f (γ t)) t := by
  have hl : ∀ (y : E) (R : ℝ), ∃ K : ℝ≥0, ∀ _ : ℝ, LipschitzOnWith K f (closedBall y R) :=
    fun y R => (hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_closedBall y R)).imp fun _ h _ => h
  obtain ⟨γ, hγ0, hγ⟩ := flow_exists (f := fun _ => f) (fun _ => hb) (fun _ => continuous_const)
    hl 0 x₀
  refine ⟨γ, ⟨hγ0, hγ⟩, fun δ ⟨hδ0, hδ⟩ => ?_⟩
  exact flow_unique isOpen_univ hf.locallyLipschitzOn hδ hγ (fun _ => mem_univ _)
    (hδ0.trans hγ0.symm)

/-- Rescaling time by k multiplies the field by k. -/
theorem flow_rescale {f : E → E} {γ : ℝ → E} (hγ : ∀ t, HasDerivAt γ (f (γ t)) t) (k : ℝ) :
    ∀ t, HasDerivAt (fun s => γ (k * s)) (k • f (γ (k * t))) t := by
  intro t
  exact ((hγ (k * t)).scomp t ((hasDerivAt_id t).const_mul k)).congr_deriv (by simp)

end General

section Instances

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] {p : ι → ℝ} {c : ℝ}

/-- Section 1.1: equation (1) for C² losses has a unique solution on all of ℝ through every
point. -/
theorem flow_losses (hc : 0 < c) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) {f : ι → E → ℝ}
    (hf : ∀ i, ContDiff ℝ 2 (f i)) (x₀ : E) :
    ∃! γ : ℝ → E, γ 0 = x₀ ∧
      ∀ t, HasDerivAt γ (-weightedField p c (fun i => _root_.gradient (f i)) (γ t)) t := by
  have hg : ∀ i, ContDiff ℝ 1 (_root_.gradient (f i)) := fun i =>
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp ((hf i).fderiv_right (m := 1) (by norm_num))
  obtain ⟨hl, hb⟩ := local_lipschitz hc hp hp1 hg
  refine flow_existsUnique (L := c) ?_ (fun x => by rw [norm_neg]; exact hb x) x₀
  exact LipschitzWith.id.neg.locallyLipschitz.comp hl

end Instances

section Eight
open Matrix WithLp

/-- The clipped field of the eight losses is globally Lipschitz and bounded by the cap. -/
theorem flow_eight_lipschitz {c : ℝ} (hc : 0 < c) (η : ℝ) :
    (∃ K, LipschitzWith K (clippedField c η)) ∧ ∀ x, ‖clippedField c η x‖ ≤ c := by
  let g : Frame → V ℝ → V ℝ := fun p v => toLp 2 (sampleGrad η p (ofLp v))
  have he : ∀ x, clippedField c η x =
      -(weightedField (fun _ : Frame => (1 / 8 : ℝ)) c g (toLp 2 x)).ofLp := by
    intro x
    simp only [clippedField, descent, weightedField, g, clip, length3, ofLp_sum,
      ofLp_smul, ← Finset.smul_sum]
    module
  have hp : ∀ _ : Frame, (0 : ℝ) ≤ 1 / 8 := fun _ => by norm_num
  have hp1 : ∑ _ : Frame, (1 / 8 : ℝ) = 1 := by simp
  obtain ⟨L, hL1, hL2⟩ : ∃ L : V ℝ ≃L[ℝ] Coord, ⇑L = ofLp ∧ ⇑L.symm = toLp 2 :=
    ⟨PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ), rfl, rfl⟩
  have hg : ∀ p, ∃ K, LipschitzWith K (g p) := by
    intro p
    obtain ⟨A, hA⟩ : ∃ A : Coord →L[ℝ] Coord, ∀ x, A x = (frame p * (H η * (frame p)ᵀ)) *ᵥ x :=
      ⟨LinearMap.toContinuousLinearMap (Matrix.mulVecLin (frame p * (H η * (frame p)ᵀ))),
        fun x => rfl⟩
    have hs : ∀ v : V ℝ, g p v = L.symm (frame p *ᵥ seed.ofLp) + L.symm (A (L v)) := by
      intro v
      rw [hL1, hL2, hA, ← toLp_add, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_add]
      rfl
    have hcomp : LipschitzWith _ fun v => L.symm (A (L v)) :=
      L.symm.lipschitzWith.comp (A.lipschitzWith.comp L.lipschitzWith)
    exact ⟨_, LipschitzWith.of_dist_le_mul fun v w => by
      rw [hs, hs, dist_add_left]
      exact hcomp.dist_le_mul v w⟩
  choose K hK using hg
  have hW : LipschitzWith (∑ p, K p) (weightedField (fun _ : Frame => (1 / 8 : ℝ)) c g) := by
    rw [← lipschitzOnWith_univ]
    exact weightedField_lipschitzOn hc hp hp1 fun p => ((hK p).weaken
      (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ p))).lipschitzOnWith
  have hF : clippedField c η = fun x => -L (weightedField (fun _ : Frame => (1 / 8 : ℝ)) c g
      (L.symm x)) := by
    funext x
    rw [he, hL1, hL2]
  refine ⟨?_, fun x => ?_⟩
  · rw [hF]
    exact ⟨_, LipschitzWith.id.neg.comp ((L.lipschitzWith.comp hW).comp L.symm.lipschitzWith)⟩
  · rw [he, norm_neg]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    exact (PiLp.norm_apply_le _ i).trans (weightedField_norm_le hc hp hp1 g _)

/-- The eight-loss clipped flow, multiplied by any constant k (k = 1 for equation (1), k = 2 at
cap 1/2 for the doubled field of Section 3.1), has a unique solution on all of ℝ through every
point. -/
theorem flow_eight {c : ℝ} (hc : 0 < c) (η k : ℝ) (x₀ : Coord) :
    ∃! γ : ℝ → Coord, γ 0 = x₀ ∧ ∀ t, HasDerivAt γ (k • clippedField c η (γ t)) t := by
  obtain ⟨⟨K, hK⟩, hb⟩ := flow_eight_lipschitz hc η
  refine flow_existsUnique (L := ‖k‖ * c) ((lipschitzWith_smul k).comp hK).locallyLipschitz
    (fun x => ?_) x₀
  change ‖k • clippedField c η x‖ ≤ _
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg k)

end Eight

end Clipping
