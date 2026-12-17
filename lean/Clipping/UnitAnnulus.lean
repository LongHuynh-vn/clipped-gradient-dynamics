module

public import Clipping.HyperbolicEight

@[expose] public section
noncomputable section
namespace Clipping
open WithLp Set Filter Polynomial
open scoped Topology NNReal RealInnerProductSpace

/-- On the nonnegative half-line, a solution starting in the annulus exists,
stays in the annulus and agrees there with every other global unit-field solution. -/
theorem unit_forward {η : ℝ} (hη : 0 < η) (hc : η ≤ cap) {x : Coord}
    (hx : x ∈ planarAnnulus η) :
    ∃ δ : ℝ → Coord, δ 0 = x ∧
      (∀ t ≥ 0, HasDerivAt δ (unitField η (δ t)) t ∧ δ t ∈ planarAnnulus η) ∧
      ∀ γ : ℝ → Coord, γ 0 = x → (∀ t ≥ 0, HasDerivAt γ (unitField η (γ t)) t) →
        EqOn γ δ (Ici 0) := by
  obtain ⟨K, hK⟩ := flowCap_lipschitz one_pos η
  obtain ⟨δ, h0, hd⟩ := (ode_lipschitz_existsUnique hK x).exists
  have ha := annulus_invariant hη hc (γ := δ) (fun t => by
    simpa only [flow_cap_scale one_pos, mul_one] using hd t) (h0.symm ▸ hx)
  have he (y : Coord) (hy : length3 y < 2 * η) : flowCapField 1 η y = unitField η y := by
    rw [cap_wide hη.le hc one_pos y hy.le, one_smul]
  refine ⟨δ, h0, fun t ht => ⟨?_, ha t ht⟩, ?_⟩
  · rw [← he _ (by linarith [(ha t ht).2.2])]
    exact hd t
  intro γ hγ0 hγ
  have hg : ContinuousOn γ (Ici 0) := fun t ht => (hγ t ht).continuousAt.continuousWithinAt
  have hu : ∀ t ≥ 0, length3 (γ t) < 2 * η := by
    intro t ht
    by_contra! hbad
    have hc' : ContinuousOn (fun s => length3 (γ s)) (Icc 0 t) :=
      length3_continuous.comp_continuousOn (hg.mono Icc_subset_Ici_self)
    let S := Icc 0 t ∩ (fun s => length3 (γ s)) ⁻¹' Ici (2 * η)
    have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
      (hc'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
    obtain ⟨b, hb, hmin⟩ := hS.exists_isMinOn ⟨t, ⟨ht, le_rfl⟩, hbad⟩ continuousOn_id
    have heq : EqOn γ δ (Icc 0 b) := by
      refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => flowCapField 1 η)
        (s := fun _ => univ) (fun _ _ => hK.lipschitzOnWith)
        (hg.mono Icc_subset_Ici_self) (fun s hs => ?_) (fun _ _ => trivial)
        (fun s _ => (hd s).continuousAt.continuousWithinAt)
        (fun s _ => (hd s).hasDerivWithinAt) (fun _ _ => trivial) (hγ0.trans h0.symm)
      rw [he _ (lt_of_not_ge fun hn => hs.2.not_ge
        (hmin (show s ∈ S from ⟨⟨hs.1, hs.2.le.trans hb.1.2⟩, hn⟩)))]
      exact (hγ s hs.1).hasDerivWithinAt
    have hh : 2 * η ≤ length3 (γ b) := hb.2
    rw [heq (right_mem_Icc.mpr hb.1.1)] at hh
    linarith [(ha b hb.1.1).2.2]
  intro t ht
  refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => flowCapField 1 η)
    (s := fun _ => univ) (fun _ _ => hK.lipschitzOnWith)
    (hg.mono Icc_subset_Ici_self) (fun s hs => ?_) (fun _ _ => trivial)
    (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (fun s _ => (hd s).hasDerivWithinAt) (fun _ _ => trivial) (hγ0.trans h0.symm)
    (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩)
  rw [he _ (hu s hs.1)]
  exact (hγ s hs.1).hasDerivWithinAt

/-- Forward invariance and clockwise speed for the unit field itself. -/
theorem unit_annulus_invariant {η : ℝ} (hη : 0 < η) (hc : η ≤ cap) {γ : ℝ → Coord}
    (hγ : ∀ t ≥ 0, HasDerivAt γ (unitField η (γ t)) t)
    (h0 : γ 0 ∈ planarAnnulus η) (t : ℝ) (ht : 0 ≤ t) :
    γ t ∈ planarAnnulus η ∧
    0.4 * η * length3 (γ t) ^ 2 < γ t 1 * deriv γ t 0 - γ t 0 * deriv γ t 1 := by
  obtain ⟨δ, -, hd, he⟩ := unit_forward hη hc h0
  have ha : γ t ∈ planarAnnulus η := by rw [he γ rfl hγ ht]; exact (hd t ht).2
  rw [(hγ t ht).deriv]
  exact ⟨ha, (annulus_boundary hη hc ha).2.2⟩

end Clipping
