module

public import Clipping.SectionFamily

@[expose] public section
noncomputable section
namespace Clipping
open WithLp Set Filter Polynomial
open scoped Topology NNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → E} {γ : ℝ → E} {T : ℝ} {K : ℝ≥0} {Φ : ℝ → E → E}

omit [FiniteDimensional ℝ E] in
/-- A solution on a compact forward time interval agrees with the global flow. -/
theorem segment_agrees (hl : LipschitzWith K F)
    (hd : ∀ t x, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t) (h0 : ∀ x, Φ 0 x = x)
    {δ : ℝ → E} (hδ : ∀ t ∈ Icc 0 T, HasDerivAt δ (F (δ t)) t) {t : ℝ} (ht : t ∈ Icc 0 T) :
    δ t = Φ t (δ 0) := by
  refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => F) (s := fun _ => univ)
    (fun _ _ => hl.lipschitzOnWith) (fun u hu => (hδ u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hδ u ⟨hu.1, hu.2.le⟩).hasDerivWithinAt) (fun _ _ => trivial)
    (fun u _ => (hd u (δ 0)).continuousAt.continuousWithinAt)
    (fun u _ => (hd u (δ 0)).hasDerivWithinAt) (fun _ _ => trivial) (h0 _).symm ht

/-- A common local time branch and section map for the entire smooth family. -/
theorem moving_section (hl : LipschitzWith K F)
    (hd : ∀ t x, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t) (h0 : ∀ x, Φ 0 x = x)
    (ha : AttractingPeriodicOrbit F γ T)
    {τ : E → ℝ} {L : E → transverse (F (γ 0))}
    (hs : SectionReturn Φ (γ 0) (F (γ 0)) T τ L)
    {ψ : ℝ → ℝ × E → E} (hc : ContDiff ℝ 1 (fun q : ℝ × ℝ × E => ψ q.1 q.2))
    (hψ : ∀ w, ψ 0 w = w.2) (hb : ∀ t, ψ t (0, γ 0) = γ t)
    (hg : ∀ᶠ x in 𝓝 (γ 0), ∀ t ∈ Icc 0 (T + 1),
      HasDerivAt (fun s => ψ s (0, x)) (F (ψ t (0, x))) t) :
    ∃ (θ : ℝ × transverse (F (γ 0)) → ℝ) (P : ℝ × transverse (F (γ 0)) → transverse (F (γ 0))),
      θ (0, 0) = T ∧ P (0, 0) = 0 ∧ ContDiffAt ℝ 1 θ (0, 0) ∧ ContDiffAt ℝ 1 P (0, 0) ∧
      (∀ᶠ q in 𝓝 ((0 : ℝ), (0 : transverse (F (γ 0)))),
        ψ (θ q) (q.1, γ 0 + (q.2 : E)) = γ 0 + (P q : E)) ∧
      (∀ᶠ q in 𝓝 (((0 : ℝ), (0 : transverse (F (γ 0)))), T),
        ψ q.2 (q.1.1, γ 0 + (q.1.2 : E)) ∈ sectionThrough (γ 0) (F (γ 0)) ↔ θ q.1 = q.2) ∧
      (fun z => P (0, z)) =ᶠ[𝓝 0] poincareMap (γ 0) L := by
  let p := γ 0
  let Y := transverse (F p)
  let g : (ℝ × Y) × ℝ → E := fun q => ψ q.2 (q.1.1, p + (q.1.2 : E))
  have hgC : ContDiff ℝ 1 g := by
    have hh : ContDiff ℝ 1 (fun q : (ℝ × Y) × ℝ => (q.2, q.1.1, p + (q.1.2 : E))) :=
      contDiff_snd.prodMk ((contDiff_fst.comp contDiff_fst).prodMk
        (contDiff_const.add (Y.subtypeL.contDiff.comp (contDiff_snd.comp contDiff_fst))))
    exact hc.comp hh
  have he (t : ℝ) : g ((0, 0), t) = γ t := by simp [g, p, hb]
  have hT : γ T = γ 0 := by simpa using ha.2.2.1 0
  have ht : HasDerivAt (fun t => g ((0, 0), t)) (F (γ 0)) T := by
    rw [show (fun t => g ((0, 0), t)) = γ from funext he]
    simpa only [hT] using ha.2.1 T
  obtain ⟨θ, P, ht0, hp0, htc, hpc, hland, huni⟩ :=
    implicit_crossing hs.regular hgC.contDiffAt ((he T).trans hT) ht
  refine ⟨θ, P, ht0, hp0, htc, hpc, hland, huni, ?_⟩
  have hx : Tendsto (fun z : Y => p + (z : E)) (𝓝 0) (𝓝 p) := by
    have h : Continuous (fun z : Y => p + (z : E)) :=
      continuous_const.add Y.subtypeL.continuous
    simpa using (h.continuousAt (x := 0)).tendsto
  have hu : Tendsto (fun z : Y => ((0 : ℝ), z)) (𝓝 0) (𝓝 (0, 0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have htime : Tendsto (fun z : Y => θ (0, z)) (𝓝 0) (𝓝 T) := by
    rw [← ht0]
    exact htc.continuousAt.tendsto.comp hu
  have hI : Ioo (0 : ℝ) (T + 1) ∈ 𝓝 T := Ioo_mem_nhds ha.1 (by linarith)
  filter_upwards [hu.eventually hland, hx.eventually hg, hx.eventually hs.lands,
    (hx.prodMk_nhds htime).eventually hs.unique, htime.eventually
      (show ∀ᶠ t in 𝓝 T, t ∈ Ioo 0 (T + 1) from hI)] with z hz hgz hlz huni' hi
  have heq : Φ (θ (0, z)) (p + (z : E)) = p + (P (0, z) : E) := by
    have hh := segment_agrees hl hd h0 hgz (Ioo_subset_Icc_self hi)
    rw [hψ] at hh
    exact hh.symm.trans hz
  have htz : τ (p + (z : E)) = θ (0, z) := by
    apply huni'.mp
    change Φ (θ (0, z)) (p + (z : E)) ∈ sectionThrough p (F p)
    rw [heq, section_iff hs.regular, add_sub_cancel_left, along_transverse]
  rw [← htz] at heq
  exact Subtype.ext (add_left_cancel (heq.symm.trans hlz))

end Clipping
