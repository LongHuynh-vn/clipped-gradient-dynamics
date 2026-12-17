module

public import Clipping.Persistence

@[expose] public section
noncomputable section
namespace Clipping
open WithLp Set Filter Polynomial
open scoped Topology NNReal RealInnerProductSpace

open Matrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → E} {G : ℝ → E → E} {γ : ℝ → E} {T k : ℝ}
    {ψ : ℝ → ℝ × E → E} {θ : ℝ × transverse (F (γ 0)) → ℝ}
    {P : ℝ × transverse (F (γ 0)) → transverse (F (γ 0))}
    {w : ℝ → transverse (F (γ 0))}

/-- Lipschitz fields of the actual ten quadratic losses, at every M. -/
theorem pair_flow_lipschitz {c : ℝ} (hc : 0 < c) (u : Fin 8 → E)
    {A : Fin 8 → E →L[ℝ] E} (hA : ∀ i, IsSelfAdjoint (A i))
    {B : E →L[ℝ] E} (hB : IsSelfAdjoint B) (e : E) (M : ℝ) :
    ∃ K, LipschitzWith K (clippedFlow c (Sum.elim (fun i => quadraticLoss (u i) (A i))
      (fun j => quadraticLoss (![M, -M] j • e) B))) := by
  let v : Fin 8 ⊕ Fin 2 → E := Sum.elim u (fun j => ![M, -M] j • e)
  let H : Fin 8 ⊕ Fin 2 → E →L[ℝ] E := Sum.elim A (fun _ => B)
  have he : Sum.elim (fun i => quadraticLoss (u i) (A i))
      (fun j => quadraticLoss (![M, -M] j • e) B) = fun i => quadraticLoss (v i) (H i) := by
    funext i
    rcases i with _ | _ <;> rfl
  rw [he]
  refine ⟨_, quadratic_flow_lipschitz (A := H) hc ?_⟩
  rintro (i | j)
  · exact hA i
  · exact hB

/-- A fixed point of a normalized return is periodic in the actual clock. -/
theorem periodic_segment {H : E → E} {K : ℝ≥0} (hl : LipschitzWith K H)
    {δ : ℝ → E} (hd : ∀ t ∈ Icc 0 T, HasDerivAt δ ((5 / 4 : ℝ) • H (δ t)) t)
    {s : ℝ} (hs : s ∈ Icc 0 T) (he : δ s = δ 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) (hne : δ t ≠ δ 0) :
    ∃ β : ℝ → E, β 0 = δ 0 ∧ (∀ t, HasDerivAt β (H (β t)) t) ∧
      Function.Periodic β (5 / 4 * s) ∧ β (5 / 4 * t) ≠ β 0 := by
  obtain ⟨φ, h0, hφ⟩ : ∃ φ : ℝ → E → E, (∀ x, φ 0 x = x) ∧
      ∀ t x, HasDerivAt (fun s => φ s x) (H (φ t x)) t := by
    choose φ hh using fun x => (ode_lipschitz_existsUnique hl x).exists
    exact ⟨fun t x => φ x t, fun x => (hh x).1, fun t x => (hh x).2 t⟩
  have hscaled : LipschitzWith _ (fun x => (5 / 4 : ℝ) • H x) :=
    (lipschitzWith_smul (5 / 4 : ℝ)).comp hl
  have hseg (r : ℝ) (hr : r ∈ Icc 0 T) : δ r = φ (5 / 4 * r) (δ 0) :=
    segment_agrees hscaled (Φ := fun z x => φ (5 / 4 * z) x)
      (fun z x => flow_rescale (γ := fun r => φ r x) (fun u => hφ u x) (5 / 4) z)
      (fun x => by simp [h0]) hd hr
  refine ⟨fun r => φ r (δ 0), h0 _, fun r => hφ r _, fun r => ?_, ?_⟩
  · dsimp only
    rw [lipschitz_flow_add hl hφ h0 r, ← hseg s hs, he]
  · dsimp only
    rwa [← hseg t ht, h0]

omit [FiniteDimensional ℝ E] in
/-- Initial points and physical return times converge. -/
theorem branch_limit (h : PersistentSection F G γ T k ψ θ P w) :
    Tendsto (fun M => γ 0 + (w (k / M) : E)) atTop (𝓝 (γ 0)) ∧
    Tendsto (fun M => 5 / 4 * θ (k / M, w (k / M))) atTop (𝓝 (5 / 4 * T)) := by
  have hu : Tendsto (fun M : ℝ => k / M) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hw : Tendsto (fun M : ℝ => w (k / M)) atTop (𝓝 0) := by
    rw [← h.origin]
    exact h.branch.continuousAt.tendsto.comp hu
  have hx := (transverse (F (γ 0))).subtypeL.continuous.continuousAt.tendsto.comp hw
  have ht := h.timeC1.continuousAt.tendsto.comp (hu.prodMk_nhds hw)
  rw [h.time] at ht
  exact ⟨by simpa [Function.comp_def] using hx.const_add (γ 0), ht.const_mul _⟩

/-- Nonconstant periodic solutions obtained from the implicit branch, independently
of the shifted polar equation. The displayed time is a period. -/
theorem persistent_orbit (h : PersistentSection F G γ T k ψ θ P w)
    (ha : AttractingPeriodicOrbit F γ T) (hl : ∀ M, ∃ K, LipschitzWith K (G M)) :
    ∀ᶠ M : ℝ in atTop, 0 < 5 / 4 * θ (k / M, w (k / M)) ∧
      ∃ β : ℝ → E, β 0 = γ 0 + (w (k / M) : E) ∧
        (∀ t, HasDerivAt β (G M (β t)) t) ∧
        Function.Periodic β (5 / 4 * θ (k / M, w (k / M))) ∧ β (5 / 4 * (T / 2)) ≠ β 0 := by
  have hu : Tendsto (fun M : ℝ => k / M) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hw : Tendsto (fun M : ℝ => w (k / M)) atTop (𝓝 0) := by
    rw [← h.origin]
    exact h.branch.continuousAt.tendsto.comp hu
  have hh := hu.prodMk_nhds hw
  have ht := h.timeC1.continuousAt.tendsto.comp hh
  rw [h.time] at ht
  have hx := (branch_limit h).1
  have hψ := h.smooth.continuous.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := T / 2)).prodMk_nhds (hu.prodMk_nhds hx))
  have hne : ∀ᶠ M : ℝ in atTop, ψ (T / 2) (k / M, γ 0 + (w (k / M) : E)) ≠
      γ 0 + (w (k / M) : E) := by
    refine (hψ.prodMk_nhds hx).eventually ((isClosed_eq continuous_fst continuous_snd).isOpen_compl.mem_nhds ?_)
    change ψ (T / 2) (0, γ 0) ≠ γ 0
    rw [h.base]
    exact ha.2.2.2.1 _ (by constructor <;> linarith [ha.1])
  obtain ⟨U, hU, hG⟩ := h.finiteFlow
  obtain ⟨_, -, _, -, hfix⟩ := h.attraction
  have ht' : ∀ᶠ M : ℝ in atTop, θ (k / M, w (k / M)) ∈ Ioo 0 (T + 1) :=
    ht.eventually (Ioo_mem_nhds ha.1 (by linarith))
  filter_upwards [hG, hfix, hne, ht', hh.eventually h.returnEq,
    hx.eventually (show ∀ᶠ x in 𝓝 (γ 0), x ∈ U from hU)] with M hM hf hn hi he hm
  obtain ⟨K, hK⟩ := hl M
  let y := γ 0 + (w (k / M) : E)
  have he' : ψ (θ (k / M, w (k / M))) (k / M, y) = y := by
    exact he.trans (congrArg (fun z : transverse (F (γ 0)) => γ 0 + (z : E)) hf.1)
  have hp := periodic_segment hK (δ := fun s => ψ s (k / M, y)) (hM y hm)
    (Ioo_subset_Icc_self hi) (he'.trans (h.start (k / M, y)).symm)
    (t := T / 2) (by constructor <;> linarith [ha.1]) (by rw [h.start]; exact hn)
  rw [h.start] at hp
  exact ⟨mul_pos (by norm_num) hi.1, hp⟩

end Clipping
