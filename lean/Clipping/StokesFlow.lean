module

public import Clipping.StokesLimit
public import Clipping.ODEFlow
public import Mathlib.Analysis.InnerProductSpace.Rayleigh

@[expose] public section
noncomputable section
namespace Clipping
open scoped RealInnerProductSpace NNReal ContDiff
open MeasureTheory Set Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every smooth globally Lipschitz field `F` on a finite-dimensional space has a global flow of
x' = −F(x) that is jointly C² in time and initial point. This is the flow hypothesis of the
conditional forms of Theorem 1(1). -/
theorem smooth_flow_exists (k : ℝ≥0) (F : E → E) (hF : ContDiff ℝ ∞ F)
    (hk : LipschitzWith k F) : ∃ Φ : ℝ → E → E,
      ContDiff ℝ 2 (fun q : ℝ × E => Φ q.1 q.2) ∧
      (∀ τ x, HasDerivAt (fun r => Φ r x) (-F (Φ τ x)) τ) ∧ ∀ x, Φ 0 x = x := by
  obtain ⟨Φ, hΦ, hflow, hΦ0⟩ := lipschitz_flow_contDiff (n := ⊤) (by simp)
    (F := fun x => -F x) hF.neg hk.neg
  exact ⟨Φ, hΦ.of_le (by simp), hflow, hΦ0⟩

/-- Theorem 1(1) for a Lipschitz field: let `G` be `k`-Lipschitz on a finite-dimensional space
with W² ≤ L·T for `DG` on every plane at almost every point. Then every periodic solution of
γ' = −G(γ) is constant. -/
theorem periodic_lipschitz_const [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {G : E → E} {k : ℝ≥0} {L P : ℝ} {γ : ℝ → E} (hG : LipschitzWith k G)
    (hL : 0 ≤ L)
    (hskew : ∀ᵐ x ∂μ, ∀ e v : E, ‖e‖ = 1 → ‖v‖ = 1 → ⟪e, v⟫ = 0 →
      W (fderiv ℝ G x) e v ^ 2 ≤ L * T (fderiv ℝ G x) e v)
    (hP : 0 < P) (hγ : ∀ t, HasDerivAt γ (-G (γ t)) t) (hper : ∀ t, γ (t + P) = γ t) (t : ℝ) :
    γ t = γ 0 :=
  periodic_const_of_smooth_flows μ hG hL hskew (smooth_flow_exists k) hP hγ hper t

/-- Theorem 1(1) on an invariant ball: let `G` be `k`-Lipschitz on a finite-dimensional space,
pointing strictly outward on the sphere of radius `r`, with W² ≤ L·T for `DG` on every plane at
almost every point of the ball of radius `R > r`. Then every periodic solution of γ' = −G(γ)
inside the closed ball of radius `r` is constant. -/
theorem periodic_ball_const [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {G : E → E} {k : ℝ≥0} {L P r R : ℝ} {γ : ℝ → E}
    (hG : LipschitzWith k G) (hL : 0 ≤ L) (hrR : r < R)
    (hskew : ∀ᵐ x ∂μ, ‖x‖ < R → ∀ e v : E, ‖e‖ = 1 → ‖v‖ = 1 → ⟪e, v⟫ = 0 →
      W (fderiv ℝ G x) e v ^ 2 ≤ L * T (fderiv ℝ G x) e v)
    (hin : ∀ x, ‖x‖ = r → 0 < ⟪x, G x⟫)
    (hP : 0 < P) (hγ : ∀ t, HasDerivAt γ (-G (γ t)) t) (hper : ∀ t, γ (t + P) = γ t)
    (hγr : ∀ t, ‖γ t‖ ≤ r) (t : ℝ) : γ t = γ 0 :=
  periodic_ball_const_of_smooth_flows μ hG hL hrR hskew hin (smooth_flow_exists k) hP hγ hper
    hγr t

/-- Theorem 1(1) for the clipped field of C² strongly convex losses: if the Hessians satisfy the
bounds of Lemma 2 at every point, with condition number at most `K` or in dimension at most
two, then every periodic solution of equation (1) is constant. -/
theorem periodic_clipped_const {ι : Type*} [Fintype ι] {p : ι → ℝ}
    {f : ι → E → ℝ} {a : ι → ℝ} {m M : ι → E → ℝ} {c P : ℝ} {γ : ℝ → E}
    (hc : 0 < c) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (hf : ∀ i, ContDiff ℝ 2 (f i))
    (ha : ∀ i, 0 < a i)
    (hconv : ∀ i x v, a i * ⟪v, v⟫ ≤ fderiv ℝ (fderiv ℝ (f i)) x v v)
    (hlo : ∀ i x v, m i x * ⟪v, v⟫ ≤ fderiv ℝ (fderiv ℝ (f i)) x v v)
    (hhi : ∀ i x v, fderiv ℝ (fderiv ℝ (f i)) x v v ≤ M i x * ⟪v, v⟫)
    (hm : ∀ i x, 0 < m i x) (hmM : ∀ i x, m i x ≤ M i x)
    (hK : (∀ i x, M i x / m i x ≤ K) ∨ finrank ℝ E ≤ 2)
    (hP : 0 < P)
    (hγ : ∀ t, HasDerivAt γ (-weightedField p c (fun i => gradient (f i)) (γ t)) t)
    (hper : ∀ t, γ (t + P) = γ t) (t : ℝ) : γ t = γ 0 :=
  periodic_clipped_const_of_smooth_flows hc hp hp1 hf ha hconv hlo hhi hm hmM hK
    smooth_flow_exists hP hγ hper t

/-- Theorem 1(1) in terms of eigenvalues: for C² strongly convex losses on a finite-dimensional
space, if any two eigenvalues `μ`, `ν` of each Hessian satisfy `μ ≤ K ν`, or the dimension is at
most two, then every periodic solution of equation (1) is constant. The Hessian of `f i` at `x`
is the linear operator `fderiv ℝ (gradient (f i)) x`, the derivative of the gradient, and its
eigenvalues are those of `Module.End.HasEigenvalue`; the condition says that the largest
eigenvalue is at most `K` times the smallest, at every point and for every loss. -/
theorem periodic_clipped_const_eigenvalues {ι : Type*} [Fintype ι] {p : ι → ℝ}
    {f : ι → E → ℝ} {a : ι → ℝ} {c P : ℝ} {γ : ℝ → E}
    (hc : 0 < c) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (hf : ∀ i, ContDiff ℝ 2 (f i))
    (ha : ∀ i, 0 < a i)
    (hconv : ∀ i x v, a i * ⟪v, v⟫ ≤ fderiv ℝ (fderiv ℝ (f i)) x v v)
    (hK : (∀ i x (μ ν : ℝ),
        Module.End.HasEigenvalue (fderiv ℝ (gradient (f i)) x : E →ₗ[ℝ] E) μ →
        Module.End.HasEigenvalue (fderiv ℝ (gradient (f i)) x : E →ₗ[ℝ] E) ν → μ ≤ K * ν) ∨
      finrank ℝ E ≤ 2)
    (hP : 0 < P)
    (hγ : ∀ t, HasDerivAt γ (-weightedField p c (fun i => gradient (f i)) (γ t)) t)
    (hper : ∀ t, γ (t + P) = γ t) (t : ℝ) : γ t = γ 0 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact Subsingleton.elim _ _
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  have : Nonempty {v : E // v ≠ 0} := ⟨⟨v₀, hv₀⟩⟩
  have hgr (i : ι) (x : E) := jacobian_gradient (hf i).contDiffAt (x := x)
  -- The Rayleigh quotient of the Hessian; its infimum and supremum are eigenvalues.
  obtain ⟨Q, hQ⟩ : ∃ Q : ι → E → {v : E // v ≠ 0} → ℝ, Q = fun i x (v : {v : E // v ≠ 0}) =>
      ⟪fderiv ℝ (gradient (f i)) x (v : E), (v : E)⟫ / ‖(v : E)‖ ^ 2 := ⟨_, rfl⟩
  have hpos (v : {v : E // v ≠ 0}) : 0 < ⟪(v : E), v⟫ := real_inner_self_pos.mpr v.2
  have hQv (i : ι) (x : E) (v : {v : E // v ≠ 0}) :
      Q i x v * ⟪(v : E), v⟫ = fderiv ℝ (fderiv ℝ (f i)) x v v := by
    rw [hQ, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr v.2))]
    exact (hgr i x).2.1 v v
  have hQlo (i : ι) (x : E) (v : {v : E // v ≠ 0}) : a i ≤ Q i x v :=
    le_of_mul_le_mul_right ((hconv i x v).trans_eq (hQv i x v).symm) (hpos v)
  have hQhi (i : ι) (x : E) (v : {v : E // v ≠ 0}) :
      Q i x v ≤ ‖fderiv ℝ (fderiv ℝ (f i)) x‖ := by
    refine le_of_mul_le_mul_right ?_ (hpos v)
    rw [hQv, real_inner_self_eq_norm_sq]
    have h2 := (fderiv ℝ (fderiv ℝ (f i)) x).le_opNorm₂ v v
    have h3 := le_abs_self (fderiv ℝ (fderiv ℝ (f i)) x v v)
    rw [← Real.norm_eq_abs] at h3
    nlinarith
  have hbelow (i : ι) (x : E) : BddBelow (Set.range (Q i x)) :=
    ⟨a i, by rintro _ ⟨v, rfl⟩; exact hQlo i x v⟩
  have habove (i : ι) (x : E) : BddAbove (Set.range (Q i x)) :=
    ⟨‖fderiv ℝ (fderiv ℝ (f i)) x‖, by rintro _ ⟨v, rfl⟩; exact hQhi i x v⟩
  have hinf (i : ι) (x : E) : 0 < ⨅ v, Q i x v := (ha i).trans_le (le_ciInf (hQlo i x))
  refine periodic_clipped_const (m := fun i x => ⨅ v, Q i x v) (M := fun i x => ⨆ v, Q i x v)
    hc hp hp1 hf ha hconv (fun i x v => ?_) (fun i x v => ?_) hinf
    (fun i x => (ciInf_le (hbelow i x) ⟨v₀, hv₀⟩).trans (le_ciSup (habove i x) ⟨v₀, hv₀⟩))
    (hK.imp (fun h i x => ?_) id) hP hγ hper t
  · rcases eq_or_ne v 0 with rfl | hv
    · simp
    · rw [← hQv i x ⟨v, hv⟩]
      exact mul_le_mul_of_nonneg_right (ciInf_le (hbelow i x) ⟨v, hv⟩) (hpos ⟨v, hv⟩).le
  · rcases eq_or_ne v 0 with rfl | hv
    · simp
    · rw [← hQv i x ⟨v, hv⟩]
      exact mul_le_mul_of_nonneg_right (le_ciSup (habove i x) ⟨v, hv⟩) (hpos ⟨v, hv⟩).le
  · rw [div_le_iff₀ (hinf i x)]
    subst hQ
    exact h i x _ _ (hgr i x).2.2.hasEigenvalue_iSup_of_finiteDimensional
      (hgr i x).2.2.hasEigenvalue_iInf_of_finiteDimensional

end Clipping
