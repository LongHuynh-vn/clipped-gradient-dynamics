module

public import Mathlib.Analysis.ODE.ExistUnique

/-!
# Global solutions of Lipschitz equations

Let `f : ℝ → E → E` be a time-dependent field on a Banach space that is continuous in time and
Lipschitz in space, uniformly on compact time intervals. The field need not be bounded. Then the
equation `γ' t = f t (γ t)` has exactly one solution on all of `ℝ` through each point.

The proof cuts a compact time interval into pieces short enough for the Picard-Lindelöf theorem
on a ball whose radius is proportional to the length of the piece, glues the pieces, runs time
backwards for the part before the initial time, and passes to `ℝ` by uniqueness. The autonomous
globally Lipschitz field and the linear equation with continuous coefficients are special cases.
-/

@[expose] public section
noncomputable section
namespace Clipping
open Metric Set Filter
open scoped NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Local existence on a short interval. If the field is continuous in time and `K`-Lipschitz in
space for times in `[a, b]`, and `2 K (b - a) ≤ 1`, then a solution starts at time `a` from any
point and lives on all of `[a, b]`. The proof applies Picard-Lindelöf on the ball of radius
`2 M (b - a)` around the initial point, where `M` bounds the field at that point over `[a, b]`. -/
theorem ode_exists_local [CompleteSpace E] {f : ℝ → E → E} (hc : ∀ x, Continuous fun t => f t x)
    {K : ℝ≥0} {a b : ℝ} (hab : a ≤ b) (hK : ∀ t ∈ Icc a b, LipschitzWith K (f t))
    (hKab : 2 * K * (b - a) ≤ 1) (y : E) :
    ∃ α : ℝ → E, α a = y ∧ ∀ t ∈ Icc a b, HasDerivWithinAt α (f t (α t)) (Icc a b) t := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc y).continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM a (left_mem_Icc.2 hab))
  have hba : 0 ≤ b - a := sub_nonneg.2 hab
  have hK0 : (0 : ℝ) ≤ K := K.coe_nonneg
  have hρ : 0 ≤ 2 * M * (b - a) := by positivity
  have hL : 0 ≤ M + K * (2 * M * (b - a)) := by positivity
  have hp : IsPicardLindelof f (tmin := a) (tmax := b) ⟨a, left_mem_Icc.2 hab⟩ y
      ⟨2 * M * (b - a), hρ⟩ 0 ⟨M + K * (2 * M * (b - a)), hL⟩ K :=
    { lipschitzOnWith := fun t ht => (hK t ht).lipschitzOnWith
      continuousOn := fun x _ => (hc x).continuousOn
      norm_le := fun t ht x hx => by
        have hx' : dist x y ≤ 2 * M * (b - a) := hx
        have h1 := (hK t ht).dist_le_mul x y
        have h2 := norm_sub_norm_le (f t x) (f t y)
        have h3 := mul_le_mul_of_nonneg_left hx' hK0
        rw [dist_eq_norm] at h1
        show ‖f t x‖ ≤ M + K * (2 * M * (b - a))
        linarith [hM t ht]
      mul_max_le := by
        show (M + K * (2 * M * (b - a))) * max (b - a) (a - a) ≤
          2 * M * (b - a) - ((0 : ℝ≥0) : ℝ)
        rw [sub_self, max_eq_left hba, NNReal.coe_zero, sub_zero]
        nlinarith [mul_nonneg (mul_nonneg hM0 hba) (sub_nonneg.2 hKab)] }
  exact hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- Gluing: a solution on `[c, d]` and a solution on `[d, e]` that agree at `d` combine into a
solution on `[c, e]`. -/
theorem ode_glue {f : ℝ → E → E} {α β : ℝ → E} {c d e : ℝ} (hcd : c ≤ d) (hde : d ≤ e)
    (hα : ∀ t ∈ Icc c d, HasDerivWithinAt α (f t (α t)) (Icc c d) t)
    (hβ : ∀ t ∈ Icc d e, HasDerivWithinAt β (f t (β t)) (Icc d e) t) (hd : α d = β d) :
    ∀ t ∈ Icc c e, HasDerivWithinAt (fun s => if s ≤ d then α s else β s)
      (f t (if t ≤ d then α t else β t)) (Icc c e) t := by
  intro t ht
  have hγα : ∀ s ∈ Icc c d, (if s ≤ d then α s else β s) = α s := fun s hs => ite_eq_left hs.2
  have hγβ : ∀ s ∈ Icc d e, (if s ≤ d then α s else β s) = β s := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h | h
    · rw [← h, ite_eq_left le_rfl, hd]
    · exact ite_eq_right (not_le.2 h)
  rcases lt_trichotomy t d with h | h | h
  · have hs : t ∈ Icc c d := ⟨ht.1, h.le⟩
    have hn : Icc c d ∈ 𝓝[Icc c e] t :=
      mem_nhdsWithin.2 ⟨Iio d, isOpen_Iio, h, fun s hs' => ⟨hs'.2.1, le_of_lt hs'.1⟩⟩
    rw [hγα t hs]
    exact ((hα t hs).mono_of_mem_nhdsWithin hn).congr_of_eventuallyEq
      (mem_of_superset hn hγα) (hγα t hs)
  · have hs : t ∈ Icc c d := ⟨ht.1, h.le⟩
    have hs' : t ∈ Icc d e := ⟨h.ge, ht.2⟩
    have hαβ : β t = α t := by rw [h]; exact hd.symm
    have h1 : HasDerivWithinAt (fun s => if s ≤ d then α s else β s) (f t (α t)) (Icc c d) t :=
      (hα t hs).congr hγα (hγα t hs)
    have h2 : HasDerivWithinAt (fun s => if s ≤ d then α s else β s) (f t (α t)) (Icc d e) t := by
      rw [← hαβ]
      exact (hβ t hs').congr hγβ (hγβ t hs')
    rw [hγα t hs, ← Icc_union_Icc_eq_Icc hcd hde]
    exact h1.union h2
  · have hs : t ∈ Icc d e := ⟨h.le, ht.2⟩
    have hn : Icc d e ∈ 𝓝[Icc c e] t :=
      mem_nhdsWithin.2 ⟨Ioi d, isOpen_Ioi, h, fun s hs' => ⟨le_of_lt hs'.1, hs'.2.2⟩⟩
    rw [hγβ t hs]
    exact ((hβ t hs).mono_of_mem_nhdsWithin hn).congr_of_eventuallyEq
      (mem_of_superset hn hγβ) (hγβ t hs)

/-- Existence on a compact interval, forward in time. If the field is continuous in time and
`K`-Lipschitz in space for times in `[a, b]`, then a solution starting at time `a` from any point
lives on all of `[a, b]`. The interval is cut into pieces of length at most `1 / (2 (K + 1))`. -/
theorem ode_exists_Icc_right [CompleteSpace E] {f : ℝ → E → E}
    (hc : ∀ x, Continuous fun t => f t x) {K : ℝ≥0} {a b : ℝ} (hab : a ≤ b)
    (hK : ∀ t ∈ Icc a b, LipschitzWith K (f t)) (y : E) :
    ∃ α : ℝ → E, α a = y ∧ ∀ t ∈ Icc a b, HasDerivWithinAt α (f t (α t)) (Icc a b) t := by
  have hK0 : (0 : ℝ) ≤ K := K.coe_nonneg
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ 2 * (K + 1) * δ = 1 :=
    ⟨1 / (2 * (K + 1)), by positivity, by field_simp⟩
  have key : ∀ n : ℕ, ∀ b' ∈ Icc a b, 2 * (K + 1) * (b' - a) ≤ n →
      ∃ α : ℝ → E, α a = y ∧ ∀ t ∈ Icc a b', HasDerivWithinAt α (f t (α t)) (Icc a b') t := by
    intro n
    induction n with
    | zero =>
      intro b' hb' hn
      rw [Nat.cast_zero] at hn
      refine ode_exists_local hc hb'.1 (fun t ht => hK t ⟨ht.1, ht.2.trans hb'.2⟩) ?_ y
      nlinarith [hb'.1]
    | succ n ih =>
      intro b' hb' hn
      push_cast at hn
      have had : a ≤ max a (b' - δ) := le_max_left _ _
      have hdb : max a (b' - δ) ≤ b' := max_le hb'.1 (by linarith)
      have hbd : b' - max a (b' - δ) ≤ δ := by linarith [le_max_right a (b' - δ)]
      have hdn : 2 * (K + 1) * (max a (b' - δ) - a) ≤ n := by
        rcases le_total a (b' - δ) with h | h
        · rw [max_eq_right h]
          linarith
        · rw [max_eq_left h, sub_self, mul_zero]
          exact n.cast_nonneg
      obtain ⟨α, hα0, hα⟩ := ih _ ⟨had, hdb.trans hb'.2⟩ hdn
      obtain ⟨β, hβ0, hβ⟩ := ode_exists_local hc hdb
        (fun t ht => hK t ⟨had.trans ht.1, ht.2.trans hb'.2⟩)
        (by nlinarith [mul_nonneg hK0 (sub_nonneg.2 hbd)]) (α (max a (b' - δ)))
      exact ⟨_, by simp only [ite_eq_left had, hα0], ode_glue had hdb hα hβ hβ0.symm⟩
  exact key ⌈2 * (K + 1) * (b - a)⌉₊ b ⟨hab, le_rfl⟩ (Nat.le_ceil _)

/-- Existence on a compact interval, backward in time: a solution ending at time `b` at any point
lives on all of `[a, b]`. This is the forward statement for the reversed field
`(t, x) ↦ -f (-t) x`. -/
theorem ode_exists_Icc_left [CompleteSpace E] {f : ℝ → E → E}
    (hc : ∀ x, Continuous fun t => f t x) {K : ℝ≥0} {a b : ℝ} (hab : a ≤ b)
    (hK : ∀ t ∈ Icc a b, LipschitzWith K (f t)) (y : E) :
    ∃ α : ℝ → E, α b = y ∧ ∀ t ∈ Icc a b, HasDerivWithinAt α (f t (α t)) (Icc a b) t := by
  obtain ⟨β, hβ0, hβ⟩ := ode_exists_Icc_right (f := fun t x => -f (-t) x)
    (fun x => ((hc x).comp continuous_neg).neg) (neg_le_neg hab)
    (fun t ht => (hK (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).neg) y
  have hmt : MapsTo Neg.neg (Icc a b) (Icc (-b) (-a)) :=
    fun s hs => ⟨neg_le_neg hs.2, neg_le_neg hs.1⟩
  refine ⟨fun t => β (-t), hβ0, fun t ht => ?_⟩
  refine ((hβ (-t) (hmt ht)).scomp t (hasDerivWithinAt_neg t _) hmt).congr_deriv ?_
  simp

/-- Existence on a compact interval. If the field is continuous in time and `K`-Lipschitz in space
for times in `[a, b]`, then through any point at any time `t₀ ∈ [a, b]` there is a solution on all
of `[a, b]`. -/
theorem ode_exists_Icc [CompleteSpace E] {f : ℝ → E → E} (hc : ∀ x, Continuous fun t => f t x)
    {K : ℝ≥0} {a b : ℝ} (hK : ∀ t ∈ Icc a b, LipschitzWith K (f t)) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (x₀ : E) :
    ∃ α : ℝ → E, α t₀ = x₀ ∧ ∀ t ∈ Icc a b, HasDerivWithinAt α (f t (α t)) (Icc a b) t := by
  obtain ⟨α, hα0, hα⟩ := ode_exists_Icc_left hc ht₀.1
    (fun t ht => hK t ⟨ht.1, ht.2.trans ht₀.2⟩) x₀
  obtain ⟨β, hβ0, hβ⟩ := ode_exists_Icc_right hc ht₀.2
    (fun t ht => hK t ⟨ht₀.1.trans ht.1, ht.2⟩) x₀
  exact ⟨_, by simp only [le_refl, ite_true, hα0], ode_glue ht₀.1 ht₀.2 hα hβ (hα0.trans hβ0.symm)⟩

/-- Global existence for a time-dependent field that is continuous in time and Lipschitz in space,
uniformly on compact time intervals. No bound on the field is needed. Solutions on
`[t₀ - n - 1, t₀ + n + 1]` agree on their common domains by uniqueness and are glued. -/
theorem ode_exists [CompleteSpace E] {f : ℝ → E → E} (hc : ∀ x, Continuous fun t => f t x)
    (hl : ∀ T : ℝ, ∃ K : ℝ≥0, ∀ t ∈ Icc (-T) T, LipschitzWith K (f t)) (t₀ : ℝ) (x₀ : E) :
    ∃ γ : ℝ → E, γ t₀ = x₀ ∧ ∀ t, HasDerivAt γ (f t (γ t)) t := by
  choose K hK using hl
  have hsub : ∀ n : ℕ,
      Icc (t₀ - (n + 1)) (t₀ + (n + 1)) ⊆ Icc (-(|t₀| + n + 1)) (|t₀| + n + 1) := by
    intro n s hs
    have h1 := neg_abs_le t₀
    have h2 := le_abs_self t₀
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hloc : ∀ n : ℕ, ∃ α : ℝ → E, α t₀ = x₀ ∧ ∀ t ∈ Icc (t₀ - (n + 1)) (t₀ + (n + 1)),
      HasDerivWithinAt α (f t (α t)) (Icc (t₀ - (n + 1)) (t₀ + (n + 1))) t := fun n =>
    ode_exists_Icc hc (fun t ht => hK _ t (hsub n ht))
      ⟨by linarith [n.cast_nonneg (α := ℝ)], by linarith [n.cast_nonneg (α := ℝ)]⟩ x₀
  choose α hα0 hα using hloc
  have hagree : ∀ m n : ℕ, m ≤ n → ∀ t ∈ Icc (t₀ - (m + 1)) (t₀ + (m + 1)),
      α m t = α n t := by
    intro m n hmn t ht
    have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have hin : ∀ s ∈ Ioo (t₀ - (m + 1)) (t₀ + (m + 1)),
        s ∈ Icc (t₀ - (n + 1)) (t₀ + (n + 1)) ∧
          Icc (t₀ - (n + 1)) (t₀ + (n + 1)) ∈ 𝓝 s ∧ Icc (t₀ - (m + 1)) (t₀ + (m + 1)) ∈ 𝓝 s :=
      fun s hs => ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩,
        Icc_mem_nhds (by linarith [hs.1]) (by linarith [hs.2]), Icc_mem_nhds hs.1 hs.2⟩
    refine ODE_solution_unique_of_mem_Icc (v := f) (s := fun _ => univ) (K := K (|t₀| + m + 1))
      (fun s hs => (hK _ s (hsub m (Ioo_subset_Icc_self hs))).lipschitzOnWith) (t₀ := t₀)
      ⟨by linarith, by linarith⟩ (fun s hs => (hα m s hs).continuousWithinAt)
      (fun s hs => (hα m s (Ioo_subset_Icc_self hs)).hasDerivAt (hin s hs).2.2)
      (fun _ _ => mem_univ _)
      (fun s hs => (hα n s ⟨by linarith [hs.1], by linarith [hs.2]⟩).continuousWithinAt.mono
        (Icc_subset_Icc (by linarith) (by linarith)))
      (fun s hs => (hα n s (hin s hs).1).hasDerivAt (hin s hs).2.1)
      (fun _ _ => mem_univ _) (by rw [hα0, hα0]) ht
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
  exact hd.congr_of_eventuallyEq (mem_of_superset hI fun s hs => hglue (N t) s hs)

/-- Global uniqueness for a time-dependent field that is Lipschitz in space, uniformly on compact
time intervals: two solutions on `ℝ` that agree at one time coincide. -/
theorem ode_unique {f : ℝ → E → E}
    (hl : ∀ T : ℝ, ∃ K : ℝ≥0, ∀ t ∈ Icc (-T) T, LipschitzWith K (f t)) {γ δ : ℝ → E}
    (hγ : ∀ t, HasDerivAt γ (f t (γ t)) t) (hδ : ∀ t, HasDerivAt δ (f t (δ t)) t) {t₀ : ℝ}
    (h0 : γ t₀ = δ t₀) : γ = δ := by
  funext t
  obtain ⟨K, hK⟩ := hl (|t| + |t₀| + 1)
  have h1 := neg_abs_le t
  have h2 := le_abs_self t
  have h3 := neg_abs_le t₀
  have h4 := le_abs_self t₀
  exact ODE_solution_unique_of_mem_Icc (v := f) (s := fun _ => univ) (K := K)
    (fun s hs => (hK s (Ioo_subset_Icc_self hs)).lipschitzOnWith) (t₀ := t₀)
    ⟨by linarith, by linarith⟩ (HasDerivAt.continuousOn fun s _ => hγ s) (fun s _ => hγ s)
    (fun _ _ => mem_univ _) (HasDerivAt.continuousOn fun s _ => hδ s) (fun s _ => hδ s)
    (fun _ _ => mem_univ _) h0 ⟨by linarith, by linarith⟩

/-- An autonomous globally Lipschitz field has exactly one solution on `ℝ` through each point. -/
theorem ode_lipschitz_existsUnique [CompleteSpace E] {F : E → E} {K : ℝ≥0}
    (hF : LipschitzWith K F) (x₀ : E) :
    ∃! γ : ℝ → E, γ 0 = x₀ ∧ ∀ t, HasDerivAt γ (F (γ t)) t := by
  have hl : ∀ T : ℝ, ∃ K' : ℝ≥0, ∀ t ∈ Icc (-T) T, LipschitzWith K' ((fun _ : ℝ => F) t) :=
    fun _ => ⟨K, fun _ _ => hF⟩
  obtain ⟨γ, hγ0, hγ⟩ := ode_exists (f := fun _ => F) (fun _ => continuous_const) hl 0 x₀
  exact ⟨γ, ⟨hγ0, hγ⟩, fun δ hδ => ode_unique (f := fun _ => F) hl hδ.2 hγ (hδ.1.trans hγ0.symm)⟩

/-- A continuous family of operators is uniformly Lipschitz on compact time intervals, both acting
on vectors and acting on operators by composition on the left. -/
theorem ode_linear_lipschitz {A : ℝ → E →L[ℝ] E} (hA : Continuous A) (T : ℝ) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc (-T) T,
      LipschitzWith K (A t) ∧ LipschitzWith K fun U : E →L[ℝ] E => A t ∘L U := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hA.continuousOn
  have hCt : ∀ t ∈ Icc (-T) T, ‖A t‖ ≤ C.toNNReal := fun t ht =>
    (hC t ht).trans (Real.le_coe_toNNReal C)
  refine ⟨C.toNNReal, fun t ht => ⟨ContinuousLinearMap.lipschitzWith_of_opNorm_le (hCt t ht), ?_⟩⟩
  refine LipschitzWith.of_dist_le_mul fun U V => ?_
  rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.comp_sub]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (hCt t ht) (norm_nonneg _))

/-- Fundamental solution of a linear equation with continuous coefficient: there is a family of
operators `U` with `U 0 = id` and `U' t = A t ∘ U t` on all of `ℝ`. -/
theorem ode_linear_exists [CompleteSpace E] {A : ℝ → E →L[ℝ] E} (hA : Continuous A) :
    ∃ U : ℝ → E →L[ℝ] E, U 0 = ContinuousLinearMap.id ℝ E ∧ ∀ t, HasDerivAt U (A t ∘L U t) t :=
  ode_exists (f := fun t U => A t ∘L U) (fun _ => hA.clm_comp continuous_const)
    (fun T => (ode_linear_lipschitz hA T).imp fun _ hK t ht => (hK t ht).2) 0 _

/-- Uniqueness for the operator form of a linear equation with continuous coefficient: two
solutions of `U' t = A t ∘ U t` on `ℝ` that agree at one time coincide. -/
theorem ode_linear_unique {A : ℝ → E →L[ℝ] E} (hA : Continuous A) {U V : ℝ → E →L[ℝ] E}
    (hU : ∀ t, HasDerivAt U (A t ∘L U t) t) (hV : ∀ t, HasDerivAt V (A t ∘L V t) t) {t₀ : ℝ}
    (h0 : U t₀ = V t₀) : U = V :=
  ode_unique (f := fun t U => A t ∘L U)
    (fun T => (ode_linear_lipschitz hA T).imp fun _ hK t ht => (hK t ht).2) hU hV h0

/-- The fundamental solution of a linear equation with continuous coefficient is unique. -/
theorem ode_linear_existsUnique [CompleteSpace E] {A : ℝ → E →L[ℝ] E} (hA : Continuous A) :
    ∃! U : ℝ → E →L[ℝ] E, U 0 = ContinuousLinearMap.id ℝ E ∧ ∀ t, HasDerivAt U (A t ∘L U t) t := by
  obtain ⟨U, hU0, hU⟩ := ode_linear_exists hA
  exact ⟨U, ⟨hU0, hU⟩, fun V hV => ode_linear_unique hA hV.2 hU (hV.1.trans hU0.symm)⟩

/-- Vector form of a linear equation with continuous coefficient: through every vector `v₀` at
every time `t₀` there is a solution of `v' t = A t (v t)` on all of `ℝ`. -/
theorem ode_linear_vector_exists [CompleteSpace E] {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    (t₀ : ℝ) (v₀ : E) : ∃ v : ℝ → E, v t₀ = v₀ ∧ ∀ t, HasDerivAt v (A t (v t)) t :=
  ode_exists (f := fun t x => A t x) (fun _ => hA.clm_apply continuous_const)
    (fun T => (ode_linear_lipschitz hA T).imp fun _ hK t ht => (hK t ht).1) t₀ v₀

/-- Uniqueness for the vector form of a linear equation with continuous coefficient. -/
theorem ode_linear_vector_unique {A : ℝ → E →L[ℝ] E} (hA : Continuous A) {v w : ℝ → E}
    (hv : ∀ t, HasDerivAt v (A t (v t)) t) (hw : ∀ t, HasDerivAt w (A t (w t)) t) {t₀ : ℝ}
    (h0 : v t₀ = w t₀) : v = w :=
  ode_unique (f := fun t x => A t x)
    (fun T => (ode_linear_lipschitz hA T).imp fun _ hK t ht => (hK t ht).1) hv hw h0

/-- A solution of the operator form, applied to a fixed vector, solves the vector form. -/
theorem ode_linear_apply {A U : ℝ → E →L[ℝ] E} (hU : ∀ t, HasDerivAt U (A t ∘L U t) t) (v₀ : E) :
    ∀ t, HasDerivAt (fun s => U s v₀) (A t (U t v₀)) t := fun t => by
  simpa using (hU t).clm_apply (hasDerivAt_const t v₀)

end Clipping
