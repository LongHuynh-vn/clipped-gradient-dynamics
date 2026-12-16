# The Sharp Condition-Number Threshold for Periodic Orbits in Per-Sample Clipped Gradient Flow

This index maps 277 Lean theorems to the paper’s numbered results. Section 2 develops the trace and circulation estimates for Theorem 1(1). Section 3 gives the eight-quadratic construction for Theorem 1(2) and the mean-conditioning extension for Theorem 1(3). Proposition 3 in Section 3.3 gives the explicit parameter choice.

Twelve theorems are conditional: each takes as an explicit hypothesis a transported surface, a flow, or the existence of smooth flows that it does not construct, and its entry begins with the word Conditional. They are `transport_variation`, `transport_area_deriv`, `transport_circulation_bound`, `transport_cone_circulation`, `transport_energy_bound`, `transport_circulation_close`, `periodic_const_of_transport`, `periodic_const_of_flow`, `periodic_const_of_approx`, `periodic_const_of_smooth_flows`, `periodic_ball_const_of_smooth_flows` and `periodic_clipped_const_of_smooth_flows`. In particular, Theorem 1(1) in dimension at least two is proved only under the hypothesis that every smooth globally Lipschitz vector field has a global flow that is jointly C² in time and initial point. See [Not formalized](#not-formalized).

| Result | Main Lean statements |
| --- | --- |
| [Critical value](#threshold-and-minimum) | `delta_boundary`, `delta_pos`, `delta_nonneg_iff` |
| [Plane estimate](#trace-and-skew-on-a-plane) | `trace_bound`, `skew_bound`, `clipped_skew_trace`, `weighted_skew_trace` |
| [Local change of area](#frame-changes-and-infinitesimal-area) | `tangent_area` |
| [Integral inequalities](#circulation-and-area) | `area_cauchy_schwarz`, `circulation_bound`, `filling_bound`, `time_bound` |
| [Spectrum and budget](#seed-hessian-and-budget) | `eigenvalues_zero`, `kappa_bounds`, `kappa_gap`, `condition_budget` |
| [Numerical margins](#radial-coefficients-and-error-margins) | `error_at_cap`, `error_bounds`, `sign_margins`, `contraction_sign` |
| [Complex estimates](#real-and-complex-operator-bounds) | `perturbation_norm`, `operator_bound`, `complex_normalization` |
| [Eight frames](#eight-equally-weighted-frames) | `frame_spectrum`, `cancellation`, `linearization` |
| [Vertical contraction](#real-gradients-and-vertical-contraction) | `real_normalization`, `vertical_contraction` |
| [Balancing the mean](#balancing-the-mean-hessian) | `balance_spectrum`, `balance_margin`, `balancing` |
| [Nonlinear symmetry](#nonlinear-equivariance) | `clipped_equivariant`, `unit_equivariant` |
| [Saturation and return](#saturation-and-the-return-argument) | `all_saturated`, `saturated_rescaling`, `return_fixed_point`, `multiplier_range` |
| [Clipping rule](#the-clipping-rule-and-its-derivative) | `clip_norm_le`, `clip_hasFDerivAt_unclipped`, `clip_hasFDerivAt_saturated` |
| [Local field](#from-losses-to-the-local-field) | `adapted_frame`, `jacobian_off_seam`, `seam_null`, `weightedField_ae_losses`, `inward_field`, `monotone_periodic_const` |
| [Stokes and Theorem 1(1)](#stokes-transported-surfaces-and-the-periodic-orbit-contradiction) | `green_rectangle`, `cone_circulation`, `transport_area_deriv` (conditional), `transport_energy_bound` (conditional), `periodic_clipped_const_of_smooth_flows` (conditional) |
| [Analytic remainders](#analytic-remainders-and-normalized-drifts) | `binom_jet`, `tail_bound`, `remainder_tails`, `drift_signs`, `drift_contraction` |
| [Ten losses](#ten-losses-and-the-added-pair) | `pair_C1_small`, `pair_tendsto_C1`, `tenloss_C1` |
| [Flows](#flows-of-equation-1) | `flow_losses`, `flow_eight` |
| [Dynamics above the threshold](#dynamics-above-the-threshold) | `annulus_invariant`, `oneTurn_fixed`, `orbit_exists`, `hyperbolic_multiplier` |

### Reproduction

Lean and Mathlib are pinned to v4.37.0. The dependency manifest fixes Mathlib at `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. With Elan and Lake available, run the following in the project root. The first command retrieves matching compiled dependencies.

```sh
lake exe cache get
lake build
lake env lean Axioms.lean > AXIOMS.txt
```

[Clipping.lean](Clipping.lean) imports all proof modules. [Axioms.lean](Axioms.lean) queries every theorem. [AXIOMS.txt](AXIOMS.txt) contains the resulting dependency lists. Every list is exactly `[propext, Classical.choice, Quot.sound]`.

### Reading the statements

All declarations are in the `Clipping` namespace. Each section shows the relevant definitions and shared binders from its module, followed by the theorem headers without proof bodies. Lean generalizes only the section variables used in each header. Each entry states the matching formula or identifies an auxiliary implication, with differences in assumptions. See [Not formalized](#not-formalized) for the boundary of the result.

## Threshold and minimum

[Clipping.Threshold](Clipping/Threshold.lean)

The constant `K` here always denotes K∗ = 5+4√2. The paper’s sample condition number is k = M/m. In particular `K` is never a variable global bound. Decimal literals in real expressions are exact rationals.

```lean
def K : ℝ := 5 + 4 * Real.sqrt 2
def Delta (k : ℝ) : ℝ := 1 - (k - 1)^2 / (8 * (k + 1))
def planeQuad (k w : ℝ) : ℝ := 1 + (k + 1) / 2 * w^2 - (k - 1) / 2 * w
```

### `sqrt_two_bounds`

**Section 1.2, Theorem 1, and Section 3.1.** The threshold and the Hessian use √2. The rational enclosure 1.414 < √2 < 1.415 is an auxiliary bound for their signs. No hypotheses.

```lean
theorem sqrt_two_bounds : 1.414 < Real.sqrt 2 ∧ Real.sqrt 2 < 1.415
```

### `delta_factor`

**Section 2.1, proof of Lemma 2.** The sign of Δ(k) changes at K∗ for k ≥ 1. This helper factors 8(k+1)Δ(k) exactly, retaining the second root 5−4√2.

```lean
theorem delta_factor {k : ℝ} (hk : 1 ≤ k) :
    8 * (k + 1) * Delta k = (K - k) * (k - 5 + 4 * Real.sqrt 2)
```

### `delta_boundary`

**Section 2.1, Lemma 2.** Δ(5+4√2) = 0. No hypotheses.

```lean
theorem delta_boundary : Delta K = 0
```

### `delta_pos`

**Section 2.1, Lemma 2.** Δ(k) > 0 throughout 1 ≤ k < K∗. Both inequalities on k are explicit.

```lean
theorem delta_pos {k : ℝ} (hk : 1 ≤ k) (h : k < K) : 0 < Delta k
```

### `delta_nonneg_iff`

**Section 2.1, Lemma 2.** For k ≥ 1, Δ(k) ≥ 0 if and only if k ≤ K∗. Same domain.

```lean
theorem delta_nonneg_iff {k : ℝ} (hk : 1 ≤ k) : 0 ≤ Delta k ↔ k ≤ K
```

### `planeQuad_complete`

**Section 2.1, proof of Lemma 2.** The quadratic in w has minimum Δ(k) at w = (k−1)/(2(k+1)). The identity exhibits the squared distance to that point for all real w, including values outside [0,1].

```lean
theorem planeQuad_complete {k : ℝ} (hk : 1 ≤ k) (w : ℝ) :
    planeQuad k w = Delta k + (k + 1) / 2 * (w - (k - 1) / (2 * (k + 1)))^2
```

### `planeQuad_min`

**Section 2.1, proof of Lemma 2.** 1+(k+1)w²/2−(k−1)w/2 ≥ Δ(k) for k ≥ 1. The proof works for every real w.

```lean
theorem planeQuad_min {k : ℝ} (hk : 1 ≤ k) (w : ℝ) : Delta k ≤ planeQuad k w
```

### `endpoint_direction`

**Section 2.1, proof of Lemma 2.** Substituting K∗ into the minimizer gives √2−1, as checked in `code/threshold.py`. No hypotheses.

```lean
theorem endpoint_direction : (K - 1) / (2 * (K + 1)) = Real.sqrt 2 - 1
```

## Trace and skew on a plane

[Clipping.Plane](Clipping/Plane.lean)

Work in a real inner product space. The lower and upper scalar bounds are inequalities on the quadratic form, so they need not be attained eigenvalues. In the paper’s adapted orthonormal frame, r = ⟪v,Hv⟫−m = vᵀ(H−mI)v. The proofs do not need ⟪e,v⟫ = 0. Unit v is required where the subtraction of m enters the skew bound. The pointwise clipped operator is defined by the derivative formula in Section 2.1.

```lean
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
structure Bounds (H : E →ₗ[ℝ] E) (m M : ℝ) : Prop where
  symm : H.IsSymmetric
  lo (x : E) : m * ⟪x, x⟫ ≤ ⟪x, H x⟫
  hi (x : E) : ⟪x, H x⟫ ≤ M * ⟪x, x⟫
def Q (u x : E) : E := x - ⟪x, u⟫ • u
def J (H : E →ₗ[ℝ] E) (u : E) (α : ℝ) (x : E) : E := α • Q u (H x)
def T (A : E → E) (e v : E) : ℝ := ⟪e, A e⟫ + ⟪v, A v⟫
def W (A : E → E) (e v : E) : ℝ := ⟪e, A v⟫ - ⟪v, A e⟫
variable {H : E →ₗ[ℝ] E} {u e v : E} {m M α : ℝ}
```

### `projection_sq`

**Section 2.1, proof of Lemma 2.** For Q = I−uuᵀ, eᵀQe = ‖Qe‖². Lean also gives ‖Qe‖² = ‖e‖²−(eᵀu)². Only u needs unit norm.

```lean
theorem projection_sq (hu : ‖u‖ = 1) (e : E) :
    ⟪Q u e, e⟫ = ‖Q u e‖^2 ∧ ‖Q u e‖^2 = ‖e‖^2 - ⟪e, u⟫^2
```

### `midpoint_bound`

**Section 2.1, proof of Lemma 2.** (Qe)ᵀHe ≥ (M+m)w²/2−(M−m)w/2. This is the contribution of the midpoint decomposition. Lean obtains it by testing the quadratic-form bounds on Qe ± we. Both e and u are unit vectors.

```lean
theorem midpoint_bound (h : Bounds H m M) (hu : ‖u‖ = 1) (he : ‖e‖ = 1) :
    (M + m) / 2 * ‖Q u e‖^2 - (M - m) / 2 * ‖Q u e‖ ≤ ⟪Q u e, H e⟫
```

### `trace_bound`

**Section 2.1, Lemma 2, equation (2).** T(J)/α ≥ vᵀ(H−mI)v + m·planeQuad(k,w) ≥ vᵀ(H−mI)v + mΔ(k). The two inequalities are listed in increasing order. Lean uses vᵀHv−m, equal to the displayed remainder for unit v. Besides the spectral assumptions, Lean needs v ⟂ u, unit e and u, and α > 0.

```lean
theorem trace_bound (h : Bounds H m M) (hm : 0 < m) (hmM : m ≤ M)
    (hu : ‖u‖ = 1) (he : ‖e‖ = 1) (hv : ⟪v, u⟫ = 0) (ha : 0 < α) :
    (⟪v, H v⟫ - m) + m * Delta (M / m) ≤
      (⟪v, H v⟫ - m) + m * planeQuad (M / m) ‖Q u e‖ ∧
    (⟪v, H v⟫ - m) + m * planeQuad (M / m) ‖Q u e‖ ≤ T (J H u α) e v / α
```

### `skew_remainder`

**Section 2.1, proof of Lemma 2.** (uᵀ(H−mI)v)² ≤ (M−m)vᵀ(H−mI)v. The unit and orthogonality hypotheses turn the left side into (uᵀHv)² and the final factor into vᵀHv−m. The proof tests the lower bound on xu+v for all real x.

```lean
theorem skew_remainder (h : Bounds H m M) (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (hvu : ⟪v, u⟫ = 0) :
    ⟪u, H v⟫^2 ≤ (M - m) * (⟪v, H v⟫ - m)
```

### `skew_bound`

**Section 2.1, Lemma 2, equation (2).** W(J)² = α²(eᵀu)²(uᵀ(H−mI)v)² ≤ α²(M−m)vᵀ(H−mI)v. Unit e, v and u and v ⟂ u suffice. The squaring allows arbitrary real α.

```lean
theorem skew_bound (h : Bounds H m M) (hu : ‖u‖ = 1) (he : ‖e‖ = 1)
    (hv : ‖v‖ = 1) (hvu : ⟪v, u⟫ = 0) (α : ℝ) :
    W (J H u α) e v ^ 2 = α^2 * ⟪e, u⟫^2 * ⟪u, H v⟫^2 ∧
    W (J H u α) e v ^ 2 ≤ α^2 * (M - m) * (⟪v, H v⟫ - m)
```

### `retained_skew_trace`

**Section 2.2, application of Lemma 2 before equation (3).** W² ≤ LT follows from the retained term r ≤ T/α and W² ≤ α²(M−m)r. This scalar helper isolates the step after discarding a nonnegative trace margin, with 0 < α ≤ 1 and L ≥ M.

```lean
theorem retained_skew_trace {r t w L : ℝ} (hm : 0 < m) (hmM : m ≤ M) (hL : M ≤ L)
    (ha : 0 < α) (ha1 : α ≤ 1) (hr : 0 ≤ r) (ht : r ≤ t / α)
    (hw : w^2 ≤ α^2 * (M - m) * r) : w^2 ≤ L * t
```

### `scalar_skew_trace`

**Section 2.2, application of Lemma 2 before equation (3).** For k = M/m ≤ K∗ the estimates in Lemma 2 imply W² ≤ LT even if Δ(k) = 0. The hypotheses are scalar versions of those estimates. The following sample lemmas prove them in the vector setting.

```lean
theorem scalar_skew_trace {r t w L : ℝ} (hm : 0 < m) (hmM : m ≤ M) (hL : M ≤ L)
    (ha : 0 < α) (ha1 : α ≤ 1) (hk : M / m ≤ K)
    (hr : 0 ≤ r) (ht : r + m * Delta (M / m) ≤ t / α)
    (hw : w^2 ≤ α^2 * (M - m) * r) : w^2 ≤ L * t
```

### `whole_plane`

**Section 2.1, Lemma 2, and Section 2.2, proof of Theorem 1(1).** When w = 0 the trace is strictly positive and W² ≤ LT without a condition-number cutoff. Lean takes Qe = 0 directly. In the adapted basis of the whole two-dimensional space this is the geometric input.

```lean
theorem whole_plane {L : ℝ} (h : Bounds H m M) (hm : 0 < m) (hmM : m ≤ M)
    (hL : M ≤ L) (ha : 0 < α) (ha1 : α ≤ 1) (hu : ‖u‖ = 1) (he : ‖e‖ = 1)
    (hv : ‖v‖ = 1) (hvu : ⟪v, u⟫ = 0) (hz : Q u e = 0) :
    0 < T (J H u α) e v ∧ W (J H u α) e v ^ 2 ≤ L * T (J H u α) e v
```

### `clipped_skew_trace`

**Section 2.2, application of Lemma 2 before equation (3).** W(J)² ≤ LT(J) for a clipped sample with M/m ≤ K∗. Lean uses the formula J = αQH and the adapted frame. It allows α = 1 and L = M. No trace or skew inequalities are assumed.

```lean
theorem clipped_skew_trace {L : ℝ} (h : Bounds H m M) (hm : 0 < m)
    (hmM : m ≤ M) (hL : M ≤ L) (hk : M / m ≤ K) (ha : 0 < α) (ha1 : α ≤ 1)
    (hu : ‖u‖ = 1) (he : ‖e‖ = 1) (hv : ‖v‖ = 1) (hvu : ⟪v, u⟫ = 0) :
    W (J H u α) e v ^ 2 ≤ L * T (J H u α) e v
```

### `unclipped_skew_trace`

**Section 2.2, unclipped case before equation (3).** For J = H the skew vanishes and W² ≤ LT. Lean allows arbitrary e and v, m ≥ 0 and L ≥ 0. Zero skew follows from symmetry inside the proof.

```lean
theorem unclipped_skew_trace {L : ℝ} (h : Bounds H m M) (hm : 0 ≤ m) (hL : 0 ≤ L)
    (e v : E) : W H e v ^ 2 ≤ L * T H e v
```

### `weighted_skew_trace`

**Section 2.2, equation (3).** (∑pᵢWᵢ)² ≤ L∑pᵢTᵢ. This is the convexity step for a fixed oriented plane. Lean allows zero weights. Each sample inequality is an input. Passing from the sums to DG and the almost-everywhere qualification are separate.

```lean
theorem weighted_skew_trace {ι : Type*} [Fintype ι] {L : ℝ} (p w t : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hw : ∀ i, w i ^ 2 ≤ L * t i) :
    (∑ i, p i * w i)^2 ≤ L * ∑ i, p i * t i
```

## Frame changes and infinitesimal area

[Clipping.Tangent](Clipping/Tangent.lean)

The frame identities use a real linear map A. For the area derivative, only its values on two tangent vectors at the given time matter. The symbol A in that lemma stands for the local Jacobian.

```lean
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def gram (e v : E) : ℝ := ⟪e, e⟫ * ⟪v, v⟫ - ⟪e, v⟫ ^ 2
```

### `rotate_plane`

**Section 2.1, basis independence before Lemma 2.** T and W are unchanged by rotating the oriented frame. Here (c,s) is any real unit pair. Lean uses a linear map and proves both identities even for a non-orthonormal input pair.

```lean
theorem rotate_plane (A : E →ₗ[ℝ] E) (e v : E) {c s : ℝ} (h : c^2 + s^2 = 1) :
    T A (c • e + s • v) (c • v - s • e) = T A e v ∧
    W A (c • e + s • v) (c • v - s • e) = W A e v
```

### `reflect_plane`

**Section 2.1, basis independence before Lemma 2.** Reversing the second basis vector preserves T and negates W, hence preserves W². No orthonormality is needed.

```lean
theorem reflect_plane (A : E →ₗ[ℝ] E) (e v : E) :
    T A e (-v) = T A e v ∧ W A e (-v) = -W A e v
```

### `tangent_area`

**Section 2.2, tangent Gram determinant in the proof of Theorem 1(1).** The local area rate is −T under tangent evolution by −A. Lean differentiates both the Gram determinant and its square root at an orthonormal instant, assuming the two tangent derivatives. Integrating over a disk is outside this statement.

```lean
theorem tangent_area {e v : ℝ → E} {t : ℝ} (A : E → E)
    (he : ‖e t‖ = 1) (hv : ‖v t‖ = 1) (ho : ⟪e t, v t⟫ = 0)
    (de : HasDerivAt e (-A (e t)) t) (dv : HasDerivAt v (-A (v t)) t) :
    HasDerivAt (fun r => gram (e r) (v r)) (-2 * T A (e t) (v t)) t ∧
    HasDerivAt (fun r => Real.sqrt (gram (e r) (v r))) (-T A (e t) (v t)) t
```

## Circulation and area

[Clipping.Area](Clipping/Area.lean)

The finite measure μ represents surface area counted with multiplicity. Its total mass in ℝ is `μ.real Set.univ`. The real functions w and t represent the oriented skew and trace. The time variable in the last two statements is independent of the space X.

```lean
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {w t : X → ℝ}
```

### `area_cauchy_schwarz`

**Section 2.2, circulation estimate between equations (3) and (4).** (∫W dA)² ≤ A∫W² dA. Lean uses any finite measure with W and W² integrable. Area zero is allowed.

```lean
theorem area_cauchy_schwarz (hw : Integrable w μ)
    (hw2 : Integrable (fun x => w x ^ 2) μ) :
    (∫ x, w x ∂μ)^2 ≤ μ.real Set.univ * ∫ x, w x ^ 2 ∂μ
```

### `circulation_bound`

**Section 2.2, circulation estimate between equations (3) and (4).** I² ≤ A∫W² dA ≤ −LAA′. The inputs explicitly specify the Stokes identity with a chosen orientation, the area, its derivative, integrability and W² ≤ LT almost everywhere for this surface measure.

```lean
theorem circulation_bound {I A A' L : ℝ} (hw : Integrable w μ)
    (hw2 : Integrable (fun x => w x ^ 2) μ) (ht : Integrable t μ)
    (hlocal : ∀ᵐ x ∂μ, w x ^ 2 ≤ L * t x)
    (hI : I = ∫ x, w x ∂μ) (hA : A = μ.real Set.univ) (hd : A' = -∫ x, t x ∂μ) :
    I^2 ≤ A * (∫ x, w x ^ 2 ∂μ) ∧ A * (∫ x, w x ^ 2 ∂μ) ≤ -L * A * A'
```

### `filling_bound`

**Section 2.2, generalization of the circulation estimate.** For a surface of area B > 0, the bound T ≥ m + W²/C almost everywhere implies ∫T dA ≥ mB + I²/(CB). Lean takes I = ∫W dA and B = μ(univ), with C > 0 and any real margin m. Setting m = 0 and C = L recovers the positive-area case of the paper’s estimate.

```lean
theorem filling_bound {m C : ℝ} (hC : 0 < C) (hB : 0 < μ.real Set.univ)
    (hw : Integrable w μ) (hw2 : Integrable (fun x => w x ^ 2) μ) (ht : Integrable t μ)
    (hlocal : ∀ᵐ x ∂μ, m + w x ^ 2 / C ≤ t x) :
    m * μ.real Set.univ + (∫ x, w x ∂μ)^2 / (C * μ.real Set.univ) ≤ ∫ x, t x ∂μ
```

### `time_bound`

**Section 2.2, equation (4).** The integral of I(τ)² from 0 to S is at most (L/2)A(0)². Lean assumes the pointwise differential inequality, the derivative of A on [0,S], and interval integrability of both sides. S = 0 and L = 0 are allowed.

```lean
theorem time_bound {I A A' : ℝ → ℝ} {S L : ℝ} (hS : 0 ≤ S) (hL : 0 ≤ L)
    (hd : ∀ x ∈ Set.Icc 0 S, HasDerivAt A (A' x) x)
    (hi : IntervalIntegrable (fun x => I x ^ 2) volume 0 S)
    (ha : IntervalIntegrable (fun x => -L * A x * A' x) volume 0 S)
    (hb : ∀ x ∈ Set.Icc 0 S, I x ^ 2 ≤ -L * A x * A' x) :
    (∫ x in (0 : ℝ)..S, I x ^ 2) ≤ L / 2 * A 0 ^ 2
```

### `circulation_zero`

**Section 2.2, conclusion of Theorem 1(1) after equation (4).** SI² ≤ LA(0)²/2 for all S > 0 forces I = 0. Lean allows any fixed real upper bound B. It starts after the smoothing limit.

```lean
theorem circulation_zero {I B : ℝ} (h : ∀ S : ℝ, 0 < S → S * I^2 ≤ B) : I = 0
```

## Seed Hessian and budget

[Clipping.Spectrum](Clipping/Spectrum.lean)

The matrix indices are 0,1,2. The functions `botEig` and `topEig` take the minimum and maximum of Mathlib’s three real Hermitian eigenvalues. The paper uses their ratio on positive definite matrices. `cap` is the upper bound on η, distinct from the clipping radius 1/2.

```lean
def a : ℝ := Real.sqrt (2 + 2 * Real.sqrt 2)
def D : ℝ := a^2 + 1
def cap : ℝ := 1 / 10^10
def etaFor (B : ℝ) : ℝ := min cap ((B - K) / 16)
def H (η : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![a^2 - 1, η, 2 * a; η, 1 - η^2, 0; 2 * a, 0, a^2 + 3]
def eig (η : ℝ) : Fin 3 → ℝ := (hermitian_H η).eigenvalues
def topEig (η : ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty (eig η)
def botEig (η : ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty (eig η)
def kappa (η : ℝ) : ℝ := topEig η / botEig η
```

### `a_sq`

**Section 3.1, definition of the seed.** a² = 2+2√2 by the specified positive square root. No hypotheses.

```lean
theorem a_sq : a^2 = 2 + 2 * Real.sqrt 2
```

### `hermitian_H`

**Section 3.1, definition of the seed.** The displayed real matrix Hη is symmetric. Lean proves the Hermitian predicate for every real η.

```lean
theorem hermitian_H (η : ℝ) : (H η).IsHermitian
```

### `charpoly_eval`

**Section 3.1, spectral estimates leading to equation (5).** The first/third block has characteristic polynomial (z−1)(z−K∗). The helper expands the full determinant at every real z and η, including the shear correction −η²(z−a²−3).

```lean
theorem charpoly_eval (η z : ℝ) :
    (H η).charpoly.eval z =
      (z - 1) * (z - K) * (z - 1 + η^2) - η^2 * (z - (a^2 + 3))
```

### `charpoly_zero`

**Section 3.1, spectral estimates leading to equation (5).** At η = 0 the characteristic polynomial is (X−1)²(X−K∗), the factorization tested in `code/threshold.py`. Lean proves polynomial equality.

```lean
theorem charpoly_zero : (H 0).charpoly = (X - C 1)^2 * (X - C K)
```

### `eigenvalues_zero`

**Section 3.1, spectral estimates leading to equation (5).** The eigenvalues of H₀ are 1, 1, K∗. The multiset counts both copies of 1 and uses Mathlib’s Hermitian eigenvalues.

```lean
theorem eigenvalues_zero :
    Multiset.map (eig 0) Finset.univ.val = {1, 1, K}
```

### `spectral_product`

**Section 3.1, spectral estimates leading to equation (5).** Auxiliary form of the spectral theorem. Evaluating the monic polynomial at z gives the product of z minus the three real eigenvalues of Hη. No ordering is assumed.

```lean
theorem spectral_product (η z : ℝ) :
    (H η).charpoly.eval z = (z - eig η 0) * (z - eig η 1) * (z - eig η 2)
```

### `extreme_inner`

**Section 3.1, spectral estimates leading to equation (5).** For η > 0 the largest eigenvalue is at least K∗ and the smallest at most 1−η². Lean proves both inequalities strictly by signs of the characteristic polynomial, even outside the positive-definite region.

```lean
theorem extreme_inner {η : ℝ} (hη : 0 < η) :
    K < topEig η ∧ botEig η < 1 - η^2
```

### `eigenvalue_bounds`

**Section 3.1, spectral estimates leading to equation (5).** The perturbation confines each eigenvalue to [1−η−η², K∗+η+η²]. This direct root bound holds for every η ≥ 0.

```lean
theorem eigenvalue_bounds {η : ℝ} (hη : 0 ≤ η) (i : Fin 3) :
    1 - η - η^2 ≤ eig η i ∧ eig η i ≤ K + η + η^2
```

### `extreme_outer`

**Section 3.1, spectral estimates leading to equation (5).** λmin ≥ 1−η−η² and λmax ≤ K∗+η+η². These follow from the preceding bounds for η ≥ 0.

```lean
theorem extreme_outer {η : ℝ} (hη : 0 ≤ η) :
    1 - η - η^2 ≤ botEig η ∧ topEig η ≤ K + η + η^2
```

### `positive_H`

**Section 3.1, spectral estimates leading to equation (5).** Hη is positive definite for sufficiently small nonnegative η. The explicit sufficient condition is 1−η−η² > 0.

```lean
theorem positive_H {η : ℝ} (hη : 0 ≤ η) (hd : 0 < 1 - η - η^2) : (H η).PosDef
```

### `kappa_bounds`

**Section 3.1, equation (5).** K∗ < κ(Hη) ≤ (K∗+η+η²)/(1−η−η²). The precise range proved is η > 0 and 1−η−η² > 0. The subsequent gap estimate quantifies the approach to K∗.

```lean
theorem kappa_bounds {η : ℝ} (hη : 0 < η) (hd : 0 < 1 - η - η^2) :
    K < kappa η ∧ kappa η ≤ (K + η + η^2) / (1 - η - η^2)
```

### `budget_margin`

**Section 3.1, equation (5), and Section 3.3, proof of Proposition 3.** The upper bound has positive denominator and (K∗+1)(1+η) < 12(1−η−η²). This intermediate inequality holds for every 0 < η ≤ 10⁻¹⁰.

```lean
theorem budget_margin {η : ℝ} (hη : 0 < η) (hc : η ≤ cap) :
    0 < 1 - η - η^2 ∧ (K + 1) * (1 + η) < 12 * (1 - η - η^2)
```

### `kappa_gap`

**Section 3.1, equation (5), and Section 3.3, proof of Proposition 3.** κ(Hη)−K∗ < 12η for all 0 < η ≤ 10⁻¹⁰. The ratio uses the actual eigenvalues.

```lean
theorem kappa_gap {η : ℝ} (hη : 0 < η) (hc : η ≤ cap) : kappa η - K < 12 * η
```

### `condition_budget`

**Section 3.3, Proposition 3, condition-number bound.** For B > K∗ choose η = min(10⁻¹⁰,(B−K∗)/16). Lean proves 0 < η ≤ 10⁻¹⁰, positive definiteness and K∗ < κ(Hη) < B. No further smallness hypothesis remains.

```lean
theorem condition_budget {B : ℝ} (hB : K < B) :
    0 < etaFor B ∧ etaFor B ≤ cap ∧ (H (etaFor B)).PosDef ∧
    K < kappa (etaFor B) ∧ kappa (etaFor B) < B
```

## Radial coefficients and error margins

[Clipping.Margins](Clipping/Margins.lean)

Here x,y are the horizontal components of a unit direction where indicated. The variables dP,dQ represent derivatives with respect to ℓ = log s. The capital Q in the sign lemmas is the angular drift. The name `err j η` denotes Eⱼ. For the sign results η ≤ cap suffices because the assumed absolute error inequalities already require their right sides to be nonnegative.

```lean
def omega : ℝ := a^2 / (2 * D)
def cubic (x y : ℝ) : ℝ := -(D * x^4 + (2 * a^4 + 3 * a^2) * x^2 * y^2 - y^4) / 2
def damping (x y : ℝ) : ℝ := a^2 / 4 * (1 + 4 * D * x^2 * y^2)
def cLo : ℝ := a^2 / 4
def cHi : ℝ := a^2 * (1 + D) / 4
def err (j : ℕ) (η : ℝ) : ℝ := 3 * 48^j * η / (1 - 48 * η)
def radialPoly (x y r : ℝ) : ℝ :=
  let z := 2 * a * Real.sqrt D * x * r + (D^2 * x^2 + y^2) * r^2
  (-(a * x / Real.sqrt D + r * ((a^2 - 1) * x^2 + y^2))) *
    (1 - z / 2 + 3 * z^2 / 8 - 5 * z^3 / 16)
variable {η : ℝ}
```

### `omega_eq`

**Section 3.1, equation (6).** a²/(2D) = √2−1. No hypotheses.

```lean
theorem omega_eq : omega = Real.sqrt 2 - 1
```

### `radial_coefficients`

**Section 3.2, cubic expansion before equation (7).** The coefficient of r³ is −[Dx⁴+(2a⁴+3a²)x²y²−y⁴]/2. Lean also gives the linear coefficient x²−y². The statement concerns the explicit polynomial obtained from the displayed binomial truncation and holds for all x,y. The analytic Taylor remainder is separate.

```lean
theorem radial_coefficients (x y : ℝ) :
    ∃ c₂ c₄ c₅ c₆ c₇ : ℝ, ∀ r : ℝ, radialPoly x y r =
      -(a * x / Real.sqrt D) + (x^2 - y^2) * r + c₂ * r^2 + cubic x y * r^3 +
        c₄ * r^4 + c₅ * r^5 + c₆ * r^6 + c₇ * r^7
```

### `cubic_average`

**Section 3.2, equation (7).** Averaging the two quarter-turn quartics yields −C(p), with C(p) = a²(1+4Dx²y²)/4. Lean assumes x²+y² = 1.

```lean
theorem cubic_average {x y : ℝ} (h : x^2 + y^2 = 1) :
    (cubic x y + cubic (-y) x) / 2 = -damping x y
```

### `damping_bounds`

**Section 3.2, radial bounds after equation (8).** a²/4 ≤ C(p) ≤ a²(1+D)/4 on the unit circle. The lower bound is positive by the value of a².

```lean
theorem damping_bounds {x y : ℝ} (h : x^2 + y^2 = 1) :
    cLo ≤ damping x y ∧ damping x y ≤ cHi
```

### `limiting_margins`

**Section 3.2, radial bounds after equation (8).** The inner limiting lower bound is 17/50−3√2/25 and the outer limiting upper bound is −√2/2. Lean records the outer margin with its sign reversed. Both margins exceed 5E₄ by `sign_margins`.

```lean
theorem limiting_margins :
    1 / 2 - cHi / 25 = 17 / 50 - 3 * Real.sqrt 2 / 25 ∧
    cLo - 1 / 2 = Real.sqrt 2 / 2
```

### `complex_radius`

**Section 3.3, complex norm estimates in the proof of Proposition 3.** K∗+1/48+(1/48)² < 11, δ = 11·(1/48)·(6/5) = 11/40, 2δ+δ² < 1 and (1+δ)/√(1−2δ−δ²) < 3. Exact real inequalities without hypotheses.

```lean
theorem complex_radius :
    K + 1 / 48 + (1 / 48 : ℝ)^2 < 11 ∧
    (11 : ℝ) * (1 / 48) * (6 / 5) = 11 / 40 ∧
    (2 : ℝ) * (11 / 40) + (11 / 40)^2 < 1 ∧
    (1 + 11 / 40) / Real.sqrt (1 - 2 * (11 / 40) - (11 / 40)^2) < 3
```

### `error_at_cap`

**Section 3.3, Taylor tails in the proof of Proposition 3.** Lean evaluates 5E₄, 5E₃, 10E₄ and 10E₃ exactly at η = 10⁻¹⁰. Each denominator is 624999997. This is a specialization of the displayed formula.

```lean
theorem error_at_cap :
    5 * err 4 cap = 4976640 / 624999997 ∧ 5 * err 3 cap = 103680 / 624999997 ∧
    10 * err 4 cap = 9953280 / 624999997 ∧ 10 * err 3 cap = 207360 / 624999997
```

### `taylor_tail`

**Section 3.3, Taylor tails in the proof of Proposition 3.** A tail beginning at degree j with coefficient bounds 3·48ⁿ gives a normalized error at most Eⱼ. For 0 ≤ η ≤ 10⁻¹⁰ Lean sums the shifted complex series with powers ηⁿ⁺¹. It assumes the coefficient bounds. For η > 0 the shift corresponds to dividing by η^(j−1) for j = 4 or 3.

```lean
theorem taylor_tail (j : ℕ) (hη : 0 ≤ η) (hc : η ≤ cap) (b : ℕ → ℂ)
    (hb : ∀ n : ℕ, ‖b (j + n)‖ ≤ 3 * 48^(j + n)) :
    Summable (fun n : ℕ => b (j + n) * (η : ℂ)^(n + 1)) ∧
    ‖∑' n : ℕ, b (j + n) * (η : ℂ)^(n + 1)‖ ≤ err j η
```

### `error_bounds`

**Section 3.3, Taylor tails in the proof of Proposition 3.** 5E₄ < 0.008, 5E₃ < 0.00017, 10E₄ < 0.016 and 10E₃ < 0.00034. The rational upper bounds hold for every η ≤ 10⁻¹⁰. Using Eⱼ as an absolute error bound in the paper also requires η ≥ 0.

```lean
theorem error_bounds (hc : η ≤ cap) :
    5 * err 4 η < 0.008 ∧ 5 * err 3 η < 0.00017 ∧
    10 * err 4 η < 0.016 ∧ 10 * err 3 η < 0.00034
```

### `sign_margins`

**Section 3.2, equation (8), and Section 3.3, proof of Proposition 3.** Both limiting radial margins exceed 5E₄, ω−5E₃ > 0.4, cHi−1/2+5E₄ < 8, −a²/50+10E₄ < −0.08 and 8·10E₃ < 0.08·0.4. The one-sided algebraic bounds only require η ≤ 10⁻¹⁰.

```lean
theorem sign_margins (hc : η ≤ cap) :
    5 * err 4 η < 1 / 2 - cHi / 25 ∧ 5 * err 4 η < cLo - 1 / 2 ∧
    0.4 < omega - 5 * err 3 η ∧ cHi - 1 / 2 + 5 * err 4 η < 8 ∧
    -a^2 / 50 + 10 * err 4 η < -0.08 ∧
    8 * (10 * err 3 η) < 0.08 * 0.4
```

### `vertical_margins`

**Section 3.3, vertical contraction in the proof of Proposition 3.** a²−(44·11+2)η > 0 and 1−11η > 1/2. Both hold throughout η ≤ 10⁻¹⁰.

```lean
theorem vertical_margins (hc : η ≤ cap) :
    0 < a^2 - (44 * 11 + 2) * η ∧ 1 / 2 < 1 - 11 * η
```

### `product_error`

**Section 3.3, logarithmic derivative estimates in the proof of Proposition 3.** An error b and its log-radius derivative d satisfy |b| ≤ 5E and |d| ≤ 10E when |sb| ≤ E and |(sb)′| ≤ 5E. Lean takes (sb)′ = b+d in scalar form and uses only s ≥ 1/5.

```lean
theorem product_error {b d s E : ℝ} (hs : 1 / 5 ≤ s) (he : |s * b| ≤ E)
    (hd : |b + d| ≤ 5 * E) : |b| ≤ 5 * E ∧ |d| ≤ 10 * E
```

### `radial_signs`

**Section 3.2, equation (8), and Section 3.3, proof of Proposition 3.** P > 0 at s = 1/5, P < 0 at s = 1 and |P| < 8 on the interval. Unit direction, interval and cap bounds are explicit. The input |P−P₀| ≤ 5E₄ is required.

```lean
theorem radial_signs {x y s P : ℝ} (hc : η ≤ cap) (hu : x^2 + y^2 = 1)
    (hs : 1 / 5 ≤ s) (hs' : s ≤ 1) (hp : |P - (1 / 2 - damping x y * s^2)| ≤ 5 * err 4 η) :
    (s = 1 / 5 → 0 < P) ∧ (s = 1 → P < 0) ∧ |P| < 8
```

### `contraction_sign`

**Section 3.3, radial contraction in the proof of Proposition 3.** Q > 0.4, ∂ℓP ≤ −a²/50+10E₄ < −0.08, |∂ℓQ| < 0.00034 and (∂ℓP)Q−P∂ℓQ < 0. Lean treats P,Q,dP,dQ as real numbers satisfying the four error bounds in the proof of Proposition 3 at a unit direction and 1/5 ≤ s ≤ 1. This proves the sign implication without constructing the return map.

```lean
theorem contraction_sign {x y s P Q dP dQ : ℝ} (hc : η ≤ cap) (hu : x^2 + y^2 = 1)
    (hs : 1 / 5 ≤ s) (hs' : s ≤ 1) (hp : |P - (1 / 2 - damping x y * s^2)| ≤ 5 * err 4 η)
    (hq : |Q - omega| ≤ 5 * err 3 η) (hdp : |dP + 2 * damping x y * s^2| ≤ 10 * err 4 η)
    (hdq : |dQ| ≤ 10 * err 3 η) :
    0.4 < Q ∧ dP ≤ -a^2 / 50 + 10 * err 4 η ∧ dP < -0.08 ∧
    |dQ| < 0.00034 ∧ dP * Q - P * dQ < 0
```

## Real and complex operator bounds

[Clipping.Operator](Clipping/Operator.lean)

All matrix norms in this section and the vertical bounds are Euclidean operator norms. The field 𝕜 is real or complex in the sense of Mathlib’s `RCLike`. The extension is the same polynomial matrix with the real constant term embedded in 𝕜. A vector’s `ofLp` gives its coordinate function, and `⬝ᵥ` multiplies coordinates without conjugation.

```lean
variable {𝕜 : Type*} [RCLike 𝕜]
def shear (𝕜 : Type*) [RCLike 𝕜] : Matrix (Fin 3) (Fin 3) 𝕜 :=
  !![0, 1, 0; 1, 0, 0; 0, 0, 0]
def extensionH (z : 𝕜) : Matrix (Fin 3) (Fin 3) 𝕜 :=
  (H 0).map (algebraMap ℝ 𝕜) + z • shear 𝕜 - diagonal ![0, z^2, 0]
abbrev V (𝕜 : Type*) [RCLike 𝕜] := EuclideanSpace 𝕜 (Fin 3)
def gradient (z : 𝕜) (u x : V 𝕜) : V 𝕜 := u + toLp 2 (extensionH z *ᵥ x.ofLp)
```

### `real_extension`

**Section 3.1, seed matrix, and Section 3.3, proof of Proposition 3.** The polynomial extension of Hη restricts to the displayed real matrix at every real η. Auxiliary consistency identity.

```lean
theorem real_extension (η : ℝ) : extensionH η = H η
```

### `perturbation_norm`

**Section 3.1, spectral estimates leading to equation (5).** ‖Hη−H₀‖op ≤ η+η² for η ≥ 0. Lean uses ‖z‖+‖z‖² for a real or complex parameter z, and embeds H₀ in the same scalar field.

```lean
theorem perturbation_norm (z : 𝕜) :
    ‖extensionH z - (H 0).map (algebraMap ℝ 𝕜)‖ ≤ ‖z‖ + ‖z‖^2
```

### `base_norm`

**Section 3.1, seed matrix, and Section 3.3, proof of Proposition 3.** The bound ‖H₀‖op ≤ K∗ used in the operator estimate. Lean proves the needed upper bound after scalar extension, using the explicit characteristic polynomial.

```lean
theorem base_norm (𝕜 : Type*) [RCLike 𝕜] : ‖(H 0).map (algebraMap ℝ 𝕜)‖ ≤ K
```

### `operator_bound`

**Section 3.3, complex norm estimates in the proof of Proposition 3.** ‖Hη‖op < 11 when |η| ≤ 1/48. The result holds over real and complex scalars with the Euclidean operator norm.

```lean
theorem operator_bound (z : 𝕜) (hz : ‖z‖ ≤ 1 / 48) : ‖extensionH z‖ < 11
```

### `gradient_deviation`

**Section 3.3, complex norm estimates in the proof of Proposition 3.** In the seed frame, ‖g−u‖ ≤ 11‖x‖ for g = u+Hηx. Lean allows arbitrary vectors u,x and ‖η‖ ≤ 1/48.

```lean
theorem gradient_deviation {z : 𝕜} (hz : ‖z‖ ≤ 1 / 48) (u x : V 𝕜) :
    ‖gradient z u x - u‖ ≤ 11 * ‖x‖
```

### `complex_deviation`

**Section 3.3, complex norm estimates in the proof of Proposition 3.** The complex gradient differs from its value at zero by at most 11/40. The hypothesis ‖x‖ ≤ |η|·6/5 is the bound for x = ηsp and covers additional vectors.

```lean
theorem complex_deviation {z : ℂ} (hz : ‖z‖ ≤ 1 / 48) (u x : V ℂ)
    (hx : ‖x‖ ≤ ‖z‖ * (6 / 5)) : ‖gradient z u x - u‖ ≤ 11 / 40
```

### `bilinear_bound`

**Section 3.3, complex norm estimates in the proof of Proposition 3.** The estimate |xᵀy| ≤ ‖x‖‖y‖ for complex vectors bounds the bilinear expansion of gᵀg−1. The transpose in the statement has no conjugation.

```lean
theorem bilinear_bound (x y : V ℂ) : ‖x.ofLp ⬝ᵥ y.ofLp‖ ≤ ‖x‖ * ‖y‖
```

### `complex_normalization`

**Section 3.3, complex norm estimates in the proof of Proposition 3.** |gᵀg−1| ≤ 2δ+δ² and ‖g‖/|√(gᵀg)| ≤ (1+δ)/√(1−2δ−δ²) < 3. Lean takes δ = 11/40, ‖u‖ = 1, uᵀu = 1 and ‖g−u‖ ≤ δ. Any r with r² = gᵀg works, so no holomorphic branch is needed for this norm bound.

```lean
theorem complex_normalization {u g : V ℂ} (hu : ‖u‖ = 1) (hu' : u.ofLp ⬝ᵥ u.ofLp = 1)
    (hg : ‖g - u‖ ≤ 11 / 40) {r : ℂ} (hr : r^2 = g.ofLp ⬝ᵥ g.ofLp) :
    ‖g.ofLp ⬝ᵥ g.ofLp - 1‖ ≤ 2 * (11 / 40) + (11 / 40)^2 ∧
    0 < ‖r‖ ∧ ‖g‖ / ‖r‖ ≤ (1 + 11 / 40) / Real.sqrt (1 - 2 * (11 / 40) - (11 / 40)^2) ∧
    ‖g‖ / ‖r‖ < 3
```

## Eight equally weighted frames

[Clipping.Frames](Clipping/Frames.lean)

The rotation R and reflection S act on columns. The average uses every pair (j,k) once. A transpose denotes the real matrix transpose. The core equalities concern the seed Hessian, its conjugates, and the matrices obtained from the clipping derivative formula.

```lean
abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
def seed : V ℝ := toLp 2 ![a / Real.sqrt D, 0, 1 / Real.sqrt D]
def R : Mat := !![0, -1, 0; 1, 0, 0; 0, 0, 1]
def S : Mat := diagonal ![1, 1, -1]
def U (j : Fin 4) (k : Fin 2) : Mat :=
  let c := ![1, 0, -1, 0] j
  let s := ![0, 1, 0, -1] j
  let d := ![1, -1] k
  !![c, -s, 0; s, c, 0; 0, 0, d]
def meanConj (M : Mat) : Mat :=
  (1 / 8 : ℝ) • ∑ j, ∑ k, U j k * M * (U j k)ᵀ
def seedJ (η : ℝ) : Mat := (1 - vecMulVec seed.ofLp seed.ofLp) * H η
```

### `unit_seed`

**Section 3.1, definition of the seed.** The seed u has unit norm. Lean also proves 1/√D = √2−1, the scalar identity from `code/threshold.py`. Both results use the specified a.

```lean
theorem unit_seed : ‖seed‖ = 1 ∧ 1 / Real.sqrt D = Real.sqrt 2 - 1
```

### `frame_power`

**Section 3.1, eight orthogonal symmetries.** The eight explicit signed coordinate permutations are RʲSᵏ for 0 ≤ j < 4 and 0 ≤ k < 2. Finite index types enforce these ranges.

```lean
theorem frame_power (j : Fin 4) (k : Fin 2) : U j k = R^j.val * S^k.val
```

### `frame_orthogonal`

**Section 3.1, eight orthogonal symmetries.** UᵀU = I for each frame. This auxiliary identity justifies using a transpose as the inverse.

```lean
theorem frame_orthogonal (j : Fin 4) (k : Fin 2) : (U j k)ᵀ * U j k = 1
```

### `frame_spectrum`

**Section 3.1, eight orthogonal symmetries.** Each conjugate UHηUᵀ has the characteristic polynomial of Hη, so the spectrum computed for the seed applies to all eight Hessians. Valid for all real η.

```lean
theorem frame_spectrum (η : ℝ) (j : Fin 4) (k : Fin 2) :
    (U j k * H η * (U j k)ᵀ).charpoly = (H η).charpoly
```

### `cancellation`

**Section 3.1, eight orthogonal symmetries.** The eight gradients at zero sum to zero. The statement uses Uu directly, with the linear coefficient of each quadratic substituted.

```lean
theorem cancellation : (∑ j, ∑ k, U j k *ᵥ seed.ofLp) = 0
```

### `mean_formula`

**Section 3.1, matrix calculation leading to equation (6).** Averaging the eight conjugates of M gives equal horizontal diagonal entries, opposite horizontal off-diagonals and a decoupled third coordinate. This helper gives the entries for any real 3×3 matrix.

```lean
theorem mean_formula (M : Mat) :
    meanConj M =
      !![(M 0 0 + M 1 1) / 2, (M 0 1 - M 1 0) / 2, 0;
         (M 1 0 - M 0 1) / 2, (M 0 0 + M 1 1) / 2, 0;
         0, 0, M 2 2]
```

### `mean_hessian`

**Section 3.1, eight quadratics, and Section 3.4, mean Hessian in equation (9).** The mean Hessian is diag((a²−η²)/2,(a²−η²)/2,a²+3), as evaluated in `code/threshold.py`. The paper denotes it by H̄. No bound on η is needed.

```lean
theorem mean_hessian (η : ℝ) :
    meanConj (H η) = diagonal ![(a^2 - η^2) / 2, (a^2 - η^2) / 2, a^2 + 3]
```

### `seed_jacobian`

**Section 3.1, matrix calculation leading to equation (6).** The planar block of (I−uuᵀ)Hη is [[−1,η/D],[η,1−η²]]. Lean evaluates the full matrix, including its vertical entry a², for every η.

```lean
theorem seed_jacobian (η : ℝ) :
    seedJ η = !![-1, η / D, -a; η, 1 - η^2, 0; a, -a * η / D, a^2]
```

### `linearization`

**Section 3.1, equation (6), and Section 3.3, vertical variation in Proposition 3.** The descent average has planar block [[η²/2,ωη],[−ωη,η²/2]]. Lean also computes the vertical entry −a² used in the contraction estimate. The statement computes the negative mean of the conjugate matrices. Identifying that matrix with the derivative of the normalized gradient field uses the paper’s differentiation formula.

```lean
theorem linearization (η : ℝ) :
    -meanConj (seedJ η) =
      !![η^2 / 2, omega * η, 0; -omega * η, η^2 / 2, 0; 0, 0, -a^2]
```

## Real gradients and vertical contraction

[Clipping.Vertical](Clipping/Vertical.lean)

The normalization is Mathlib’s `NormedSpace.normalize`, which multiplies g by ‖g‖⁻¹. The inequalities establish that ‖g‖ exceeds 1/2 before the normalized direction is used. The vertical axis has index 2.

```lean
def proj (v : V ℝ) : Mat := vecMulVec v.ofLp v.ofLp
def vertical (η : ℝ) (v : V ℝ) : ℝ := ((1 - proj v) * H η) 2 2
```

### `outer_norm`

**Section 3.3, vertical contraction in the proof of Proposition 3.** ‖uvᵀ‖op ≤ ‖u‖‖v‖ is an auxiliary inequality for the difference of the two projections. No unit-length assumptions.

```lean
theorem outer_norm (u v : V ℝ) : ‖vecMulVec u.ofLp v.ofLp‖ ≤ ‖u‖ * ‖v‖
```

### `proj_distance`

**Section 3.3, vertical contraction in the proof of Proposition 3.** For unit vectors u,v, ‖vvᵀ−uuᵀ‖op ≤ 2‖v−u‖. This is the intermediate inequality yielding 44η.

```lean
theorem proj_distance {u v : V ℝ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖proj v - proj u‖ ≤ 2 * ‖v - u‖
```

### `normalize_distance`

**Section 3.3, vertical contraction in the proof of Proposition 3.** For unit u and nonzero g, ‖g/‖g‖−u‖ ≤ 2‖g−u‖. This intermediate bound yields 22η.

```lean
theorem normalize_distance {u g : V ℝ} (hu : ‖u‖ = 1) (hg : g ≠ 0) :
    ‖normalize g - u‖ ≤ 2 * ‖g - u‖
```

### `real_normalization`

**Section 3.3, vertical contraction in the proof of Proposition 3.** ‖g−u‖ ≤ 11η, ‖g‖ > 1/2, ‖v−u‖ ≤ 22η and ‖vvᵀ−uuᵀ‖op ≤ 44η. Here g is the actual seed gradient and v its normalization. Lean covers the entire ball ‖x‖ ≤ η for 0 ≤ η ≤ 10⁻¹⁰.

```lean
theorem real_normalization {η : ℝ} (hη : 0 ≤ η) (hc : η ≤ cap)
    (x : V ℝ) (hx : ‖x‖ ≤ η) :
    let g := gradient η seed x
    let v := normalize g
    ‖g - seed‖ ≤ 11 * η ∧ 1 / 2 < ‖g‖ ∧ ‖v - seed‖ ≤ 22 * η ∧
    ‖proj v - proj seed‖ ≤ 44 * η
```

### `vertical_contraction`

**Section 3.3, vertical contraction in the proof of Proposition 3.** The third diagonal entry of (I−vvᵀ)Hη is at least a²−(44·11+2)η > 0. Its negative divided by ‖g‖ is strictly negative. The result covers the same closed ball and parameter interval as `real_normalization`.

```lean
theorem vertical_contraction {η : ℝ} (hη : 0 ≤ η) (hc : η ≤ cap)
    (x : V ℝ) (hx : ‖x‖ ≤ η) :
    let g := gradient η seed x
    let v := normalize g
    0 < a^2 - (44 * 11 + 2) * η ∧ a^2 - (44 * 11 + 2) * η ≤ vertical η v ∧
    -vertical η v / ‖g‖ < 0
```

## Balancing the mean Hessian

[Clipping.Balance](Clipping/Balance.lean)

In Section 3.4, `A` denotes the original mean Hessian H̄, `l` denotes λ and `m,M` are m₀,M₀. The ratio uses the largest and smallest real eigenvalues of the symmetric matrix. The index type is nonempty for the ratio and the combined result.

```lean
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
def balance (A : Matrix ι ι ℝ) (l : ℝ) : Matrix ι ι ℝ :=
  (5 * l) • (1 : Matrix ι ι ℝ) - (4 : ℝ) • A
variable [Nonempty ι]
def spectralRatio (h : A.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty h.eigenvalues /
    Finset.univ.inf' Finset.univ_nonempty h.eigenvalues
```

### `balance_hermitian`

**Section 3.4, equation (9).** For real symmetric H̄ the balancing matrix B_bal = 5λI−4H̄ is symmetric. This holds for every λ.

```lean
theorem balance_hermitian (h : A.IsHermitian) (l : ℝ) : (balance A l).IsHermitian
```

### `balance_spectrum`

**Section 3.4, spectral calculation after equation (9).** The spectral values transform by z = 5λ−4t. Lean proves an equivalence of membership in the real spectra directly from invertibility. It needs no symmetry or sign assumptions for this identity.

```lean
theorem balance_spectrum (A : Matrix ι ι ℝ) (l z : ℝ) :
    z ∈ spectrum ℝ (balance A l) ↔ (5 * l - z) / 4 ∈ spectrum ℝ A
```

### `balance_margin`

**Section 3.4, equation (9).** From m₀ ≤ M₀, B > 1 and λ > 4(BM₀−m₀)/(5(B−1)), Lean derives 5λ−4M₀ > 0 and (5λ−4m₀)/(5λ−4M₀) < B. The scalar argument allows any real lower bound m₀.

```lean
theorem balance_margin {m M B l : ℝ} (hm : m ≤ M) (hB : 1 < B)
    (hl : 4 * (B * M - m) / (5 * (B - 1)) < l) :
    0 < 5 * l - 4 * M ∧ (5 * l - 4 * m) / (5 * l - 4 * M) < B
```

### `balance_mean`

**Section 3.4, proof of Theorem 1(3).** The ten equal weights give (8H̄+2B_bal)/10 = λI. Scalar multiplication by 1/10 expresses division of the matrix. Symmetry and eigenvalue bounds are unnecessary here.

```lean
theorem balance_mean (A : Matrix ι ι ℝ) (l : ℝ) :
    (1 / 10 : ℝ) • ((8 : ℝ) • A + (2 : ℝ) • balance A l) = l • (1 : Matrix ι ι ℝ)
```

### `balancing`

**Section 3.4, Theorem 1(3), equation (9).** B_bal is positive definite, its spectral condition number is strictly below B, and the ten-loss mean Hessian is λI. Lean accepts any nonempty finite dimension, any real symmetric H̄ with all eigenvalues in [m₀,M₀], and B > 1. If these bounds are loose, the fraction in `balance_margin` is an upper bound on the actual ratio. No positivity assumption on H̄ is needed.

```lean
theorem balancing (h : A.IsHermitian) {m M B l : ℝ} (hm : m ≤ M)
    (hb : ∀ i, m ≤ h.eigenvalues i ∧ h.eigenvalues i ≤ M)
    (hB : 1 < B) (hl : 4 * (B * M - m) / (5 * (B - 1)) < l) :
    (balance A l).PosDef ∧ spectralRatio (balance_hermitian h l) < B ∧
    (1 / 10 : ℝ) • ((8 : ℝ) • A + (2 : ℝ) • balance A l) = l • (1 : Matrix ι ι ℝ)
```

## Nonlinear equivariance

[Clipping.Equivariance](Clipping/Equivariance.lean)

The group acts by the matrices `U` from Section 3.1. The input `x` is a coordinate vector, and `length3` uses the Euclidean norm. `sampleGrad` is the explicit affine gradient of the quadratic indexed by its frame. The two specializations of `descent` are the original clipped descent field −G and the negative mean Fη of unit gradients.

```lean
abbrev Frame := Fin 4 × Fin 2
abbrev Coord := Fin 3 → ℝ
def frame (p : Frame) : Mat := U p.1 p.2
def length3 (x : Coord) : ℝ := ‖(toLp 2 x : V ℝ)‖
def sampleGrad (η : ℝ) (p : Frame) (x : Coord) : Coord :=
  frame p *ᵥ (seed.ofLp + H η *ᵥ ((frame p)ᵀ *ᵥ x))
def descent (φ : ℝ → ℝ) (η : ℝ) (x : Coord) : Coord :=
  (-1 / 8 : ℝ) • ∑ p : Frame, φ (length3 (sampleGrad η p x)) • sampleGrad η p x
def clippedField (c η : ℝ) := descent (fun r => c / max c r) η
def unitField (η : ℝ) := descent (fun r => r⁻¹) η
```

### `frame_mul`

**Section 3.1, eight symmetries.** The group law for U = RʲSᵏ adds rotation indices modulo four and reflection indices modulo two. This gives the permutation used to reindex the sum.

```lean
theorem frame_mul (p q : Frame) : frame (p + q) = frame p * frame q
```

### `frame_length`

**Section 3.1, orthogonal action.** Every frame preserves the Euclidean length of every vector in ℝ³. No normalization is required.

```lean
theorem frame_length (p : Frame) (x : Coord) : length3 (frame p *ᵥ x) = length3 x
```

### `sample_transform`

**Section 3.1, quadratic gradients.** For frames V and U, gᵥᵤ(Vx) = Vgᵤ(x). The formula uses the linear coefficient and Hessian of the displayed quadratic directly. Lean permits every real η and x ∈ ℝ³.

```lean
theorem sample_transform (η : ℝ) (p q : Frame) (x : Coord) :
    sampleGrad η (p + q) (frame p *ᵥ x) = frame p *ᵥ sampleGrad η q x
```

### `descent_equivariant`

**Section 3.1, reindexing before equation (6).** The negative average commutes with every symmetry when each gradient is multiplied by the same function of its Euclidean length. This generalizes the normalization in the paper. No regularity of that function is required.

```lean
theorem descent_equivariant (φ : ℝ → ℝ) (η : ℝ) (p : Frame) (x : Coord) :
    descent φ η (frame p *ᵥ x) = frame p *ᵥ descent φ η x
```

### `clipped_equivariant`

**Section 1.1, equation (1), and Section 3.1.** For the eight quadratics the clipped descent field −G satisfies (−G)(Vx) = V(−G)(x), including at the clipping seam. The paper takes c > 0. The algebraic identity also holds for all real c under Lean’s division convention.

```lean
theorem clipped_equivariant (c η : ℝ) (p : Frame) (x : Coord) :
    clippedField c η (frame p *ᵥ x) = frame p *ᵥ clippedField c η x
```

### `unit_equivariant`

**Section 3.1, symmetry before equation (6).** Fη(Vx) = VFη(x) for the negative mean of unit gradients. Lean extends normalization at zero by zero. On the strictly saturated domain the gradients are nonzero.

```lean
theorem unit_equivariant (η : ℝ) (p : Frame) (x : Coord) :
    unitField η (frame p *ᵥ x) = frame p *ᵥ unitField η x
```

## Saturation and the return argument

[Clipping.Annulus](Clipping/Annulus.lean)

The field statements use the same coordinates and scaling function as `descent`. The final three statements isolate the fixed-point, quotient-rule and exponential estimates from the construction of the flow.

### `horizontal_field`

**Section 3.1, reflection symmetry.** When x₃ = 0, the third component of the field vanishes. This tangency statement holds for every radial scaling φ. Flow invariance would also use uniqueness of trajectories.

```lean
theorem horizontal_field (φ : ℝ → ℝ) (η : ℝ) (x : Coord) (hx : x 2 = 0) :
    descent φ η x 2 = 0
```

### `odd_field`

**Section 3.1, oddness on the horizontal plane.** The field is odd on the plane. Lean proves the identity on all of ℝ³ using the half-turn composed with the vertical reflection, which acts by −I.

```lean
theorem odd_field (φ : ℝ → ℝ) (η : ℝ) (x : Coord) :
    descent φ η (-x) = -descent φ η x
```

### `field_zero`

**Section 3.1, equilibrium at zero.** The field vanishes at the origin. This follows from oddness and holds for all radial scalings, including clipping and normalization.

```lean
theorem field_zero (φ : ℝ → ℝ) (η : ℝ) : descent φ η 0 = 0
```

### `all_saturated`

**Section 3.3, Proposition 3.** All eight gradient lengths exceed 1/2 on the annulus. Lean proves this for the entire ball ‖x‖ ≤ η when 0 ≤ η ≤ 10⁻¹⁰ by transporting the seed estimate through each orthogonal frame.

```lean
theorem all_saturated {η : ℝ} (hη : 0 ≤ η) (hc : η ≤ cap)
    (x : Coord) (hx : length3 x ≤ η) (p : Frame) :
    1 / 2 < length3 (sampleGrad η p x)
```

### `saturated_rescaling`

**Section 3.1, time scaling, and Section 3.3, Proposition 3.** Doubling the clipped descent field at c = 1/2 gives the negative mean of unit gradients. Lean proves the equality throughout the same closed ball and parameter range as `all_saturated`.

```lean
theorem saturated_rescaling {η : ℝ} (hη : 0 ≤ η) (hc : η ≤ cap)
    (x : Coord) (hx : length3 x ≤ η) :
    (2 : ℝ) • clippedField (1 / 2) η x = unitField η x
```

### `return_fixed_point`

**Section 3.3, proof of Proposition 3.** The continuous self-map of the scaled radius interval [1/5,1] has a fixed point. Lean proves the intermediate value argument for any such map, assuming continuity and the self-map property. The one-turn map itself is constructed in [Dynamics above the threshold](#dynamics-above-the-threshold) (`oneTurn`, `oneTurn_fixed`).

```lean
theorem return_fixed_point (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc (1 / 5) 1))
    (hm : Set.MapsTo f (Set.Icc (1 / 5) 1) (Set.Icc (1 / 5) 1)) :
    ∃ s ∈ Set.Icc (1 / 5 : ℝ) 1, f s = s
```

### `log_drift_derivative`

**Section 3.3, radial contraction in Proposition 3.** For η > 0 and Q > 0, a negative (∂ℓP)Q−P∂ℓQ gives ∂ℓ(ηP/Q) < 0. Lean assumes the two derivatives at the chosen point and the sign established under the hypotheses of `contraction_sign`.

```lean
theorem log_drift_derivative {η t dP dQ : ℝ} {P Q : ℝ → ℝ} (hη : 0 < η)
    (hp : HasDerivAt P dP t) (hq : HasDerivAt Q dQ t) (hpos : 0 < Q t)
    (hs : dP * Q t - P t * dQ < 0) :
    deriv (fun l => η * P l / Q l) t < 0
```

### `multiplier_range`

**Section 3.3, variational formula in Proposition 3.** The exponential of the integral of a continuous, strictly negative function on [0,2π] lies in (0,1). The intended integrand is ∂ℓ(ηP/Q) along a returning trajectory. This lemma does not identify the expression with the return-map derivative; that identification is proved separately in `hyperbolic_multiplier`.

```lean
theorem multiplier_range (d : ℝ → ℝ) (hc : ContinuousOn d (Set.Icc 0 (2 * Real.pi)))
    (hn : ∀ t ∈ Set.Icc 0 (2 * Real.pi), d t < 0) :
    Real.exp (∫ t in (0 : ℝ)..(2 * Real.pi), d t) ∈ Set.Ioo (0 : ℝ) 1
```

## The clipping rule and its derivative

[Clipping.Clip](Clipping/Clip.lean)

`clip c g` is the rule C_c(g) = cg/max(c,‖g‖) of equation (1), with C_c(0) = 0. `clipDeriv c g` is the derivative (c/‖g‖)(I − uuᵀ) with u = g/‖g‖ at a strictly clipped point, and Q is the projection of the plane module. Division by zero follows Lean’s convention, so some identities need no sign condition on c.

```lean
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {c : ℝ} {g : E}
def clip (c : ℝ) (g : E) : E := (c / max c ‖g‖) • g
def clipDeriv (c : ℝ) (g : E) : E →L[ℝ] E :=
  (c / ‖g‖) • (ContinuousLinearMap.id ℝ E - (innerSL ℝ (‖g‖⁻¹ • g)).smulRight (‖g‖⁻¹ • g))
```

### `clip_of_le`

**Section 1.1, equation (1).** C_c(g) = g when ‖g‖ ≤ c. Requires c > 0.

```lean
theorem clip_of_le (hc : 0 < c) (h : ‖g‖ ≤ c) : clip c g = g
```

### `clip_of_ge`

**Section 1.1, equation (1).** C_c(g) = (c/‖g‖)g when ‖g‖ ≥ c. No sign condition on c is needed.

```lean
theorem clip_of_ge (h : c ≤ ‖g‖) : clip c g = (c / ‖g‖) • g
```

### `clip_norm_le`

**Section 1.1, equation (1), boundedness of C_c.** ‖C_c(g)‖ ≤ c for every g. Requires c ≥ 0.

```lean
theorem clip_norm_le (hc : 0 ≤ c) (g : E) : ‖clip c g‖ ≤ c
```

### `clipDeriv_apply`

**Section 2.1, J = αQH.** The derivative acts as (c/‖g‖)Q with u = g/‖g‖. The identity holds for all c, g and v.

```lean
theorem clipDeriv_apply (c : ℝ) (g v : E) :
    clipDeriv c g v = (c / ‖g‖) • Q (‖g‖⁻¹ • g) v
```

### `clipDeriv_norm_le`

**Section 2.1, J = αQH.** The operator norm of the derivative is at most c/‖g‖, the factor α. Requires c ≥ 0.

```lean
theorem clipDeriv_norm_le (hc : 0 ≤ c) (g : E) : ‖clipDeriv c g‖ ≤ c / ‖g‖
```

### `clip_hasFDerivAt_unclipped`

**Section 2.1, derivative of the clipping rule.** For ‖g‖ < c the clipping rule has derivative I at g. Positivity of c follows from the hypothesis.

```lean
theorem clip_hasFDerivAt_unclipped (h : ‖g‖ < c) :
    HasFDerivAt (clip c) (ContinuousLinearMap.id ℝ E) g
```

### `clip_hasFDerivAt_saturated`

**Section 2.1, J = αQH.** For ‖g‖ > c > 0 the clipping rule has derivative `clipDeriv c g` at g. Composed with the Hessian this gives J, see `jacobian_formula`.

```lean
theorem clip_hasFDerivAt_saturated (hc : 0 < c) (h : c < ‖g‖) :
    HasFDerivAt (clip c) (clipDeriv c g) g
```

## From losses to the local field

[Clipping.Field](Clipping/Field.lean)

Work in a real inner product space. A sample is a map g : E → E standing for ∇fᵢ, with derivative D or g′(x) standing for the Hessian Hᵢ(x). Only `jacobian_gradient` and `weightedField_ae_losses` start from a loss f, and there the Hessian is Mathlib’s second derivative D²f(x)[v,w]. A plane is given by an orthonormal pair (e,v). As in the rest of the index, `K` is K∗ = 5+4√2, and the paper’s global bound K ≤ K∗ becomes the pointwise hypothesis Mᵢ(x)/mᵢ(x) ≤ K∗. The measure statements add finite dimension and an arbitrary additive Haar measure μ. The binders below belong to the module’s consecutive sections (Lemma 2, one sample, the weighted field, seams, inward ball); each header uses only the binders of its own section. No statement is conditional.

```lean
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : E →ₗ[ℝ] E} {u e v : E} {m M α L : ℝ}
variable {c m M L : ℝ} {g : E → E} {D : E →L[ℝ] E} {x : E}
variable {ι : Type*} [Fintype ι] {c L : ℝ} {p : ι → ℝ} {x : E}
def weightedField (p : ι → ℝ) (c : ℝ) (g : ι → E → E) (x : E) : E :=
  ∑ i, p i • clip c (g i x)
variable {g : E → E} {g' : E → E →L[ℝ] E} {m c : ℝ}
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
  [μ.IsAddHaarMeasure]
variable {c m : ℝ} {g : E → E}
variable {ι : Type*} [Fintype ι] {p : ι → ℝ}
```

### `adapted_rotation`

**Section 2.1, adapted frame before Lemma 2.** Some unit pair (c,s) makes cv−se orthogonal to u. This is the choice v ⟂ u inside the plane spanned by e and v. No hypotheses.

```lean
theorem adapted_rotation (u e v : E) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ ⟪c • v - s • e, u⟫ = 0
```

### `adapted_orthonormal`

**Section 2.1, adapted frame before Lemma 2.** Rotating an orthonormal pair by a unit pair (c,s) gives the orthonormal pair (ce+sv, cv−se), with the same orientation.

```lean
theorem adapted_orthonormal {e v : E} {c s : ℝ} (he : ‖e‖ = 1) (hv : ‖v‖ = 1) (ho : ⟪e, v⟫ = 0)
    (h : c ^ 2 + s ^ 2 = 1) :
    ‖c • e + s • v‖ = 1 ∧ ‖c • v - s • e‖ = 1 ∧ ⟪c • e + s • v, c • v - s • e⟫ = 0
```

### `adapted_frame`

**Section 2.1, adapted frame before Lemma 2.** Every orthonormal frame of a plane rotates to an orthonormal frame of the same plane whose second vector is orthogonal to u. The direction u is arbitrary.

```lean
theorem adapted_frame (u : E) {e v : E} (he : ‖e‖ = 1) (hv : ‖v‖ = 1) (ho : ⟪e, v⟫ = 0) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ ⟪c • v - s • e, u⟫ = 0 ∧
      ‖c • e + s • v‖ = 1 ∧ ‖c • v - s • e‖ = 1 ∧ ⟪c • e + s • v, c • v - s • e⟫ = 0
```

### `plane_rotate`

**Section 2.1, basis independence before Lemma 2.** T and W of the clipped operator J = αQH are unchanged by a rotation of the frame. Lean applies `rotate_plane` to J viewed as a linear map. No orthonormality is used.

```lean
theorem plane_rotate {H : E →ₗ[ℝ] E} {u : E} {α : ℝ} (e v : E) {c s : ℝ}
    (h : c ^ 2 + s ^ 2 = 1) :
    T (J H u α) (c • e + s • v) (c • v - s • e) = T (J H u α) e v ∧
    W (J H u α) (c • e + s • v) (c • v - s • e) = W (J H u α) e v
```

### `plane_basis_free`

**Section 2.1, basis independence before Lemma 2.** T_P and W_P² depend only on the plane P: two orthonormal bases with the same span give the same values for a linear map A. Lean shows that the second basis is a rotation of the first, possibly followed by reversing its second vector.

```lean
theorem plane_basis_free (A : E →ₗ[ℝ] E) {e v e' v' : E} (he : ‖e‖ = 1) (hv : ‖v‖ = 1)
    (ho : ⟪e, v⟫ = 0) (he' : ‖e'‖ = 1) (hv' : ‖v'‖ = 1) (ho' : ⟪e', v'⟫ = 0)
    (h1 : e' ∈ Submodule.span ℝ {e, v}) (h2 : v' ∈ Submodule.span ℝ {e, v}) :
    T A e' v' = T A e v ∧ W A e' v' ^ 2 = W A e v ^ 2
```

### `plane_two_parallel`

**Section 2.1, proof of Lemma 2, case d = 2.** If dim E = 2 and v ⟂ u, then Qe = 0, so e = ±u and w = 0. Lean needs unit u and v and ⟪e,v⟫ = 0; e need not be a unit vector.

```lean
theorem plane_two_parallel (h2 : finrank ℝ E = 2) {u e v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (ho : ⟪e, v⟫ = 0) (hvu : ⟪v, u⟫ = 0) : Q u e = 0
```

### `plane_skew_trace`

**Section 2.1, Lemma 2, and Section 2.2, application before equation (3).** W(J)² ≤ LT(J) on every orthonormal frame of every plane, for a clipped sample with M/m ≤ K∗. The hypotheses are those of `clipped_skew_trace` with ⟪e,v⟫ = 0 in place of v ⟂ u; the adapted frame is constructed in the proof.

```lean
theorem plane_skew_trace (h : Bounds H m M) (hm : 0 < m) (hmM : m ≤ M) (hL : M ≤ L)
    (hk : M / m ≤ K) (ha : 0 < α) (ha1 : α ≤ 1) (hu : ‖u‖ = 1) (he : ‖e‖ = 1) (hv : ‖v‖ = 1)
    (ho : ⟪e, v⟫ = 0) : W (J H u α) e v ^ 2 ≤ L * T (J H u α) e v
```

### `plane_bounds`

**Section 2.1, Lemma 2, equation (2).** For every orthonormal frame, with v₀ = cv−se the unit vector of the plane orthogonal to u, T_P(J) ≥ αv₀ᵀ(H−mI)v₀ + αmΔ(k) and W_P(J)² ≤ α²(M−m)v₀ᵀ(H−mI)v₀. Lean writes v₀ᵀ(H−mI)v₀ as ⟪v₀,Hv₀⟫−m, which is the same for unit v₀. It needs 0 < m ≤ M and α > 0.

```lean
theorem plane_bounds (h : Bounds H m M) (hm : 0 < m) (hmM : m ≤ M) (ha : 0 < α)
    (hu : ‖u‖ = 1) (he : ‖e‖ = 1) (hv : ‖v‖ = 1) (ho : ⟪e, v⟫ = 0) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ ⟪c • v - s • e, u⟫ = 0 ∧
      α * (⟪c • v - s • e, H (c • v - s • e)⟫ - m) + α * m * Delta (M / m) ≤
        T (J H u α) e v ∧
      W (J H u α) e v ^ 2 ≤ α ^ 2 * (M - m) * (⟪c • v - s • e, H (c • v - s • e)⟫ - m)
```

### `plane_two_bounds`

**Section 2.1, Lemma 2, case d = 2.** In dimension two the trace bound holds with Δ(k) replaced by 1: T_P(J) ≥ αv₀ᵀ(H−mI)v₀ + αm. The hypotheses are those of `plane_bounds` together with finrank ℝ E = 2.

```lean
theorem plane_two_bounds (h2 : finrank ℝ E = 2) (h : Bounds H m M) (hm : 0 < m) (hmM : m ≤ M)
    (ha : 0 < α) (hu : ‖u‖ = 1) (he : ‖e‖ = 1) (hv : ‖v‖ = 1) (ho : ⟪e, v⟫ = 0) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ ⟪c • v - s • e, u⟫ = 0 ∧
      α * (⟪c • v - s • e, H (c • v - s • e)⟫ - m) + α * m ≤ T (J H u α) e v
```

### `plane_whole_two`

**Section 2.1, Lemma 2, and Section 2.2, case d = 2 of Theorem 1(1).** In dimension two, T_P(J) > 0 and W_P(J)² ≤ LT_P(J) on every orthonormal frame, for any finite M/m. Lean needs L ≥ M and 0 < α ≤ 1.

```lean
theorem plane_whole_two (h2 : finrank ℝ E = 2) (h : Bounds H m M) (hm : 0 < m) (hmM : m ≤ M)
    (hL : M ≤ L) (ha : 0 < α) (ha1 : α ≤ 1) (hu : ‖u‖ = 1) (he : ‖e‖ = 1) (hv : ‖v‖ = 1)
    (ho : ⟪e, v⟫ = 0) : 0 < T (J H u α) e v ∧ W (J H u α) e v ^ 2 ≤ L * T (J H u α) e v
```

### `jacobian_gradient`

**Section 1.1, setup, and Section 2.1, the Hessian Hᵢ.** For a loss f of class C² at x, the gradient ∇f is differentiable at x, its derivative represents the second derivative of f, and that derivative is symmetric. This supplies the symmetry field of `Bounds` from C² regularity. E must be complete.

```lean
theorem jacobian_gradient [CompleteSpace E] {f : E → ℝ} (hf : ContDiffAt ℝ 2 f x) :
    HasFDerivAt (gradient f) (fderiv ℝ (gradient f) x) x ∧
    (∀ v w : E, ⟪fderiv ℝ (gradient f) x v, w⟫ = fderiv ℝ (fderiv ℝ f) x v w) ∧
    (fderiv ℝ (gradient f) x : E →ₗ[ℝ] E).IsSymmetric
```

### `jacobian_formula`

**Section 2.1, J = αQH.** The derivative of the clipping rule at g composed with D acts as J with u = g/‖g‖ and α = c/‖g‖. This is an identity of maps, valid for all g, c and D.

```lean
theorem jacobian_formula (c : ℝ) (g : E) (D : E →L[ℝ] E) :
    ⇑((clipDeriv c g).comp D) = J (D : E →ₗ[ℝ] E) (‖g‖⁻¹ • g) (c / ‖g‖)
```

### `jacobian_scale`

**Section 2.1, notation before Lemma 2.** At a strictly clipped gradient, u = g/‖g‖ is a unit vector and α = c/‖g‖ lies in (0,1). Requires c > 0.

```lean
theorem jacobian_scale (hc : 0 < c) {g : E} (h : c < ‖g‖) :
    ‖‖g‖⁻¹ • g‖ = 1 ∧ 0 < c / ‖g‖ ∧ c / ‖g‖ < 1
```

### `jacobian_clipped`

**Section 2.1, differentiating C_c∘∇fᵢ.** If g has derivative D at x and ‖g(x)‖ > c, then x ↦ C_c(g(x)) has derivative `clipDeriv c (g x)` composed with D, which acts as αQD by `jacobian_formula`. Only differentiability of g at x is assumed.

```lean
theorem jacobian_clipped (hc : 0 < c) (hg : HasFDerivAt g D x) (h : c < ‖g x‖) :
    HasFDerivAt (fun y => clip c (g y)) ((clipDeriv c (g x)).comp D) x
```

### `jacobian_unclipped`

**Section 2.2, unclipped case before equation (3).** If ‖g(x)‖ < c, the derivative of C_c∘g at x is D itself, so Jᵢ = Hᵢ.

```lean
theorem jacobian_unclipped (hg : HasFDerivAt g D x) (h : ‖g x‖ < c) :
    HasFDerivAt (fun y => clip c (g y)) D x
```

### `jacobian_hasFDerivAt`

**Sections 2.1 and 2.2, derivative off the seam.** Off the seam ‖g(x)‖ = c, the derivative of C_c∘g is the clipped or the unclipped formula according to the side. Requires c > 0.

```lean
theorem jacobian_hasFDerivAt (hc : 0 < c) (hg : HasFDerivAt g D x) (hs : ‖g x‖ ≠ c) :
    HasFDerivAt (fun y => clip c (g y))
      (if c < ‖g x‖ then (clipDeriv c (g x)).comp D else D) x
```

### `jacobian_skew_trace`

**Section 2.2, sample inequality before equation (3).** The operator given by the case formula satisfies W² ≤ LT on every orthonormal frame, if 0 < m ≤ M ≤ L and either M/m ≤ K∗ or finrank ℝ E = 2. The vector g is arbitrary; on the seam the formula is D, for which the inequality also holds.

```lean
theorem jacobian_skew_trace (hc : 0 < c) (g : E) (h : Bounds (D : E →ₗ[ℝ] E) m M)
    (hm : 0 < m) (hmM : m ≤ M) (hL : M ≤ L) (hk : M / m ≤ K ∨ finrank ℝ E = 2) {e v : E}
    (he : ‖e‖ = 1) (hv : ‖v‖ = 1) (ho : ⟪e, v⟫ = 0) :
    W ⇑(if c < ‖g‖ then (clipDeriv c g).comp D else D) e v ^ 2 ≤
      L * T ⇑(if c < ‖g‖ then (clipDeriv c g).comp D else D) e v
```

### `jacobian_off_seam`

**Section 2.2, sample inequality before equation (3).** At any point off the seam of one sample, C_c∘g is differentiable and its derivative satisfies W² ≤ LT on every orthonormal frame. The bounds concern the derivative D of g at that point only.

```lean
theorem jacobian_off_seam (hc : 0 < c) (hg : HasFDerivAt g D x) (hs : ‖g x‖ ≠ c)
    (h : Bounds (D : E →ₗ[ℝ] E) m M) (hm : 0 < m) (hmM : m ≤ M) (hL : M ≤ L)
    (hk : M / m ≤ K ∨ finrank ℝ E = 2) :
    DifferentiableAt ℝ (fun y => clip c (g y)) x ∧
      ∀ e v : E, ‖e‖ = 1 → ‖v‖ = 1 → ⟪e, v⟫ = 0 →
        W (fderiv ℝ (fun y => clip c (g y)) x) e v ^ 2 ≤
          L * T (fderiv ℝ (fun y => clip c (g y)) x) e v
```

### `plane_weighted`

**Section 2.2, linearity before equation (3).** T_P and W_P are linear in the operator: on a finite weighted sum of continuous linear maps they are the weighted sums. The weights are arbitrary reals.

```lean
theorem plane_weighted (p : ι → ℝ) (A : ι → E →L[ℝ] E) (e v : E) :
    T ⇑(∑ i, p i • A i) e v = ∑ i, p i * T (A i) e v ∧
    W ⇑(∑ i, p i • A i) e v = ∑ i, p i * W (A i) e v
```

### `weightedField_hasFDerivAt`

**Section 1.1, equation (1), and Section 2.2.** At a point off every seam, G = ∑pᵢC_c(gᵢ) is differentiable with derivative ∑pᵢJᵢ, each Jᵢ given by the case formula. The weights are arbitrary reals.

```lean
theorem weightedField_hasFDerivAt (p : ι → ℝ) (hc : 0 < c) {g : ι → E → E}
    {g' : ι → E →L[ℝ] E} (hg : ∀ i, HasFDerivAt (g i) (g' i) x) (hs : ∀ i, ‖g i x‖ ≠ c) :
    HasFDerivAt (weightedField p c g)
      (∑ i, p i • if c < ‖g i x‖ then (clipDeriv c (g i x)).comp (g' i) else g' i) x
```

### `weightedField_skew_trace`

**Section 2.2, proof of Theorem 1(1), equation (3) at one point.** At a point off every seam, W_P(DG)² ≤ LT_P(DG) on every orthonormal frame, by `jacobian_skew_trace` and Jensen’s inequality `weighted_skew_trace`. The sample bounds are taken at that point. Lean allows zero weights.

```lean
theorem weightedField_skew_trace (hc : 0 < c) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    {g : ι → E → E} {g' : ι → E →L[ℝ] E} {m M : ι → ℝ} (hg : ∀ i, HasFDerivAt (g i) (g' i) x)
    (hs : ∀ i, ‖g i x‖ ≠ c) (hb : ∀ i, Bounds (g' i : E →ₗ[ℝ] E) (m i) (M i))
    (hm : ∀ i, 0 < m i) (hmM : ∀ i, m i ≤ M i) (hL : ∀ i, M i ≤ L)
    (hk : (∀ i, M i / m i ≤ K) ∨ finrank ℝ E = 2) :
    DifferentiableAt ℝ (weightedField p c g) x ∧
      ∀ e v : E, ‖e‖ = 1 → ‖v‖ = 1 → ⟪e, v⟫ = 0 →
        W (fderiv ℝ (weightedField p c g) x) e v ^ 2 ≤
          L * T (fderiv ℝ (weightedField p c g) x) e v
```

### `monotone_strong`

**Section 1.1, global strong convexity.** A lower Hessian bound m⟪v,v⟫ ≤ ⟪v,g′(x)v⟫ at every point gives strong monotonicity ⟪g(x)−g(y), x−y⟫ ≥ m‖x−y‖². The proof applies the mean value theorem on a segment; symmetry and continuity of g′ are not used.

```lean
theorem monotone_strong (hg : ∀ x, HasFDerivAt g (g' x) x)
    (hlo : ∀ x v, m * ⟪v, v⟫ ≤ ⟪v, g' x v⟫) (x y : E) :
    m * ‖x - y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫
```

### `monotone_antilipschitz`

**Section 2.2, seam claim before equation (3).** Strong monotonicity gives m‖x−y‖ ≤ ‖g(x)−g(y)‖. This auxiliary bound holds for every real m.

```lean
theorem monotone_antilipschitz (hmono : ∀ x y, m * ‖x - y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫)
    (x y : E) : m * ‖x - y‖ ≤ ‖g x - g y‖
```

### `monotone_injective`

**Section 2.2, seam claim before equation (3).** A strongly monotone map with m > 0 is injective.

```lean
theorem monotone_injective (hm : 0 < m)
    (hmono : ∀ x y, m * ‖x - y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫) : Function.Injective g
```

### `seam_null`

**Section 2.2, proof of Theorem 1(1), seam claim before equation (3).** The seam ‖g(x)‖ = c has measure zero for every additive Haar measure on a finite-dimensional space. The paper argues from the nonzero gradient Hᵢ(x)u; Lean uses that g is injective with nonzero Jacobian determinant and maps the seam into the null sphere of radius c, through the change of variables formula. It assumes c > 0, differentiability of g everywhere and the global lower bound with m > 0.

```lean
theorem seam_null (hc : 0 < c) (hm : 0 < m) (hg : ∀ x, HasFDerivAt g (g' x) x)
    (hlo : ∀ x v, m * ⟪v, v⟫ ≤ ⟪v, g' x v⟫) : μ {x | ‖g x‖ = c} = 0
```

### `seam_ae`

**Section 2.2, seam claim before equation (3).** Almost every point lies off all the finitely many seams. Each sample satisfies the hypotheses of `seam_null` with its own constant aᵢ > 0.

```lean
theorem seam_ae {ι : Type*} [Fintype ι] {g : ι → E → E} {g' : ι → E → E →L[ℝ] E} {a : ι → ℝ}
    (hc : 0 < c) (ha : ∀ i, 0 < a i) (hg : ∀ i x, HasFDerivAt (g i) (g' i x) x)
    (hconv : ∀ i x v, a i * ⟪v, v⟫ ≤ ⟪v, g' i x v⟫) : ∀ᵐ x ∂μ, ∀ i, ‖g i x‖ ≠ c
```

### `weightedField_ae_skew_trace`

**Section 2.2, proof of Theorem 1(1), equation (3).** For almost every x in s, G is differentiable at x and W_P(DG(x))² ≤ LT_P(DG(x)) simultaneously for all orthonormal frames. The set s plays the role of B′: the pointwise bounds mᵢ(x), Mᵢ(x) with Mᵢ(x) ≤ L and Mᵢ(x)/mᵢ(x) ≤ K∗ (or finrank ℝ E = 2) are needed only there, while global strong convexity with constants aᵢ is used for the seams.

```lean
theorem weightedField_ae_skew_trace {ι : Type*} [Fintype ι] {p : ι → ℝ} {g : ι → E → E}
    {g' : ι → E → E →L[ℝ] E} {a : ι → ℝ} {m M : ι → E → ℝ} {s : Set E} {L : ℝ} (hc : 0 < c)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (hg : ∀ i x, HasFDerivAt (g i) (g' i x) x)
    (ha : ∀ i, 0 < a i) (hconv : ∀ i x v, a i * ⟪v, v⟫ ≤ ⟪v, g' i x v⟫)
    (hb : ∀ i, ∀ x ∈ s, Bounds (g' i x : E →ₗ[ℝ] E) (m i x) (M i x))
    (hm : ∀ i, ∀ x ∈ s, 0 < m i x) (hmM : ∀ i, ∀ x ∈ s, m i x ≤ M i x)
    (hL : ∀ i, ∀ x ∈ s, M i x ≤ L) (hk : (∀ i, ∀ x ∈ s, M i x / m i x ≤ K) ∨ finrank ℝ E = 2) :
    ∀ᵐ x ∂μ, x ∈ s → DifferentiableAt ℝ (weightedField p c g) x ∧
      ∀ e v : E, ‖e‖ = 1 → ‖v‖ = 1 → ⟪e, v⟫ = 0 →
        W (fderiv ℝ (weightedField p c g) x) e v ^ 2 ≤
          L * T (fderiv ℝ (weightedField p c g) x) e v
```

### `weightedField_ae_losses`

**Section 1.1 and Section 2.2, proof of Theorem 1(1), equation (3) for the losses.** The conclusion of `weightedField_ae_skew_trace` for G built from the gradients of C² losses fᵢ, with every Hessian bound stated on D²fᵢ(x)[v,v]. Symmetry of the Hessian comes from `jacobian_gradient`. The hypothesis mᵢ(x) ≤ Mᵢ(x) on s is explicit; it is automatic for extreme eigenvalues.

```lean
theorem weightedField_ae_losses {ι : Type*} [Fintype ι] {p : ι → ℝ} {f : ι → E → ℝ}
    {a : ι → ℝ} {m M : ι → E → ℝ} {s : Set E} {L : ℝ} (hc : 0 < c) (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (hf : ∀ i, ContDiff ℝ 2 (f i)) (ha : ∀ i, 0 < a i)
    (hconv : ∀ i x v, a i * ⟪v, v⟫ ≤ fderiv ℝ (fderiv ℝ (f i)) x v v)
    (hlo : ∀ i, ∀ x ∈ s, ∀ v, m i x * ⟪v, v⟫ ≤ fderiv ℝ (fderiv ℝ (f i)) x v v)
    (hhi : ∀ i, ∀ x ∈ s, ∀ v, fderiv ℝ (fderiv ℝ (f i)) x v v ≤ M i x * ⟪v, v⟫)
    (hm : ∀ i, ∀ x ∈ s, 0 < m i x) (hmM : ∀ i, ∀ x ∈ s, m i x ≤ M i x)
    (hL : ∀ i, ∀ x ∈ s, M i x ≤ L) (hk : (∀ i, ∀ x ∈ s, M i x / m i x ≤ K) ∨ finrank ℝ E = 2) :
    ∀ᵐ x ∂μ, x ∈ s → DifferentiableAt ℝ (weightedField p c fun i => gradient (f i)) x ∧
      ∀ e v : E, ‖e‖ = 1 → ‖v‖ = 1 → ⟪e, v⟫ = 0 →
        W (fderiv ℝ (weightedField p c fun i => gradient (f i)) x) e v ^ 2 ≤
          L * T (fderiv ℝ (weightedField p c fun i => gradient (f i)) x) e v
```

### `monotone_periodic_pos`

**Section 2.2, proof of Theorem 1(1), case d = 1.** Along a periodic solution of γ′ = F(γ) on ℝ, F(γ(t₀)) ≤ 0 at every time t₀. Lean uses a first return argument: if F(γ(t₀)) > 0, the first return to γ(t₀) has nonpositive left slope. No regularity of F is assumed.

```lean
theorem monotone_periodic_pos {F : ℝ → ℝ} {γ : ℝ → ℝ} {P t₀ : ℝ} (hP : 0 < P)
    (hγ : ∀ t, HasDerivAt γ (F (γ t)) t) (hper : ∀ t, γ (t + P) = γ t) : F (γ t₀) ≤ 0
```

### `monotone_periodic_const`

**Section 2.2, proof of Theorem 1(1), case d = 1.** Every periodic solution of an autonomous scalar equation γ′ = F(γ) is constant; with F = −G this is Theorem 1(1) for d = 1. The paper uses uniqueness of solutions for a locally Lipschitz field; Lean needs no condition on F, only a differentiable γ with a period P > 0.

```lean
theorem monotone_periodic_const {F : ℝ → ℝ} {γ : ℝ → ℝ} {P : ℝ} (hP : 0 < P)
    (hγ : ∀ t, HasDerivAt γ (F (γ t)) t) (hper : ∀ t, γ (t + P) = γ t) (t : ℝ) :
    γ t = γ 0
```

### `clip_scalar`

**Section 2.2, choice of the inward ball.** Clipping multiplies each vector by a scalar in (0,1]. Requires c > 0.

```lean
theorem clip_scalar (hc : 0 < c) (g : E) : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ clip c g = t • g
```

### `inward_sample`

**Section 2.2, choice of the inward ball.** xᵀg(x) ≥ m‖x‖² − ‖x‖‖g(0)‖ for a strongly monotone g. Any real m; `monotone_strong` derives strong monotonicity from the Hessian bound.

```lean
theorem inward_sample (hmono : ∀ x y, m * ‖x - y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫) (x : E) :
    m * ‖x‖ ^ 2 - ‖x‖ * ‖g 0‖ ≤ ⟪x, g x⟫
```

### `inward_field`

**Section 2.2, proof of Theorem 1(1), choice of the ball B.** There is R₀ > 0 with ⟪x,G(x)⟫ > 0 whenever ‖x‖ ≥ R₀, so −G points strictly inward on every sphere of radius at least R₀ centred at 0. Lean assumes strongly monotone gᵢ with mᵢ > 0 and nonnegative weights with sum one; the paper has pᵢ > 0.

```lean
theorem inward_field {ι : Type*} [Fintype ι] {p : ι → ℝ} {g : ι → E → E} {m : ι → ℝ}
    (hc : 0 < c) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (hm : ∀ i, 0 < m i)
    (hmono : ∀ i x y, m i * ‖x - y‖ ^ 2 ≤ ⟪g i x - g i y, x - y⟫) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ x : E, R₀ ≤ ‖x‖ → 0 < ⟪x, weightedField p c g x⟫
```

### `clip_variational`

**Section 1.1, Lipschitz continuity of C_c.** ⟪g−C_c(g), z−C_c(g)⟫ ≤ 0 whenever ‖z‖ ≤ c, so C_c is the metric projection onto the closed ball of radius c. Requires c > 0.

```lean
theorem clip_variational (hc : 0 < c) (g z : E) (hz : ‖z‖ ≤ c) :
    ⟪g - clip c g, z - clip c g⟫ ≤ 0
```

### `clip_firm`

**Section 1.1, Lipschitz continuity of C_c.** ‖C_c(a)−C_c(b)‖² ≤ ⟪a−b, C_c(a)−C_c(b)⟫. This follows by adding the two projection inequalities.

```lean
theorem clip_firm (hc : 0 < c) (a b : E) :
    ‖clip c a - clip c b‖ ^ 2 ≤ ⟪a - b, clip c a - clip c b⟫
```

### `clip_lipschitz`

**Section 1.1, Lipschitz continuity of C_c.** C_c is 1-Lipschitz on all of E.

```lean
theorem clip_lipschitz (hc : 0 < c) : LipschitzWith 1 (clip c : E → E)
```

### `weightedField_norm_le`

**Section 1.1, boundedness of C_c.** ‖G(x)‖ ≤ c at every point, for nonnegative weights with sum one.

```lean
theorem weightedField_norm_le (hc : 0 < c) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (g : ι → E → E) (x : E) : ‖weightedField p c g x‖ ≤ c
```

### `weightedField_lipschitzOn`

**Section 1.1 and Section 2.2, choice of L.** If every gᵢ is k-Lipschitz on a set s, then G is k-Lipschitz on s. Nonnegative weights with sum one.

```lean
theorem weightedField_lipschitzOn (hc : 0 < c) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    {g : ι → E → E} {s : Set E} {k : NNReal} (hg : ∀ i, LipschitzOnWith k (g i) s) :
    LipschitzOnWith k (weightedField p c g) s
```

### `weightedField_locallyLipschitz`

**Section 1.1, local Lipschitz continuity.** Locally Lipschitz maps gᵢ give a locally Lipschitz field G.

```lean
theorem weightedField_locallyLipschitz (hc : 0 < c) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    {g : ι → E → E} (hg : ∀ i, LocallyLipschitz (g i)) :
    LocallyLipschitz (weightedField p c g)
```

### `local_lipschitz_hessian`

**Section 2.2, proof of Theorem 1(1), choice of L.** On a convex set where every Hessian has operator norm at most k, G is k-Lipschitz. So an L bounding the Hessian operator norms on the ball B′ also bounds the Lipschitz constant of G there.

```lean
theorem local_lipschitz_hessian (hc : 0 < c) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    {g : ι → E → E} {g' : ι → E → E →L[ℝ] E} {s : Set E} {k : NNReal} (hs : Convex ℝ s)
    (hg : ∀ i, ∀ x ∈ s, HasFDerivWithinAt (g i) (g' i x) s x)
    (hk : ∀ i, ∀ x ∈ s, ‖g' i x‖₊ ≤ k) : LipschitzOnWith k (weightedField p c g) s
```

### `local_lipschitz`

**Section 1.1, local Lipschitz continuity and boundedness of C_c.** If every gᵢ is C¹, for instance the gradient of a C² loss, then G is locally Lipschitz and bounded by c. The existence and uniqueness of global solutions that the paper deduces from these two properties are not proved here.

```lean
theorem local_lipschitz (hc : 0 < c) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    {g : ι → E → E} (hg : ∀ i, ContDiff ℝ 1 (g i)) :
    LocallyLipschitz (weightedField p c g) ∧ ∀ x, ‖weightedField p c g x‖ ≤ c
```

## Stokes, transported surfaces and the periodic-orbit contradiction

[Clipping.Stokes](Clipping/Stokes.lean), [Clipping.StokesGram](Clipping/StokesGram.lean), [Clipping.StokesArea](Clipping/StokesArea.lean), [Clipping.StokesOrbit](Clipping/StokesOrbit.lean), [Clipping.StokesMollify](Clipping/StokesMollify.lean), [Clipping.StokesLimit](Clipping/StokesLimit.lean)

Work in a real inner product space E; the mollification statements and the last three theorems add finite dimension and an additive Haar measure μ. A surface is a map X of the parameter plane ℝ × ℝ into E, with partial derivatives ∂ₛX = DX(1,0) and ∂ₜX = DX(0,1); a transported family is Y : ℝ → ℝ × ℝ → E, jointly C² in (τ,s,t), with ∂Y/∂τ = −G(Y) at all times and parameters. The orientation is fixed by: the counterclockwise circulation of G along the image of the boundary of a rectangle equals the integral of W(DG(X))(∂ₜX, ∂ₛX). `T`, `W` and `gram` are the trace, skew part and Gram determinant of the earlier sections, and `K` is K∗ = 5+4√2. Stokes' identity is proved for C² maps and C¹ fields; where the paper appeals to C¹ approximation of the cone over the orbit, Lean instead replaces the orbit by a moving average, which is C², and compares the circulations. These six modules construct no flow: every statement about a transported family or a flow takes it as an explicit hypothesis, and the entries below say so with the word Conditional. The binders below belong to consecutive sections of the six modules; each header uses only the binders of its own section.

```lean
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def coneMap (x₀ : E) (γ : ℝ → E) (p : ℝ × ℝ) : E := (1 - p.1) • x₀ + p.1 • γ p.2
def gramRate (A : E → E) (e v : E) : ℝ :=
  ⟪e, A e⟫ * ⟪v, v⟫ + ⟪e, e⟫ * ⟪v, A v⟫ - ⟪e, v⟫ * (⟪e, A v⟫ + ⟪v, A e⟫)
def gramTrace (A : E → E) (e v : E) : ℝ := gramRate A e v / gram e v
def surfaceDensity (X : ℝ × ℝ → E) (p : ℝ × ℝ) : ℝ :=
  √(gram (fderiv ℝ X p (1, 0)) (fderiv ℝ X p (0, 1)))
def surfaceArea (X : ℝ × ℝ → E) (R : Set (ℝ × ℝ)) : ℝ := ∫ p in R, surfaceDensity X p
variable {Y : ℝ → ℝ × ℝ → E} {G : E → E} {L : ℝ}
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
  [μ.IsAddHaarMeasure] {φ : E → ℝ} {G : E → E} {k : ℝ≥0}
def mollify (φ : E → ℝ) (G : E → E) (x : E) : E := ∫ y, φ y • G (x - y) ∂μ
```

### `green_rectangle`

**Section 2.2, proof of Theorem 1(1), Stokes' theorem on the parameter rectangle.** For a C² map X of a rectangle and a C¹ field G, the circulation of G along the image of the boundary (bottom, right, minus top, minus left) equals the integral of W(DG(X))(∂ₜX, ∂ₛX) over the rectangle. The paper states this for C¹ maps by approximation; Lean assumes X of class C².

```lean
theorem green_rectangle {X : ℝ × ℝ → E} {G : E → E} (hX : ContDiff ℝ 2 X) (hG : ContDiff ℝ 1 G)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    (∫ s in a..b, ⟪G (X (s, c)), fderiv ℝ X (s, c) (1, 0)⟫)
        + (∫ t in c..d, ⟪G (X (b, t)), fderiv ℝ X (b, t) (0, 1)⟫)
        - (∫ s in a..b, ⟪G (X (s, d)), fderiv ℝ X (s, d) (1, 0)⟫)
        - (∫ t in c..d, ⟪G (X (a, t)), fderiv ℝ X (a, t) (0, 1)⟫) =
      ∫ p in Icc a b ×ˢ Icc c d,
        W (fderiv ℝ G (X p)) (fderiv ℝ X p (0, 1)) (fderiv ℝ X p (1, 0))
```

### `green_collapsed`

**Section 2.2, proof of Theorem 1(1), Stokes' theorem on the parameter rectangle.** If the left edge is collapsed to a point and the bottom and top edges coincide, only the right edge contributes: the two side edges cancel, as in the paper.

```lean
theorem green_collapsed {X : ℝ × ℝ → E} {G : E → E} (hX : ContDiff ℝ 2 X) (hG : ContDiff ℝ 1 G)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hpoint : ∀ t ∈ Icc c d, X (a, t) = X (a, c))
    (hside : ∀ s ∈ Icc a b, X (s, c) = X (s, d)) :
    ∫ t in c..d, ⟪G (X (b, t)), fderiv ℝ X (b, t) (0, 1)⟫ =
      ∫ p in Icc a b ×ˢ Icc c d,
        W (fderiv ℝ G (X p)) (fderiv ℝ X p (0, 1)) (fderiv ℝ X p (1, 0))
```

### `cone_contDiff`

**Section 2.2, proof of Theorem 1(1), the cone X(s,t) = (1−s)x₀ + sγ(t).** The cone over a C² curve is C², with ∂ₛX = γ(t) − x₀ and ∂ₜX = sγ′(t).

```lean
theorem cone_contDiff {γ : ℝ → E} (hγ : ContDiff ℝ 2 γ) (x₀ : E) :
    ContDiff ℝ 2 (coneMap x₀ γ) ∧
      ∀ p, fderiv ℝ (coneMap x₀ γ) p (1, 0) = γ p.2 - x₀ ∧
        fderiv ℝ (coneMap x₀ γ) p (0, 1) = p.1 • deriv γ p.2
```

### `cone_circulation`

**Section 2.2, proof of Theorem 1(1), Stokes' theorem for the cone.** The circulation of a C¹ field along a closed C² curve equals the integral of the skew part over the cone with any apex x₀. The curve is C² here; the orbit of the clipped flow is only C¹ with Lipschitz derivative and is handled by `periodic_smoothing`.

```lean
theorem cone_circulation {γ : ℝ → E} {G : E → E} (hγ : ContDiff ℝ 2 γ) (hG : ContDiff ℝ 1 G)
    (x₀ : E) {P : ℝ} (hP : 0 ≤ P) (hclosed : γ P = γ 0) :
    ∫ t in 0..P, ⟪G (γ t), deriv γ t⟫ =
      ∫ p in Icc 0 1 ×ˢ Icc 0 P,
        W (fderiv ℝ G (coneMap x₀ γ p)) (p.1 • deriv γ p.2) (γ p.2 - x₀)
```

### `orbit_circulation`

**Section 2.2, the limiting circulation at the end of the proof of Theorem 1(1).** Along a solution of γ′ = −G(γ) the circulation of G is minus the integral of the squared speed. No regularity of G is assumed.

```lean
theorem orbit_circulation {γ : ℝ → E} {G : E → E} (hγ : ∀ t, HasDerivAt γ (-G (γ t)) t)
    (a b : ℝ) : ∫ t in a..b, ⟪G (γ t), deriv γ t⟫ = -∫ t in a..b, ‖deriv γ t‖ ^ 2
```

### `orbit_const`

**Section 2.2, the limiting circulation at the end of the proof of Theorem 1(1).** A periodic solution of γ′ = −G(γ) with zero circulation over a period is constant; equivalently a nonconstant periodic orbit has nonzero circulation. Lean assumes G continuous.

```lean
theorem orbit_const {γ : ℝ → E} {G : E → E} {P : ℝ} (hG : Continuous G) (hP : 0 < P)
    (hγ : ∀ t, HasDerivAt γ (-G (γ t)) t) (hper : ∀ t, γ (t + P) = γ t)
    (h : ∫ t in 0..P, ⟪G (γ t), deriv γ t⟫ = 0) (t : ℝ) : γ t = γ 0
```

### `gram_nonneg`

**Section 2.2, proof of Theorem 1(1), the tangent Gram determinant.** The Gram determinant of two vectors is nonnegative, by the Cauchy-Schwarz inequality.

```lean
theorem gram_nonneg (e v : E) : 0 ≤ gram e v
```

### `gram_deriv`

**Section 2.2, proof of Theorem 1(1), differentiating the tangent Gram determinant.** If e′ = −A(e) and v′ = −A(v) at one time, then the Gram determinant has derivative −2·gramRate A e v there. Lean allows any map A; linearity is not needed.

```lean
theorem gram_deriv {e v : ℝ → E} {t : ℝ} (A : E → E)
    (de : HasDerivAt e (-A (e t)) t) (dv : HasDerivAt v (-A (v t)) t) :
    HasDerivAt (fun r => gram (e r) (v r)) (-2 * gramRate A (e t) (v t)) t
```

### `gram_frame`

**Section 2.2, proof of Theorem 1(1), the tangent plane at regular points.** For two vectors written in an orthonormal frame with coefficient determinant ad − bc, the Gram determinant is (ad − bc)², the rate is (ad − bc)²·T and the skew part is (ad − bc)·W in that frame.

```lean
theorem gram_frame (A : E →ₗ[ℝ] E) {e₁ e₂ : E} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
    (ho : ⟪e₁, e₂⟫ = 0) (a b c d : ℝ) :
    gram (a • e₁ + b • e₂) (c • e₁ + d • e₂) = (a * d - b * c) ^ 2 ∧
    gramRate A (a • e₁ + b • e₂) (c • e₁ + d • e₂) = (a * d - b * c) ^ 2 * T A e₁ e₂ ∧
    W A (a • e₁ + b • e₂) (c • e₁ + d • e₂) = (a * d - b * c) * W A e₁ e₂
```

### `gram_trace_frame`

**Section 2.2, proof of Theorem 1(1), the identity ∂τ log √det(YᵀY) = −tr(Y(YᵀY)⁻¹YᵀD).** For a nondegenerate pair in the span of an orthonormal frame, gramRate/gram is the trace T on that frame, so the relative rate of the area density is the trace on the tangent plane.

```lean
theorem gram_trace_frame (A : E →ₗ[ℝ] E) {e₁ e₂ : E} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
    (ho : ⟪e₁, e₂⟫ = 0) {a b c d : ℝ} (hdet : a * d - b * c ≠ 0) :
    gramTrace A (a • e₁ + b • e₂) (c • e₁ + d • e₂) = T A e₁ e₂
```

### `gram_frame_exists`

**Section 2.2, proof of Theorem 1(1), the tangent plane at regular points.** A pair with nonzero Gram determinant lies in the span of an orthonormal pair (Gram-Schmidt).

```lean
theorem gram_frame_exists {e v : E} (h : gram e v ≠ 0) :
    ∃ (e₁ e₂ : E) (a b c d : ℝ), ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧
      e = a • e₁ + b • e₂ ∧ v = c • e₁ + d • e₂
```

### `gram_degenerate`

**Section 2.2, proof of Theorem 1(1), points of lower rank.** At a pair with zero Gram determinant both the rate and the skew part vanish: the area density and the pulled-back two-form vanish together.

```lean
theorem gram_degenerate (A : E →ₗ[ℝ] E) {e v : E} (h : gram e v = 0) :
    gramRate A e v = 0 ∧ W A e v = 0
```

### `gram_skew_trace`

**Section 2.2, proof of Theorem 1(1), equation (3) on a tangent pair.** If W² ≤ L·T on every orthonormal frame, then W(e,v)² ≤ L·gramRate for every pair e, v, degenerate or not.

```lean
theorem gram_skew_trace (A : E →ₗ[ℝ] E) {L : ℝ}
    (h : ∀ e v : E, ‖e‖ = 1 → ‖v‖ = 1 → ⟪e, v⟫ = 0 → W A e v ^ 2 ≤ L * T A e v) (e v : E) :
    W A e v ^ 2 ≤ L * gramRate A e v
```

### `gram_rate_bound`

**Section 2.2, proof of Theorem 1(1), the bound on the area derivative.** |gramRate A e v| ≤ 2‖A‖·gram e v.

```lean
theorem gram_rate_bound (A : E →L[ℝ] E) (e v : E) :
    |gramRate A e v| ≤ 2 * ‖A‖ * gram e v
```

### `gram_density_rate`

**Section 2.2, proof of Theorem 1(1), the bound on the area derivative.** The derivative of the density, gramRate/√gram, equals gramTrace·√gram and is at most 2‖A‖ times the density in absolute value. This is the paper's bound by 2L times the density, with ‖A‖ in place of L.

```lean
theorem gram_density_rate (A : E →L[ℝ] E) (e v : E) :
    gramRate A e v / √(gram e v) = gramTrace A e v * √(gram e v) ∧
      |gramRate A e v / √(gram e v)| ≤ 2 * ‖A‖ * √(gram e v)
```

### `gram_rank`

**Section 2.2, proof of Theorem 1(1), constancy of rank.** Along solutions of e′ = −A(τ)e, v′ = −A(τ)v with A continuous, a Gram determinant that vanishes at one time vanishes at all times. The paper uses invertibility of the flow derivative; Lean uses Grönwall's inequality for the Gram determinant.

```lean
theorem gram_rank {e v : ℝ → E} {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    (de : ∀ τ, HasDerivAt e (-(A τ (e τ))) τ) (dv : ∀ τ, HasDerivAt v (-(A τ (v τ))) τ)
    {τ₀ : ℝ} (h0 : gram (e τ₀) (v τ₀) = 0) (τ : ℝ) : gram (e τ) (v τ) = 0
```

### `gram_sqrt_deriv`

**Section 2.2, proof of Theorem 1(1), derivative of the area density.** Along the same linear equations the density √gram is differentiable at every time, also where it vanishes, with derivative −gramRate/√gram.

```lean
theorem gram_sqrt_deriv {e v : ℝ → E} {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    (de : ∀ τ, HasDerivAt e (-(A τ (e τ))) τ) (dv : ∀ τ, HasDerivAt v (-(A τ (v τ))) τ) (τ : ℝ) :
    HasDerivAt (fun r => √(gram (e r) (v r)))
      (-(gramRate (A τ) (e τ) (v τ) / √(gram (e τ) (v τ)))) τ
```

### `surface_circulation_bound`

**Section 2.2, circulation estimate between equations (3) and (4).** For continuous tangent fields e, v and operators A on a compact parameter set R with W² ≤ L·T on every orthonormal frame at the points of R, (∫W)² ≤ L·(area)·∫T dA. The area measure has density √gram, so degenerate points are included; this applies `circulation_bound` to that measure.

```lean
theorem surface_circulation_bound {e v : ℝ × ℝ → E} {A : ℝ × ℝ → E →L[ℝ] E} {L : ℝ}
    {R : Set (ℝ × ℝ)} (he : Continuous e) (hv : Continuous v) (hA : Continuous A)
    (hR : IsCompact R)
    (hskew : ∀ p ∈ R, ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ⟪x, y⟫ = 0 →
      W (A p) x y ^ 2 ≤ L * T (A p) x y) :
    (∫ p in R, W (A p) (v p) (e p)) ^ 2 ≤
      L * (∫ p in R, √(gram (e p) (v p))) *
        ∫ p in R, gramTrace (A p) (e p) (v p) * √(gram (e p) (v p))
```

### `transport_slice`

**Section 2.2, proof of Theorem 1(1), the transported maps.** For a jointly C² family Y, the derivative of each time slice in a parameter direction is the corresponding partial derivative of the joint map and is jointly continuous. No flow equation is used.

```lean
theorem transport_slice (hY : ContDiff ℝ 2 fun q : ℝ × ℝ × ℝ => Y q.1 q.2) (w : ℝ × ℝ) :
    (∀ τ p, fderiv ℝ (Y τ) p w = fderiv ℝ (fun q : ℝ × ℝ × ℝ => Y q.1 q.2) (τ, p) (0, w)) ∧
      Continuous fun q : ℝ × ℝ × ℝ => fderiv ℝ (Y q.1) q.2 w
```

### `transport_variation`

**Section 2.2, proof of Theorem 1(1), the equation Ẏ = −DY for the tangents.** Conditional: Y is a given jointly C² transported family with ∂Y/∂τ = −G(Y). Each tangent ∂Y/∂w then satisfies the linearized equation with A = DG(Y), by symmetry of second derivatives.

```lean
theorem transport_variation (hY : ContDiff ℝ 2 fun q : ℝ × ℝ × ℝ => Y q.1 q.2)
    (hG : ContDiff ℝ 1 G) (hflow : ∀ τ p, HasDerivAt (fun r => Y r p) (-G (Y τ p)) τ)
    (w : ℝ × ℝ) (τ : ℝ) (p : ℝ × ℝ) :
    HasDerivAt (fun r => fderiv ℝ (Y r) p w) (-(fderiv ℝ G (Y τ p) (fderiv ℝ (Y τ) p w))) τ
```

### `transport_area_deriv`

**Section 2.2, proof of Theorem 1(1), the identity A′(τ) = −∫T(DG) dA.** Conditional: Y is a given jointly C² transported family with ∂Y/∂τ = −G(Y), G of class C¹. The area over a compact parameter set is differentiable in τ with derivative minus the integral of the tangent-plane trace against the area density; differentiation under the integral is justified by the bound of `gram_density_rate`.

```lean
theorem transport_area_deriv (hY : ContDiff ℝ 2 fun q : ℝ × ℝ × ℝ => Y q.1 q.2)
    (hG : ContDiff ℝ 1 G) (hflow : ∀ τ p, HasDerivAt (fun r => Y r p) (-G (Y τ p)) τ)
    {R : Set (ℝ × ℝ)} (hR : IsCompact R) (τ : ℝ) :
    HasDerivAt (fun r => surfaceArea (Y r) R)
      (-∫ p in R, gramTrace (fderiv ℝ G (Y τ p)) (fderiv ℝ (Y τ) p (1, 0))
        (fderiv ℝ (Y τ) p (0, 1)) * surfaceDensity (Y τ) p) τ
```

### `transport_circulation_bound`

**Section 2.2, the inequality I(τ)² ≤ −L·A(τ)·A′(τ) between equations (3) and (4).** Conditional: Y is a given jointly C² transported family with ∂Y/∂τ = −G(Y), G of class C¹. Here I is the surface integral of the skew part, and W² ≤ L·T is needed only for DG at the points of the surface at time τ.

```lean
theorem transport_circulation_bound (hY : ContDiff ℝ 2 fun q : ℝ × ℝ × ℝ => Y q.1 q.2)
    (hG : ContDiff ℝ 1 G) (hflow : ∀ τ p, HasDerivAt (fun r => Y r p) (-G (Y τ p)) τ) {L : ℝ}
    {R : Set (ℝ × ℝ)} (hR : IsCompact R) (τ : ℝ)
    (hskew : ∀ p ∈ R, ∀ e v : E, ‖e‖ = 1 → ‖v‖ = 1 → ⟪e, v⟫ = 0 →
      W (fderiv ℝ G (Y τ p)) e v ^ 2 ≤ L * T (fderiv ℝ G (Y τ p)) e v) :
    (∫ p in R, W (fderiv ℝ G (Y τ p)) (fderiv ℝ (Y τ) p (0, 1)) (fderiv ℝ (Y τ) p (1, 0))) ^ 2 ≤
      -L * surfaceArea (Y τ) R * deriv (fun r => surfaceArea (Y r) R) τ
```

### `orbit_unique`

**Section 2.2, proof of Theorem 1(1), uniqueness of solutions.** Two global solutions of α′ = F(α) for a C¹ field F that agree at one time agree at all times. It identifies the edges of a transported cone.

```lean
theorem orbit_unique {F : E → E} (hF : ContDiff ℝ 1 F) {α β : ℝ → E}
    (hα : ∀ t, HasDerivAt α (F (α t)) t) (hβ : ∀ t, HasDerivAt β (F (β t)) t) {t₀ : ℝ}
    (h0 : α t₀ = β t₀) (t : ℝ) : α t = β t
```

### `transport_cone_circulation`

**Section 2.2, proof of Theorem 1(1), Stokes' theorem for the transported cone.** Conditional: Y is a given jointly C² transported family with ∂Y/∂τ = −G(Y) starting at the cone over a closed curve c. At every time the circulation of G along the transported outer edge equals the surface integral of the skew part; the apex edge stays a point and the two side edges stay equal by uniqueness of solutions.

```lean
theorem transport_cone_circulation {P : ℝ} {c : ℝ → E} {x₀ : E} (hG : ContDiff ℝ 1 G)
    (hP : 0 ≤ P) (hc : c P = c 0) (hY : ContDiff ℝ 2 fun q : ℝ × ℝ × ℝ => Y q.1 q.2)
    (hflow : ∀ τ p, HasDerivAt (fun r => Y r p) (-G (Y τ p)) τ)
    (hcone : ∀ p, Y 0 p = coneMap x₀ c p) (τ : ℝ) :
    ∫ s in 0..P, ⟪G (Y τ (1, s)), fderiv ℝ (Y τ) (1, s) (0, 1)⟫ =
      ∫ p in Icc 0 1 ×ˢ Icc 0 P,
        W (fderiv ℝ G (Y τ p)) (fderiv ℝ (Y τ) p (0, 1)) (fderiv ℝ (Y τ) p (1, 0))
```

### `transport_circulation_continuous`

**Section 2.2, proof of Theorem 1(1), integrability in time for equation (4).** For a jointly C² family Y and a C¹ field G, the surface integral of the skew part over a compact parameter set is continuous in τ. No flow equation is used.

```lean
theorem transport_circulation_continuous (hY : ContDiff ℝ 2 fun q : ℝ × ℝ × ℝ => Y q.1 q.2)
    (hG : ContDiff ℝ 1 G) {R : Set (ℝ × ℝ)} (hR : IsCompact R) :
    Continuous fun τ => ∫ p in R,
      W (fderiv ℝ G (Y τ p)) (fderiv ℝ (Y τ) p (0, 1)) (fderiv ℝ (Y τ) p (1, 0))
```

### `transport_energy_bound`

**Section 2.2, equation (4).** Conditional: Y is a given jointly C² transported family with ∂Y/∂τ = −G(Y), G of class C¹. The integral over [0,S] of the squared surface integral of the skew part is at most (L/2)·A(0)², with W² ≤ L·T needed only at the points of the transported surfaces for times in [0,S]. Lean allows L = 0 and S = 0.

```lean
theorem transport_energy_bound (hY : ContDiff ℝ 2 fun q : ℝ × ℝ × ℝ => Y q.1 q.2)
    (hG : ContDiff ℝ 1 G) (hflow : ∀ τ p, HasDerivAt (fun r => Y r p) (-G (Y τ p)) τ)
    (hL : 0 ≤ L) {R : Set (ℝ × ℝ)} (hR : IsCompact R) {S : ℝ} (hS : 0 ≤ S)
    (hskew : ∀ τ ∈ Icc 0 S, ∀ p ∈ R, ∀ e v : E, ‖e‖ = 1 → ‖v‖ = 1 → ⟪e, v⟫ = 0 →
      W (fderiv ℝ G (Y τ p)) e v ^ 2 ≤ L * T (fderiv ℝ G (Y τ p)) e v) :
    ∫ τ in 0..S, (∫ p in R, W (fderiv ℝ G (Y τ p)) (fderiv ℝ (Y τ) p (0, 1))
        (fderiv ℝ (Y τ) p (1, 0))) ^ 2 ≤ L / 2 * surfaceArea (Y 0) R ^ 2
```

### `periodic_const_of_transport`

**Section 2.2, Theorem 1(1) for a smooth field.** Conditional: a jointly C² family Y with ∂Y/∂τ = −G(Y) that starts at the cone over the orbit is assumed. If G is C¹ with W² ≤ L·T for DG on every plane at every point, then every periodic solution of γ′ = −G(γ) is constant. No smoothing is needed for a C¹ field; the hypothesis forces the cone, hence γ, to be C².

```lean
theorem periodic_const_of_transport {P : ℝ} {γ : ℝ → E} {x₀ : E} (hG : ContDiff ℝ 1 G)
    (hL : 0 ≤ L)
    (hskew : ∀ x e v : E, ‖e‖ = 1 → ‖v‖ = 1 → ⟪e, v⟫ = 0 →
      W (fderiv ℝ G x) e v ^ 2 ≤ L * T (fderiv ℝ G x) e v)
    (hP : 0 < P) (hγ : ∀ t, HasDerivAt γ (-G (γ t)) t) (hper : ∀ t, γ (t + P) = γ t)
    (hY : ContDiff ℝ 2 fun q : ℝ × ℝ × ℝ => Y q.1 q.2)
    (hflow : ∀ τ p, HasDerivAt (fun r => Y r p) (-G (Y τ p)) τ)
    (hcone : ∀ p, Y 0 p = coneMap x₀ γ p) (t : ℝ) : γ t = γ 0
```

### `periodic_const_of_flow`

**Section 2.2, Theorem 1(1) for a smooth field.** Conditional: a jointly C² global flow Φ of −G is assumed. If G is C¹ with W² ≤ L·T for DG on every plane at every point, then every periodic solution of γ′ = −G(γ) is constant. The transported family is Φ applied to the cone with apex γ(0).

```lean
theorem periodic_const_of_flow {G : E → E} {L P : ℝ} {γ : ℝ → E} {Φ : ℝ → E → E}
    (hG : ContDiff ℝ 1 G) (hL : 0 ≤ L)
    (hskew : ∀ x e v : E, ‖e‖ = 1 → ‖v‖ = 1 → ⟪e, v⟫ = 0 →
      W (fderiv ℝ G x) e v ^ 2 ≤ L * T (fderiv ℝ G x) e v)
    (hP : 0 < P) (hγ : ∀ t, HasDerivAt γ (-G (γ t)) t) (hper : ∀ t, γ (t + P) = γ t)
    (hΦ : ContDiff ℝ 2 fun q : ℝ × E => Φ q.1 q.2)
    (hflow : ∀ τ x, HasDerivAt (fun r => Φ r x) (-G (Φ τ x)) τ) (hΦ0 : ∀ x, Φ 0 x = x)
    (t : ℝ) : γ t = γ 0
```

### `mollify_average`

**Section 2.2, proof of Theorem 1(1), Jensen's inequality for the mollified field.** If w² ≤ L·t almost everywhere where a nonnegative weight ρ of unit mass does not vanish, then (∫ρw)² ≤ L·∫ρt. Lean states it for any measure space, with ρw, ρw² and ρt integrable.

```lean
theorem mollify_average {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {ρ w t : Ω → ℝ} {L : ℝ}
    (hρ : ∀ a, 0 ≤ ρ a) (h1 : ∫ a, ρ a ∂ν = 1) (hw : Integrable (fun a => ρ a * w a) ν)
    (hw2 : Integrable (fun a => ρ a * w a ^ 2) ν) (ht : Integrable (fun a => ρ a * t a) ν)
    (h : ∀ᵐ a ∂ν, ρ a ≠ 0 → w a ^ 2 ≤ L * t a) :
    (∫ a, ρ a * w a ∂ν) ^ 2 ≤ L * ∫ a, ρ a * t a ∂ν
```

### `mollify_weight`

**Section 2.2, proof of Theorem 1(1), the mollifier.** For every ε > 0 there is a smooth nonnegative weight of unit mass, with compact support, vanishing outside the ball of radius ε.

```lean
theorem mollify_weight {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : E → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ (∀ y, 0 ≤ φ y) ∧ ∫ y, φ y ∂μ = 1 ∧
      ∀ y, ε < ‖y‖ → φ y = 0
```

### `mollify_contDiff`

**Section 2.2, proof of Theorem 1(1), smoothness of G_ε.** The mollification of a continuous field by a smooth compactly supported weight is smooth.

```lean
theorem mollify_contDiff (hG : Continuous G) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ContDiff ℝ ∞ (mollify μ φ G)
```

### `mollify_hasFDerivAt`

**Section 2.2, proof of Theorem 1(1), the derivative of G_ε.** For a Lipschitz field G the derivative of the mollified field at every point is the weighted average of the almost-everywhere derivative of G. This replaces the paper's remark that the weak derivative of a locally Lipschitz function is its almost-everywhere derivative; Lean uses Rademacher's theorem and dominated differentiation, with G globally Lipschitz.

```lean
theorem mollify_hasFDerivAt (hG : LipschitzWith k G) (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (x : E) :
    Integrable (fun y => φ y • fderiv ℝ G (x - y)) μ ∧
      HasFDerivAt (mollify μ φ G) (∫ y, φ y • fderiv ℝ G (x - y) ∂μ) x
```

### `mollify_skew`

**Section 2.2, proof of Theorem 1(1), equation (3) everywhere for G_ε.** If W² ≤ L·T holds for DG at almost every point of a set s, then it holds for the derivative of the mollified field at every point x such that x − y ∈ s for all y in the support of the weight. Lean assumes G globally Lipschitz.

```lean
theorem mollify_skew (hG : LipschitzWith k G) (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hφ0 : ∀ y, 0 ≤ φ y) (hφ1 : ∫ y, φ y ∂μ = 1) {L : ℝ} {s : Set E}
    (h : ∀ᵐ x ∂μ, x ∈ s → ∀ e v : E, ‖e‖ = 1 → ‖v‖ = 1 → ⟪e, v⟫ = 0 →
      W (fderiv ℝ G x) e v ^ 2 ≤ L * T (fderiv ℝ G x) e v)
    {x : E} (hx : ∀ y, φ y ≠ 0 → x - y ∈ s) {e v : E} (he : ‖e‖ = 1) (hv : ‖v‖ = 1)
    (ho : ⟪e, v⟫ = 0) :
    W (fderiv ℝ (mollify μ φ G) x) e v ^ 2 ≤ L * T (fderiv ℝ (mollify μ φ G) x) e v
```

### `mollify_lipschitz`

**Section 2.2, proof of Theorem 1(1), the Lipschitz constant of G_ε.** Mollification by a nonnegative weight of unit mass does not increase the Lipschitz constant. Finite dimension is not needed.

```lean
theorem mollify_lipschitz (hG : LipschitzWith k G) (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (hφ0 : ∀ y, 0 ≤ φ y) (hφ1 : ∫ y, φ y ∂μ = 1) :
    LipschitzWith k (mollify μ φ G)
```

### `mollify_dist`

**Section 2.2, proof of Theorem 1(1), uniform convergence G_ε → G.** For a weight supported in the ball of radius ε, the mollified field is within k·ε of a k-Lipschitz field at every point.

```lean
theorem mollify_dist (hG : LipschitzWith k G) (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hφ0 : ∀ y, 0 ≤ φ y) (hφ1 : ∫ y, φ y ∂μ = 1) {ε : ℝ} (hsupp : ∀ y, ε < ‖y‖ → φ y = 0)
    (x : E) : ‖mollify μ φ G x - G x‖ ≤ k * ε
```

### `periodic_pairing_bound`

**Section 2.2, proof of Theorem 1(1), the integration by parts in the limit of I_ε.** For a P-periodic M-Lipschitz function h and a P-periodic C¹ function w with ‖w‖ ≤ δ, |∫₀ᴾ ⟨h, w′⟩| ≤ M·δ·P. Lean avoids differentiating h: it compares the integral with its translates and passes to the limit of difference quotients.

```lean
theorem periodic_pairing_bound {h w w' : ℝ → E} {M δ P : ℝ} (hP : 0 ≤ P) (hM : 0 ≤ M)
    (hh : ∀ s t, ‖h s - h t‖ ≤ M * |s - t|) (hhP : ∀ t, h (t + P) = h t)
    (hw : ∀ t, HasDerivAt w (w' t) t) (hw' : Continuous w') (hwP : ∀ t, w (t + P) = w t)
    (hδ : ∀ t, ‖w t‖ ≤ δ) : |∫ t in 0..P, ⟪h t, w' t⟫| ≤ M * δ * P
```

### `periodic_smoothing`

**Section 2.2, proof of Theorem 1(1), regularity of the cone.** A periodic C¹ curve with speed at most V has, for every h > 0, a C² approximation with the same period, within V·h of the curve, with speed at most V, and contained in every closed convex set that contains the curve: the moving average over a window of length h. This step is not in the paper, which applies Stokes' theorem to C¹ maps by approximation; E is complete here.

```lean
theorem periodic_smoothing [CompleteSpace E] {γ γ' : ℝ → E} {P V h : ℝ}
    (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : Continuous γ') (hper : ∀ t, γ (t + P) = γ t)
    (hV : ∀ t, ‖γ' t‖ ≤ V) (hh : 0 < h) :
    ∃ c : ℝ → E, ContDiff ℝ 2 c ∧ (∀ t, c (t + P) = c t) ∧ (∀ t, ‖c t - γ t‖ ≤ V * h) ∧
      (∀ t, ‖deriv c t‖ ≤ V) ∧
      ∀ s : Set E, Convex ℝ s → IsClosed s → (∀ t, γ t ∈ s) → ∀ t, c t ∈ s
```

### `orbit_ball_invariant`

**Section 2.2, proof of Theorem 1(1), the ball B with −G inward on its boundary.** If ⟨x, F(x)⟩ > 0 on the sphere of radius r, a solution of y′ = −F(y) that starts in the closed ball of radius r stays in it for all positive times. No regularity of F is assumed.

```lean
theorem orbit_ball_invariant {F : E → E} {y : ℝ → E} {r : ℝ}
    (hin : ∀ x, ‖x‖ = r → 0 < ⟪x, F x⟫) (hy : ∀ t, HasDerivAt y (-F (y t)) t)
    (h0 : ‖y 0‖ ≤ r) {τ : ℝ} (hτ : 0 ≤ τ) : ‖y τ‖ ≤ r
```

### `transport_circulation_close`

**Section 2.2, proof of Theorem 1(1), the limit of I_ε(τ).** Conditional: Y is a given jointly C² family with ∂Y/∂τ = −F(Y) starting at the cone over c. For a k-Lipschitz field G with periodic orbit γ of speed at most V, a C¹ k-Lipschitz field F within ε of G, and a closed C² curve c within δ of γ with speed at most V, the circulation of F along the transported outer edge differs from the circulation of G along γ by an explicit multiple of ε and δ for times in [0,S]. The paper states the limit; Lean gives the bound, by Grönwall's inequality for the curves and their tangents and `periodic_pairing_bound`.

```lean
theorem transport_circulation_close {G F : E → E} {k : ℝ≥0} {P S V ε δ : ℝ} {γ c : ℝ → E}
    {x₀ : E} {Y : ℝ → ℝ × ℝ → E} (hG : LipschitzWith k G) (hP : 0 ≤ P)
    (hγ : ∀ t, HasDerivAt γ (-G (γ t)) t) (hper : ∀ t, γ (t + P) = γ t)
    (hVγ : ∀ t, ‖G (γ t)‖ ≤ V) (hF : ContDiff ℝ 1 F) (hFk : LipschitzWith k F)
    (hFG : ∀ x, ‖F x - G x‖ ≤ ε) (hc : ContDiff ℝ 2 c) (hcP : ∀ t, c (t + P) = c t)
    (hcγ : ∀ t, ‖c t - γ t‖ ≤ δ) (hVc : ∀ t, ‖deriv c t‖ ≤ V)
    (hY : ContDiff ℝ 2 fun q : ℝ × ℝ × ℝ => Y q.1 q.2)
    (hflow : ∀ τ p, HasDerivAt (fun r => Y r p) (-F (Y τ p)) τ)
    (hcone : ∀ p, Y 0 p = coneMap x₀ c p) {τ : ℝ} (hτ : τ ∈ Icc 0 S) :
    |(∫ s in 0..P, ⟪F (Y τ (1, s)), fderiv ℝ (Y τ) (1, s) (0, 1)⟫) -
        ∫ s in 0..P, ⟪G (γ s), deriv γ s⟫| ≤
      P * ((ε + k * ((δ + ε * S) * Real.exp (k * S))) * (V * Real.exp (k * S)) +
        k * V * ((δ + ε * S) * Real.exp (k * S)))
```

### `periodic_const_of_approx`

**Section 2.2, Theorem 1(1) by approximation.** Conditional: for every η > 0 a C¹ k-Lipschitz field F within η of G is assumed, with W² ≤ L·T for DF at the points of a closed convex set s and with a jointly C² global flow that maps s into itself for positive times. Then every periodic solution of γ′ = −G(γ) inside s is constant, for a globally k-Lipschitz field G. This is the paper's limiting argument with the set s in place of the ball B; E is complete, not necessarily finite-dimensional.

```lean
theorem periodic_const_of_approx [CompleteSpace E] {G : E → E} {k : ℝ≥0} {L P : ℝ} {γ : ℝ → E}
    {s : Set E} (hG : LipschitzWith k G) (hL : 0 ≤ L) (hs : Convex ℝ s) (hsc : IsClosed s)
    (happrox : ∀ η : ℝ, 0 < η → ∃ (F : E → E) (Φ : ℝ → E → E), ContDiff ℝ 1 F ∧
      LipschitzWith k F ∧ (∀ x, ‖F x - G x‖ ≤ η) ∧
      (∀ x ∈ s, ∀ e v : E, ‖e‖ = 1 → ‖v‖ = 1 → ⟪e, v⟫ = 0 →
        W (fderiv ℝ F x) e v ^ 2 ≤ L * T (fderiv ℝ F x) e v) ∧
      ContDiff ℝ 2 (fun q : ℝ × E => Φ q.1 q.2) ∧
      (∀ τ x, HasDerivAt (fun r => Φ r x) (-F (Φ τ x)) τ) ∧ (∀ x, Φ 0 x = x) ∧
      ∀ x ∈ s, ∀ τ, 0 ≤ τ → Φ τ x ∈ s)
    (hP : 0 < P) (hγ : ∀ t, HasDerivAt γ (-G (γ t)) t) (hper : ∀ t, γ (t + P) = γ t)
    (hγs : ∀ t, γ t ∈ s) (t : ℝ) : γ t = γ 0
```

### `periodic_const_of_smooth_flows`

**Section 2.2, Theorem 1(1) for a Lipschitz field with equation (3) almost everywhere.** Conditional: every smooth k-Lipschitz field on E is assumed to have a jointly C² global flow. If G is globally k-Lipschitz with W² ≤ L·T for DG on every plane at almost every point of E, then every periodic solution of γ′ = −G(γ) is constant. Compared with the paper, the hypotheses are global and no ball is used.

```lean
theorem periodic_const_of_smooth_flows [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {G : E → E} {k : ℝ≥0} {L P : ℝ} {γ : ℝ → E} (hG : LipschitzWith k G)
    (hL : 0 ≤ L)
    (hskew : ∀ᵐ x ∂μ, ∀ e v : E, ‖e‖ = 1 → ‖v‖ = 1 → ⟪e, v⟫ = 0 →
      W (fderiv ℝ G x) e v ^ 2 ≤ L * T (fderiv ℝ G x) e v)
    (hflows : ∀ F : E → E, ContDiff ℝ ∞ F → LipschitzWith k F → ∃ Φ : ℝ → E → E,
      ContDiff ℝ 2 (fun q : ℝ × E => Φ q.1 q.2) ∧
      (∀ τ x, HasDerivAt (fun r => Φ r x) (-F (Φ τ x)) τ) ∧ ∀ x, Φ 0 x = x)
    (hP : 0 < P) (hγ : ∀ t, HasDerivAt γ (-G (γ t)) t) (hper : ∀ t, γ (t + P) = γ t) (t : ℝ) :
    γ t = γ 0
```

### `periodic_ball_const_of_smooth_flows`

**Section 2.2, Theorem 1(1) on the balls B ⊂ B′.** Conditional: every smooth k-Lipschitz field on E is assumed to have a jointly C² global flow. Let G be globally k-Lipschitz, pointing strictly outward on the sphere of radius r (so −G points inward), with W² ≤ L·T for DG at almost every point of the open ball of radius R > r. Then every periodic solution of γ′ = −G(γ) inside the closed ball of radius r is constant. The mollified fields keep the outward property, so their flows preserve the ball, and equation (3) is used only inside it; the balls are centred at 0.

```lean
theorem periodic_ball_const_of_smooth_flows [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {G : E → E} {k : ℝ≥0} {L P r R : ℝ} {γ : ℝ → E}
    (hG : LipschitzWith k G) (hL : 0 ≤ L) (hrR : r < R)
    (hskew : ∀ᵐ x ∂μ, ‖x‖ < R → ∀ e v : E, ‖e‖ = 1 → ‖v‖ = 1 → ⟪e, v⟫ = 0 →
      W (fderiv ℝ G x) e v ^ 2 ≤ L * T (fderiv ℝ G x) e v)
    (hin : ∀ x, ‖x‖ = r → 0 < ⟪x, G x⟫)
    (hflows : ∀ F : E → E, ContDiff ℝ ∞ F → LipschitzWith k F → ∃ Φ : ℝ → E → E,
      ContDiff ℝ 2 (fun q : ℝ × E => Φ q.1 q.2) ∧
      (∀ τ x, HasDerivAt (fun r => Φ r x) (-F (Φ τ x)) τ) ∧ ∀ x, Φ 0 x = x)
    (hP : 0 < P) (hγ : ∀ t, HasDerivAt γ (-G (γ t)) t) (hper : ∀ t, γ (t + P) = γ t)
    (hγr : ∀ t, ‖γ t‖ ≤ r) (t : ℝ) : γ t = γ 0
```

### `periodic_clipped_const_of_smooth_flows`

**Theorem 1(1), for the clipped flow of equation (1).** Conditional: every smooth globally Lipschitz field on E is assumed to have a jointly C² global flow. For C² losses on a finite-dimensional space with Hessians bounded below by aᵢ > 0 and pointwise bounds mᵢ(x) ≤ Hᵢ(x) ≤ Mᵢ(x), if Mᵢ(x)/mᵢ(x) ≤ K∗ everywhere or the dimension is at most 2, every periodic solution of equation (1) is constant. The losses, weights (pᵢ ≥ 0, sum 1) and threshold are those of the paper, with the pointwise ratio bound in place of K ≤ K∗. Inside the proof the field is composed with the projection onto a large ball, which makes it globally Lipschitz without changing it near the orbit, and `periodic_ball_const_of_smooth_flows` is applied with the inward ball of `inward_field`.

```lean
theorem periodic_clipped_const_of_smooth_flows {ι : Type*} [Fintype ι] {p : ι → ℝ}
    {f : ι → E → ℝ} {a : ι → ℝ} {m M : ι → E → ℝ} {c P : ℝ} {γ : ℝ → E}
    (hc : 0 < c) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (hf : ∀ i, ContDiff ℝ 2 (f i))
    (ha : ∀ i, 0 < a i)
    (hconv : ∀ i x v, a i * ⟪v, v⟫ ≤ fderiv ℝ (fderiv ℝ (f i)) x v v)
    (hlo : ∀ i x v, m i x * ⟪v, v⟫ ≤ fderiv ℝ (fderiv ℝ (f i)) x v v)
    (hhi : ∀ i x v, fderiv ℝ (fderiv ℝ (f i)) x v v ≤ M i x * ⟪v, v⟫)
    (hm : ∀ i x, 0 < m i x) (hmM : ∀ i x, m i x ≤ M i x)
    (hK : (∀ i x, M i x / m i x ≤ K) ∨ finrank ℝ E ≤ 2)
    (hflows : ∀ (k : ℝ≥0) (F : E → E), ContDiff ℝ ∞ F → LipschitzWith k F → ∃ Φ : ℝ → E → E,
      ContDiff ℝ 2 (fun q : ℝ × E => Φ q.1 q.2) ∧
      (∀ τ x, HasDerivAt (fun r => Φ r x) (-F (Φ τ x)) τ) ∧ ∀ x, Φ 0 x = x)
    (hP : 0 < P)
    (hγ : ∀ t, HasDerivAt γ (-weightedField p c (fun i => gradient (f i)) (γ t)) t)
    (hper : ∀ t, γ (t + P) = γ t) (t : ℝ) : γ t = γ 0
```

## Analytic remainders and normalized drifts

[Clipping.Remainder](Clipping/Remainder.lean), [Clipping.RemainderField](Clipping/RemainderField.lean), [Clipping.RemainderDrift](Clipping/RemainderDrift.lean)

Here x,y are the horizontal components of a unit direction p = (x,y,0) and q = (y,−x,0) is its clockwise quarter turn. The function `complexField v₁ v₂ x y η s` is the complex extension of v·F_η(ηsp) for v = (v₁,v₂,0), built from the bilinear products of the complex gradient and `Complex.sqrt`, the principal square root. A jet is a third-order expansion in η at 0 with remainder O(η⁴), for fixed complex s. The functions `driftP` and `driftQ` are P and Q of Proposition 3, defined from `unitField`. Every statement is unconditional. The drift statements assume exactly 0 < η ≤ 10⁻¹⁰, x²+y² = 1 and 1/5 ≤ s ≤ 1. Three scope notes apply. The complex extension is built for points of the horizontal plane only, which is all that Proposition 3 uses. The low-order coefficients of the two numerators come from the binomial expansion of the complex field with its remainder, not from `linearization` or `radialPoly`. The derivatives in the drift statements are taken in the real variable s, and ∂_ℓ for ℓ = log s is s times that derivative.

```lean
def jet_approx (f : ℂ → ℂ) (c₀ c₁ c₂ c₃ : ℂ) : Prop :=
  (fun η => f η - (c₀ + c₁ * η + c₂ * η^2 + c₃ * η^3)) =O[𝓝 0] fun η : ℂ => η^4
def planeDir (x y : ℝ) : Coord := ![x, y, 0]
def planeTurn (x y : ℝ) : Coord := planeDir y (-x)
def complexFieldNum (v₁ v₂ w₁ w₂ : ℝ) (η s : ℂ) : ℂ :=
  ((a / Real.sqrt D : ℝ) : ℂ) * v₁ +
    η * s * (v₁ * (((a : ℂ)^2 - 1) * w₁ + η * w₂) + v₂ * (η * w₁ + (1 - η^2) * w₂))
def complexFieldGap (w₁ w₂ : ℝ) (η s : ℂ) : ℂ :=
  2 * η * s * ((a / Real.sqrt D : ℝ) : ℂ) * ((D : ℂ) * w₁ + η * w₂) +
    (η * s)^2 * ((((a : ℂ)^2 - 1) * w₁ + η * w₂)^2 + (η * w₁ + (1 - η^2) * w₂)^2 +
      (2 * (a : ℂ) * w₁)^2)
def complexFieldTerm (v₁ v₂ w₁ w₂ : ℝ) (η s : ℂ) : ℂ :=
  complexFieldNum v₁ v₂ w₁ w₂ η s / Complex.sqrt (1 + complexFieldGap w₁ w₂ η s)
def complexField (v₁ v₂ x y : ℝ) (η s : ℂ) : ℂ :=
  -(1 / 4) * (complexFieldTerm v₁ v₂ x y η s + complexFieldTerm v₂ (-v₁) y (-x) η s +
    complexFieldTerm (-v₁) (-v₂) (-x) (-y) η s + complexFieldTerm (-v₂) v₁ (-y) x η s)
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
def driftP (x y η s : ℝ) : ℝ :=
  planeDir x y ⬝ᵥ unitField η ((η * s) • planeDir x y) / (s * η^3)
def driftQ (x y η s : ℝ) : ℝ :=
  planeTurn x y ⬝ᵥ unitField η ((η * s) • planeDir x y) / (s * η^2)
```

### `jet_polynomial`

**Section 3.3, proof of Proposition 3.** A cubic polynomial plus η⁴ times a function continuous at 0 has that cubic as its jet. Auxiliary step for reading off the leading terms of the two numerators.

```lean
theorem jet_polynomial {f h : ℂ → ℂ} {c₀ c₁ c₂ c₃ : ℂ} (hh : ContinuousAt h 0)
    (hf : ∀ η, f η = c₀ + c₁ * η + c₂ * η^2 + c₃ * η^3 + η^4 * h η) :
    jet_approx f c₀ c₁ c₂ c₃
```

### `jet_mul`

**Section 3.3, proof of Proposition 3.** The jet of a product is the truncated product of the jets. Auxiliary step, with no hypotheses beyond the two jets.

```lean
theorem jet_mul {f g : ℂ → ℂ} {c₀ c₁ c₂ c₃ d₀ d₁ d₂ d₃ : ℂ}
    (hf : jet_approx f c₀ c₁ c₂ c₃) (hg : jet_approx g d₀ d₁ d₂ d₃) :
    jet_approx (fun η => f η * g η) (c₀ * d₀) (c₀ * d₁ + c₁ * d₀)
      (c₀ * d₂ + c₁ * d₁ + c₂ * d₀) (c₀ * d₃ + c₁ * d₂ + c₂ * d₁ + c₃ * d₀)
```

### `jet_unique`

**Section 3.3, proof of Proposition 3.** A function has at most one third-order jet at 0. This is the uniqueness of Taylor coefficients that the paper uses when it says the numerators begin at sη³P₀ and sη²Q₀.

```lean
theorem jet_unique {f : ℂ → ℂ} {c₀ c₁ c₂ c₃ d₀ d₁ d₂ d₃ : ℂ}
    (hc : jet_approx f c₀ c₁ c₂ c₃) (hd : jet_approx f d₀ d₁ d₂ d₃) :
    c₀ = d₀ ∧ c₁ = d₁ ∧ c₂ = d₂ ∧ c₃ = d₃
```

### `binom_jet`

**Section 3.2, binomial expansion before equation (7).** (1+z)^(−1/2) = 1 − z/2 + 3z²/8 − 5z³/16 + O(z⁴) for the principal square root, composed with any z(η) that vanishes at η = 0 and has a jet. The remainder is controlled analytically here, not by truncation.

```lean
theorem binom_jet {z : ℂ → ℂ} {z₁ z₂ z₃ : ℂ} (hz : jet_approx z 0 z₁ z₂ z₃) :
    jet_approx (fun η => (Complex.sqrt (1 + z η))⁻¹) 1 (-z₁ / 2)
      (-z₂ / 2 + 3 * z₁^2 / 8) (-z₃ / 2 + 3 * z₁ * z₂ / 4 - 5 * z₁^3 / 16)
```

### `cauchy_series`

**Section 3.3, Cauchy estimate in the proof of Proposition 3.** A function holomorphic at every point of the closed disc |η| ≤ 1/48 and bounded by 3 there is the sum of a power series on the open disc whose degree n coefficient is at most 3·48ⁿ in norm.

```lean
theorem cauchy_series {f : ℂ → ℂ} (hd : ∀ z : ℂ, ‖z‖ ≤ 1 / 48 → DifferentiableAt ℂ f z)
    (hb : ∀ z : ℂ, ‖z‖ ≤ 1 / 48 → ‖f z‖ ≤ 3) :
    ∃ b : ℕ → ℂ, (∀ n, ‖b n‖ ≤ 3 * 48^n) ∧
      ∀ z : ℂ, ‖z‖ < 1 / 48 → HasSum (fun n => b n * z^n) (f z)
```

### `series_jet`

**Section 3.3, proof of Proposition 3.** A power series with the Cauchy coefficient bounds has the jet given by its first four coefficients. Together with `jet_unique` this identifies those coefficients.

```lean
theorem series_jet {f : ℂ → ℂ} {b : ℕ → ℂ} (hb : ∀ n, ‖b n‖ ≤ 3 * 48^n)
    (hs : ∀ z : ℂ, ‖z‖ < 1 / 48 → HasSum (fun n => b n * z^n) (f z)) :
    jet_approx f (b 0) (b 1) (b 2) (b 3)
```

### `tail_bound`

**Section 3.3, Taylor tails in the proof of Proposition 3.** For a function holomorphic and bounded by 3 on |η| ≤ 1/48 with a known jet, the tail after degree 2 is at most η²E₃ and the tail after degree 3 is at most η³E₄, for real 0 ≤ η ≤ 10⁻¹⁰. This supplies the coefficient bounds assumed in `taylor_tail`.

```lean
theorem tail_bound {f : ℂ → ℂ} (hd : ∀ z : ℂ, ‖z‖ ≤ 1 / 48 → DifferentiableAt ℂ f z)
    (hb : ∀ z : ℂ, ‖z‖ ≤ 1 / 48 → ‖f z‖ ≤ 3) {c₀ c₁ c₂ c₃ : ℂ}
    (hj : jet_approx f c₀ c₁ c₂ c₃) {η : ℝ} (hη : 0 ≤ η) (hc : η ≤ cap) :
    ‖f η - (c₀ + c₁ * η + c₂ * η^2)‖ ≤ η^2 * err 3 η ∧
    ‖f η - (c₀ + c₁ * η + c₂ * η^2 + c₃ * η^3)‖ ≤ η^3 * err 4 η
```

### `remainder_division`

**Section 3.3, logarithmic derivative estimates in the proof of Proposition 3.** If t·b(t) extends to a function G holomorphic and bounded by E on |s| ≤ 6/5, then on 1/5 ≤ s ≤ 1 one has |b| ≤ 5E, b is differentiable and |s·b′| ≤ 10E. The derivative bound is Cauchy's estimate on the disc of radius 1/5 followed by `product_error`.

```lean
theorem remainder_division {G : ℂ → ℂ} {E : ℝ}
    (hd : ∀ z : ℂ, ‖z‖ ≤ 6 / 5 → DifferentiableAt ℂ G z)
    (hb : ∀ z : ℂ, ‖z‖ ≤ 6 / 5 → ‖G z‖ ≤ E) {b : ℝ → ℝ}
    (hG : ∀ t : ℝ, 0 < t → t < 6 / 5 → t * b t = (G t).re) {s : ℝ}
    (hs : 1 / 5 ≤ s) (hs' : s ≤ 1) :
    |b s| ≤ 5 * E ∧ ∃ d, HasDerivAt b d s ∧ |s * d| ≤ 10 * E
```

### `branch_gradient`

**Section 3.3, complex extension in the proof of Proposition 3.** For the complexified seed u and g = u + ηs·H_η w, with H_η the complex matrix `extensionH η`, one has ‖u‖ = 1, u⊤u = 1, v⊤g = `complexFieldNum` and g⊤g = 1 + `complexFieldGap`. The products are bilinear, without conjugation, and the identities hold for all complex η and s.

```lean
theorem branch_gradient (v₁ v₂ w₁ w₂ : ℝ) (η s : ℂ) :
    let u : V ℂ := toLp 2 ![((a / Real.sqrt D : ℝ) : ℂ), 0, ((1 / Real.sqrt D : ℝ) : ℂ)]
    let g := gradient η u ((η * s) • (toLp 2 ![(w₁ : ℂ), (w₂ : ℂ), 0] : V ℂ))
    ‖u‖ = 1 ∧ u.ofLp ⬝ᵥ u.ofLp = 1 ∧
    ![(v₁ : ℂ), (v₂ : ℂ), 0] ⬝ᵥ g.ofLp = complexFieldNum v₁ v₂ w₁ w₂ η s ∧
    g.ofLp ⬝ᵥ g.ofLp = 1 + complexFieldGap w₁ w₂ η s
```

### `branch_bound`

**Section 3.3, complex norm estimates in the proof of Proposition 3.** For |η| ≤ 1/48 and |s| ≤ 6/5, |g⊤g − 1| < 1 and each component of g/√(g⊤g) along a unit direction is smaller than 3. Lean assumes v and w are real unit vectors in the plane and uses `complex_deviation` and `complex_normalization`.

```lean
theorem branch_bound {v₁ v₂ w₁ w₂ : ℝ} {η s : ℂ} (hv : v₁^2 + v₂^2 = 1)
    (hw : w₁^2 + w₂^2 = 1) (hη : ‖η‖ ≤ 1 / 48) (hs : ‖s‖ ≤ 6 / 5) :
    ‖complexFieldGap w₁ w₂ η s‖ < 1 ∧ ‖complexFieldTerm v₁ v₂ w₁ w₂ η s‖ < 3
```

### `holo_term`

**Section 3.3, complex extension in the proof of Proposition 3.** Where |g⊤g − 1| < 1 the principal branch is holomorphic, so each normalized component is complex differentiable in η and in s at that point.

```lean
theorem holo_term (v₁ v₂ : ℝ) {w₁ w₂ : ℝ} {η s : ℂ}
    (hg : ‖complexFieldGap w₁ w₂ η s‖ < 1) :
    DifferentiableAt ℂ (fun z => complexFieldTerm v₁ v₂ w₁ w₂ z s) η ∧
    DifferentiableAt ℂ (fun z => complexFieldTerm v₁ v₂ w₁ w₂ η z) s
```

### `holo_field`

**Section 3.3, complex extension in the proof of Proposition 3.** On the closed polydisc |η| ≤ 1/48, |s| ≤ 6/5 the extended component is bounded by 3 and complex differentiable in each variable. Lean assumes v and p are real unit vectors in the plane.

```lean
theorem holo_field {v₁ v₂ x y : ℝ} {η s : ℂ} (hv : v₁^2 + v₂^2 = 1) (hu : x^2 + y^2 = 1)
    (hη : ‖η‖ ≤ 1 / 48) (hs : ‖s‖ ≤ 6 / 5) :
    ‖complexField v₁ v₂ x y η s‖ ≤ 3 ∧
    DifferentiableAt ℂ (fun z => complexField v₁ v₂ x y z s) η ∧
    DifferentiableAt ℂ (fun z => complexField v₁ v₂ x y η z) s
```

### `complexField_real`

**Section 3.3, complex extension in the proof of Proposition 3.** For real η and s the extension equals v⊤F_η(ηsp), with F_η the field `unitField` summed over the eight frames. No hypotheses: the identity also holds where a gradient vanishes, since both sides then use the value 0.

```lean
theorem complexField_real (v₁ v₂ x y η s : ℝ) :
    complexField v₁ v₂ x y η s =
      ((planeDir v₁ v₂ ⬝ᵥ unitField η ((η * s) • planeDir x y) : ℝ) : ℂ)
```

### `jet_term`

**Section 3.2, cubic expansion before equation (7), and Section 3.3, proof of Proposition 3.** Third-order expansion in η of one normalized component, for every complex s and every pair of real planar vectors. The coefficients in `complexFieldJet` are those of the displayed binomial expansion, now with η inside H_η and with the remainder O(η⁴) proved.

```lean
theorem jet_term (v₁ v₂ w₁ w₂ : ℝ) (s : ℂ) :
    jet_approx (fun η => complexFieldTerm v₁ v₂ w₁ w₂ η s) (complexFieldJet v₁ v₂ w₁ w₂ s 0)
      (complexFieldJet v₁ v₂ w₁ w₂ s 1) (complexFieldJet v₁ v₂ w₁ w₂ s 2)
      (complexFieldJet v₁ v₂ w₁ w₂ s 3)
```

### `jet_radial`

**Section 3.3, proof of Proposition 3, using equations (6) and (7).** The radial numerator p⊤F_η(ηsp) has no terms of degree 0, 1, 2 in η and its degree 3 coefficient is s(1/2 − C(p)s²) = sP₀. Lean assumes x²+y² = 1 and allows every complex s. The cubic part uses `cubic_average`. The lower-order parts are computed from the expansion and not from `linearization`.

```lean
theorem jet_radial {x y : ℝ} (hu : x^2 + y^2 = 1) (s : ℂ) :
    jet_approx (fun η => complexField x y x y η s) 0 0 0
      (s * (1 / 2 - damping x y * s^2))
```

### `jet_angular`

**Section 3.3, proof of Proposition 3, using equation (6).** The angular numerator q⊤F_η(ηsp) has no terms of degree 0, 1 in η and its degree 2 coefficient is sω = sQ₀. The degree 3 coefficient exists and is left unspecified. Lean assumes x²+y² = 1.

```lean
theorem jet_angular {x y : ℝ} (hu : x^2 + y^2 = 1) (s : ℂ) :
    ∃ c, jet_approx (fun η => complexField y (-x) x y η s) 0 0 (s * omega) c
```

### `remainder_tails`

**Section 3.3, Taylor tails in the proof of Proposition 3.** |s(P−P₀)| ≤ E₄ and |s(Q−Q₀)| ≤ E₃, stated before division by η³ and η², for every complex s with |s| ≤ 6/5 and real 0 ≤ η ≤ 10⁻¹⁰. The left sides are the extensions through s = 0 used in the paper.

```lean
theorem remainder_tails {x y η : ℝ} (hη : 0 ≤ η) (hc : η ≤ cap) (hu : x^2 + y^2 = 1) {s : ℂ}
    (hs : ‖s‖ ≤ 6 / 5) :
    ‖complexField x y x y η s - s * (1 / 2 - damping x y * s^2) * η^3‖ ≤ η^3 * err 4 η ∧
    ‖complexField y (-x) x y η s - s * omega * η^2‖ ≤ η^2 * err 3 η
```

### `drift_radial`

**Section 3.3, proof of Proposition 3.** |P−P₀| ≤ 5E₄, P is differentiable in s, and |s∂ₛP + 2C(p)s²| ≤ 10E₄, which is |∂_ℓ(P−P₀)| ≤ 10E₄ for ℓ = log s. Hypotheses as in the paper. These are the error hypotheses of `radial_signs` and `contraction_sign`, now proved.

```lean
theorem drift_radial {x y η s : ℝ} (hη : 0 < η) (hc : η ≤ cap) (hu : x^2 + y^2 = 1)
    (hs : 1 / 5 ≤ s) (hs' : s ≤ 1) :
    |driftP x y η s - (1 / 2 - damping x y * s^2)| ≤ 5 * err 4 η ∧
    DifferentiableAt ℝ (driftP x y η) s ∧
    |s * deriv (driftP x y η) s + 2 * damping x y * s^2| ≤ 10 * err 4 η
```

### `drift_angular`

**Section 3.3, proof of Proposition 3.** |Q−Q₀| ≤ 5E₃, Q is differentiable in s, and |s∂ₛQ| ≤ 10E₃, which is |∂_ℓ(Q−Q₀)| ≤ 10E₃. Hypotheses as in the paper.

```lean
theorem drift_angular {x y η s : ℝ} (hη : 0 < η) (hc : η ≤ cap) (hu : x^2 + y^2 = 1)
    (hs : 1 / 5 ≤ s) (hs' : s ≤ 1) :
    |driftQ x y η s - omega| ≤ 5 * err 3 η ∧
    DifferentiableAt ℝ (driftQ x y η) s ∧
    |s * deriv (driftQ x y η) s| ≤ 10 * err 3 η
```

### `drift_signs`

**Section 3.2, equation (8), and Section 3.3, proof of Proposition 3.** P > 0 at s = 1/5, P < 0 at s = 1, |P| < 8 and Q > 0.4 on the scaled annulus, for the drifts of the actual field. No error hypotheses.

```lean
theorem drift_signs {x y η s : ℝ} (hη : 0 < η) (hc : η ≤ cap) (hu : x^2 + y^2 = 1)
    (hs : 1 / 5 ≤ s) (hs' : s ≤ 1) :
    (s = 1 / 5 → 0 < driftP x y η s) ∧ (s = 1 → driftP x y η s < 0) ∧
    |driftP x y η s| < 8 ∧ 0.4 < driftQ x y η s
```

### `drift_contraction`

**Section 3.3, hyperbolic attraction in the proof of Proposition 3.** ∂_ℓP < −0.08, |∂_ℓQ| < 0.00034 and (∂_ℓP)Q − P∂_ℓQ < 0, with ∂_ℓ written as s times the derivative in s. No error hypotheses.

```lean
theorem drift_contraction {x y η s : ℝ} (hη : 0 < η) (hc : η ≤ cap) (hu : x^2 + y^2 = 1)
    (hs : 1 / 5 ≤ s) (hs' : s ≤ 1) :
    s * deriv (driftP x y η) s < -0.08 ∧ |s * deriv (driftQ x y η) s| < 0.00034 ∧
    s * deriv (driftP x y η) s * driftQ x y η s -
      driftP x y η s * (s * deriv (driftQ x y η) s) < 0
```

### `drift_return`

**Section 3.3, hyperbolic attraction in the proof of Proposition 3.** In the coordinate ℓ = log s the derivatives of P and Q are s∂ₛP and s∂ₛQ, and ∂_ℓ(ηP/Q) < 0 at every point of the scaled annulus. This is the integrand of the multiplier formula. The trajectory, the integral and the return map are not constructed here.

```lean
theorem drift_return {x y η s : ℝ} (hη : 0 < η) (hc : η ≤ cap) (hu : x^2 + y^2 = 1)
    (hs : 1 / 5 ≤ s) (hs' : s ≤ 1) :
    HasDerivAt (fun l => driftP x y η (Real.exp l)) (s * deriv (driftP x y η) s) (Real.log s) ∧
    HasDerivAt (fun l => driftQ x y η (Real.exp l)) (s * deriv (driftQ x y η) s) (Real.log s) ∧
    deriv (fun l => η * driftP x y η (Real.exp l) / driftQ x y η (Real.exp l)) (Real.log s) <
      0
```

## Ten losses and the added pair

[Clipping.TenLoss](Clipping/TenLoss.lean)

Section 3.4 adds the losses ½xᵀBx ± Mx₃. `pairField` is the sum of their clipped gradients, given directly as Bx ± Me for a continuous linear map B and a vector e of a real inner product space. For symmetric B these are the gradients of the two losses. In the paper B = B_bal and e = e₃. The general statements allow any B and any unit e, and `tenloss_plane` treats B_bal itself. The bound ρ on ‖Bx‖ plays the role of sup‖B_bal x‖ over the neighborhood, and saturation holds once c + ρ < M. `tenField` is the negative mean of all ten clipped gradients in the coordinates of `descent`: the eight seed gradients multiplied by 2c and the added pair, each with weight 1/10. No statement in this section is conditional.

```lean
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {c M ρ : ℝ} {B : E →L[ℝ] E} {e x : E}
def pairField (c : ℝ) (B : E →L[ℝ] E) (e : E) (M : ℝ) (x : E) : E :=
  clip c (B x + M • e) + clip c (B x - M • e)
def pairFieldDeriv (c : ℝ) (B : E →L[ℝ] E) (e : E) (M : ℝ) (x : E) : E →L[ℝ] E :=
  (clipDeriv c (B x + M • e)).comp B + (clipDeriv c (B x - M • e)).comp B
def tenField (c η : ℝ) (B : V ℝ →L[ℝ] V ℝ) (e : V ℝ) (M : ℝ) (x : Coord) : Coord :=
  (-1 / 10 : ℝ) • (∑ p : Frame, (clip c ((2 * c) • toLp 2 (sampleGrad η p x))).ofLp +
    (clip c (B (toLp 2 x) + M • e)).ofLp + (clip c (B (toLp 2 x) - M • e)).ofLp)
```

### `cap_odd`

**Section 3.4, proof of Theorem 1(3).** C_c(−g) = −C_c(g). This auxiliary oddness of the clipping rule gives the cancellation of the pair at zero. It holds for every real c and every g.

```lean
theorem cap_odd (c : ℝ) (g : E) : clip c (-g) = -clip c g
```

### `pair_cancel`

**Section 3.4, proof of Theorem 1(3).** The two linear terms cancel, (Bx+Me)+(Bx−Me) = 2Bx, and the two clipped gradients cancel at zero. No hypotheses on c, B, e or M are needed.

```lean
theorem pair_cancel (c : ℝ) (B : E →L[ℝ] E) (e : E) (M : ℝ) (x : E) :
    (B x + M • e) + (B x - M • e) = (2 : ℝ) • B x ∧ pairField c B e M 0 = 0
```

### `pair_plane`

**Section 3.4, planar contribution in the proof of Theorem 1(3).** If ⟪Bx,e⟫ = 0 and ‖e‖ = 1, the pair contributes 2cBx/√(M²+‖Bx‖²). Lean assumes c ≤ M instead of the paper’s M > c and needs no sign of c. The orthogonality is the planar condition at the point x; `tenloss_plane` proves it for B_bal on the plane x₃ = 0.

```lean
theorem pair_plane (he : ‖e‖ = 1) (hx : ⟪B x, e⟫ = 0) (hM : c ≤ M) :
    pairField c B e M x = (2 * c / √(M ^ 2 + ‖B x‖ ^ 2)) • B x
```

### `pair_saturated`

**Section 3.4, proof of Theorem 1(3).** Where ‖Bx‖ ≤ ρ, both gradient norms are at least M−ρ, and c < M−ρ when c + ρ < M. This is the paper’s lower bound M − sup‖B_bal x‖ at a single point. Positivity of c is not needed.

```lean
theorem pair_saturated (he : ‖e‖ = 1) (hx : ‖B x‖ ≤ ρ) (hM : c + ρ < M) :
    c < M - ρ ∧ M - ρ ≤ ‖B x + M • e‖ ∧ M - ρ ≤ ‖B x - M • e‖
```

### `pair_near_const`

**Section 3.4, proof of Theorem 1(3).** The two clipped gradients lie within 2cρ/M of the opposite constants ce and −ce. The paper states the uniform convergence without a rate. Lean gives this explicit rate under c > 0, unit e, ‖Bx‖ ≤ ρ and c + ρ < M.

```lean
theorem pair_near_const (hc : 0 < c) (he : ‖e‖ = 1) (hx : ‖B x‖ ≤ ρ) (hM : c + ρ < M) :
    ‖clip c (B x + M • e) - c • e‖ ≤ 2 * c * ρ / M ∧
    ‖clip c (B x - M • e) + c • e‖ ≤ 2 * c * ρ / M
```

### `pair_norm_le`

**Section 3.4, proof of Theorem 1(3).** Under the same hypotheses the pair field has norm at most 4cρ/M. This bound tends to zero as M → ∞ with c and ρ fixed.

```lean
theorem pair_norm_le (hc : 0 < c) (he : ‖e‖ = 1) (hx : ‖B x‖ ≤ ρ) (hM : c + ρ < M) :
    ‖pairField c B e M x‖ ≤ 4 * c * ρ / M
```

### `pair_hasFDerivAt`

**Section 3.4, proof of Theorem 1(3).** At a point with ‖Bx‖ ≤ ρ and c + ρ < M, the pair field has the Fréchet derivative D(Bx+Me)B + D(Bx−Me)B on all of E, where D is `clipDeriv`. Transverse directions are therefore included. The proof composes `clip_hasFDerivAt_saturated` with the affine maps x ↦ Bx ± Me.

```lean
theorem pair_hasFDerivAt (hc : 0 < c) (he : ‖e‖ = 1) (hx : ‖B x‖ ≤ ρ) (hM : c + ρ < M) :
    HasFDerivAt (pairField c B e M) (pairFieldDeriv c B e M x) x
```

### `pair_deriv_norm_le`

**Section 3.4, proof of Theorem 1(3).** The derivative of the pair has operator norm at most 2c‖B‖/(M−ρ), the sum of the paper’s two bounds c‖B_bal‖_op/(M − sup‖B_bal x‖). The hypotheses are those of `pair_hasFDerivAt`.

```lean
theorem pair_deriv_norm_le (hc : 0 < c) (he : ‖e‖ = 1) (hx : ‖B x‖ ≤ ρ) (hM : c + ρ < M) :
    ‖pairFieldDeriv c B e M x‖ ≤ 2 * c * ‖B‖ / (M - ρ)
```

### `pair_contDiffAt`

**Section 3.4, regularity behind the C¹ limit.** At the same points the pair field is ContDiffAt of every order n : WithTop ℕ∞. The paper uses this implicitly when it speaks of convergence in C¹. Lean proves it from the local formula C_c(g) = cg/‖g‖ near a strictly saturated gradient.

```lean
theorem pair_contDiffAt {n : WithTop ℕ∞} (hc : 0 < c) (he : ‖e‖ = 1) (hx : ‖B x‖ ≤ ρ)
    (hM : c + ρ < M) : ContDiffAt ℝ n (pairField c B e M) x
```

### `pair_C1_small`

**Section 3.4, proof of Theorem 1(3).** For every ε > 0 there is M₀ such that for all M ≥ M₀ both the value and the full Fréchet derivative of the pair have norm below ε at every point of S. This is the explicit form of the C¹ limit with a threshold M₀ for each ε. Lean only needs ‖Bx‖ ≤ ρ on S, so S need not be compact.

```lean
theorem pair_C1_small (hc : 0 < c) (he : ‖e‖ = 1) {S : Set E} (hS : ∀ x ∈ S, ‖B x‖ ≤ ρ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀, ∀ M ≥ M₀, ∀ x ∈ S,
      ‖pairField c B e M x‖ < ε ∧ ‖fderiv ℝ (pairField c B e M) x‖ < ε
```

### `pair_tendsto_C1`

**Section 3.4, proof of Theorem 1(3).** On a bounded set the pair is eventually smooth at every point, and its values and derivatives tend uniformly to zero as M → ∞. This is the statement that the pair tends to zero in C¹ as a sum, including transverse derivatives. The paper’s fixed compact neighborhood is replaced by any bounded set.

```lean
theorem pair_tendsto_C1 {n : WithTop ℕ∞} (hc : 0 < c) (he : ‖e‖ = 1) {S : Set E}
    (hS : Bornology.IsBounded S) :
    (∀ᶠ M in Filter.atTop, ∀ x ∈ S, ContDiffAt ℝ n (pairField c B e M) x) ∧
    TendstoUniformlyOn (fun M => pairField c B e M) 0 Filter.atTop S ∧
    TendstoUniformlyOn (fun M => fderiv ℝ (pairField c B e M)) 0 Filter.atTop S
```

### `pair_tendsto_const`

**Section 3.4, proof of Theorem 1(3).** On a bounded set the two clipped gradients tend uniformly to the opposite constants ce and −ce. Lean assumes c > 0 and a unit vector e, as in the paper.

```lean
theorem pair_tendsto_const (hc : 0 < c) (he : ‖e‖ = 1) {S : Set E}
    (hS : Bornology.IsBounded S) :
    TendstoUniformlyOn (fun (M : ℝ) x => clip c (B x + M • e)) (fun _ => c • e) Filter.atTop S ∧
    TendstoUniformlyOn (fun (M : ℝ) x => clip c (B x - M • e)) (fun _ => -(c • e))
      Filter.atTop S
```

### `cap_homogeneous`

**Section 3.4, cap scaling in the completion of Theorem 1(2).** C_{tc}(tg) = tC_c(g) for every t > 0. This is the homogeneity behind the cap scaling identity. It holds for every real c.

```lean
theorem cap_homogeneous {t : ℝ} (ht : 0 < t) (c : ℝ) (g : E) :
    clip (t * c) (t • g) = t • clip c g
```

### `cap_scale`

**Section 3.4, cap scaling in the completion of Theorem 1(2).** C_c(2cg) = 2cC_{1/2}(g) for c > 0, the identity behind multiplying all eight losses by 2c. The reparametrization of orbits is not formalized here.

```lean
theorem cap_scale (hc : 0 < c) (g : E) : clip c ((2 * c) • g) = (2 * c) • clip (1 / 2) g
```

### `tenloss_mean`

**Section 3.4, proof of Theorem 1(3), ten equal weights.** The negative ten-loss mean field equals (8/10)·2c·(clippedField at cap 1/2) − (1/10)·(pair field). Thus the eight scaled losses contribute 8/10 of their own clipped mean field after cap scaling. Lean allows any continuous linear B, any e and any M, and needs c > 0.

```lean
theorem tenloss_mean {c : ℝ} (hc : 0 < c) (η : ℝ) (B : V ℝ →L[ℝ] V ℝ) (e : V ℝ) (M : ℝ)
    (x : Coord) :
    tenField c η B e M x = (8 / 10 : ℝ) • ((2 * c) • clippedField (1 / 2) η x) -
      (1 / 10 : ℝ) • (pairField c B e M (toLp 2 x)).ofLp
```

### `tenloss_unit`

**Section 3.4, proof of Theorem 1(3), and Section 3.3, Proposition 3.** On the ball ‖x‖ ≤ η with 0 ≤ η ≤ 10⁻¹⁰, the ten-loss field is (8/10)·c times the unit field Fη minus 1/10 of the pair. This is the paper’s remaining field, the original one multiplied by 8/10, with the constant time scale c. Lean combines `tenloss_mean` with `saturated_rescaling`.

```lean
theorem tenloss_unit {c η : ℝ} (hc : 0 < c) (hη : 0 ≤ η) (hcap : η ≤ cap)
    (B : V ℝ →L[ℝ] V ℝ) (e : V ℝ) (M : ℝ) (x : Coord) (hx : length3 x ≤ η) :
    tenField c η B e M x = (8 / 10 * c) • unitField η x -
      (1 / 10 : ℝ) • (pairField c B e M (toLp 2 x)).ofLp
```

### `tenloss_plane`

**Section 3.4, equation (9) and the planar contribution in the proof of Theorem 1(3).** For B_bal = 5λI−4H̄ with H̄ = 2c·`meanConj (H η)`, the mean Hessian of the eight scaled losses, and e = e₃, the pair on the plane x₃ = 0 equals 2cB_bal x/√(M²+‖B_bal x‖²). Lean proves that B_bal preserves the plane from `mean_hessian`, which the paper attributes to symmetry. Any real η and λ are allowed, and c ≤ M replaces M > c.

```lean
theorem tenloss_plane {c M : ℝ} (hM : c ≤ M) (η l : ℝ) (x : Coord) (hx : x 2 = 0) :
    pairField c (toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (balance ((2 * c) • meanConj (H η)) l))
        (EuclideanSpace.single 2 1) M (toLp 2 x) =
      (2 * c / √(M ^ 2 + length3 (balance ((2 * c) • meanConj (H η)) l *ᵥ x) ^ 2)) •
        toLp 2 (balance ((2 * c) • meanConj (H η)) l *ᵥ x)
```

### `tenloss_C1`

**Section 3.4, proof of Theorem 1(3).** As M → ∞ the ten-loss field tends uniformly to (8/10)·c·Fη on the closed ball ‖x‖ ≤ η, and on the open ball the difference is eventually smooth with full derivative tending uniformly to zero. Lean allows any continuous linear B and unit e, with 0 ≤ η ≤ 10⁻¹⁰ and c > 0. The open ball is a neighborhood of each of its compact subsets; that the periodic orbit lies in it is not proved here, since the orbit is not constructed.

```lean
theorem tenloss_C1 {n : WithTop ℕ∞} {c η : ℝ} (hc : 0 < c) (hη : 0 ≤ η) (hcap : η ≤ cap)
    (B : V ℝ →L[ℝ] V ℝ) {e : V ℝ} (he : ‖e‖ = 1) :
    (∀ᶠ M in Filter.atTop, ∀ x ∈ {x | length3 x < η},
      ContDiffAt ℝ n (fun y => tenField c η B e M y - (8 / 10 * c) • unitField η y) x) ∧
    TendstoUniformlyOn (fun M => tenField c η B e M) (fun x => (8 / 10 * c) • unitField η x)
      Filter.atTop {x | length3 x ≤ η} ∧
    TendstoUniformlyOn
      (fun M => fderiv ℝ (fun y => tenField c η B e M y - (8 / 10 * c) • unitField η y)) 0
      Filter.atTop {x | length3 x < η}
```

### `persist_contraction`

**Section 3.4, persistence step in the proof of Theorem 1(3).** If |g′| ≤ k < 1 on [a−r,a+r] and |g(a)−a| ≤ (1−k)r, then g maps the interval into itself and has a unique fixed point there, with |g′| < 1 at it. This is a quantitative scalar fixed-point lemma. It assumes differentiability of g on the closed interval only.

```lean
theorem persist_contraction {g : ℝ → ℝ} {a r k : ℝ} (hr : 0 ≤ r) (hk : k < 1)
    (hd : ∀ s ∈ Set.Icc (a - r) (a + r), DifferentiableAt ℝ g s ∧ |deriv g s| ≤ k)
    (ha : |g a - a| ≤ (1 - k) * r) :
    Set.MapsTo g (Set.Icc (a - r) (a + r)) (Set.Icc (a - r) (a + r)) ∧
    ∃ s ∈ Set.Icc (a - r) (a + r), g s = s ∧ |deriv g s| < 1 ∧
      ∀ t ∈ Set.Icc (a - r) (a + r), g t = t → t = s
```

### `persist_fixed_point`

**Section 3.4, persistence step in the proof of Theorem 1(3).** If f(s₀) = s₀, |f′(s₀)| < 1 and f′ is continuous at s₀, then for each ε > 0 there are r ≤ ε and δ > 0 such that every g that is differentiable on [s₀−r,s₀+r] and δ-close to f in value and derivative there has a unique fixed point in that interval, again with |g′| < 1. This is the one-dimensional version of the persistence argument. The paper’s return map acts on a two-dimensional section and is not constructed here.

```lean
theorem persist_fixed_point {f : ℝ → ℝ} {s₀ : ℝ} (hf : ContinuousAt (deriv f) s₀)
    (h0 : f s₀ = s₀) (h1 : |deriv f s₀| < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, r ≤ ε ∧ ∃ δ > 0, ∀ g : ℝ → ℝ,
      (∀ s ∈ Set.Icc (s₀ - r) (s₀ + r), DifferentiableAt ℝ g s ∧
        |g s - f s| ≤ δ ∧ |deriv g s - deriv f s| ≤ δ) →
      Set.MapsTo g (Set.Icc (s₀ - r) (s₀ + r)) (Set.Icc (s₀ - r) (s₀ + r)) ∧
      ∃ s ∈ Set.Icc (s₀ - r) (s₀ + r), g s = s ∧ |deriv g s| < 1 ∧
        ∀ t ∈ Set.Icc (s₀ - r) (s₀ + r), g t = t → t = s
```

## Flows of equation (1)

[Clipping.Flow](Clipping/Flow.lean)

The general results hold in a normed space, with Picard-Lindelöf on growing time intervals and uniqueness by a clopen argument. They are then applied to equation (1) for C² losses and to the eight quadratics of Section 3.1. The binders below belong to the module’s sections (general fields, losses); each header uses only the binders of its own section. No statement is conditional.

```lean
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] {p : ι → ℝ} {c : ℝ}
```

### `flow_exists`

**Section 1.1, well-posedness of equation (1).** A bounded time-dependent field that is continuous in time and Lipschitz on every closed ball, uniformly in time, has a solution on all of ℝ through every point. Lean proves this in any complete normed space by Picard-Lindelöf on [t₀−n−1, t₀+n+1] and gluing.

```lean
theorem flow_exists [CompleteSpace E] {f : ℝ → E → E} {L : ℝ}
    (hb : ∀ t x, ‖f t x‖ ≤ L) (hc : ∀ x, Continuous fun t => f t x)
    (hl : ∀ (x₀ : E) (R : ℝ), ∃ K : ℝ≥0, ∀ t, LipschitzOnWith K (f t) (closedBall x₀ R))
    (t₀ : ℝ) (x₀ : E) :
    ∃ γ : ℝ → E, γ t₀ = x₀ ∧ ∀ t, HasDerivAt γ (f t (γ t)) t
```

### `flow_unique`

**Section 1.1, well-posedness of equation (1).** Two global solutions of an autonomous field that agree at one time coincide, provided the field is locally Lipschitz on an open set containing one of them for all times.

```lean
theorem flow_unique {f : E → E} {U : Set E} (hU : IsOpen U) (hf : LocallyLipschitzOn U f)
    {γ δ : ℝ → E} (hγ : ∀ t, HasDerivAt γ (f (γ t)) t) (hδ : ∀ t, HasDerivAt δ (f (δ t)) t)
    (hδU : ∀ t, δ t ∈ U) {t₀ : ℝ} (h0 : γ t₀ = δ t₀) : γ = δ
```

### `flow_existsUnique`

**Section 1.1, well-posedness of equation (1).** A bounded, locally Lipschitz autonomous field on a proper space has exactly one solution on all of ℝ through every point. This is the deduction the paper makes from local Lipschitz continuity and boundedness.

```lean
theorem flow_existsUnique [ProperSpace E] {f : E → E} {L : ℝ} (hf : LocallyLipschitz f)
    (hb : ∀ x, ‖f x‖ ≤ L) (x₀ : E) :
    ∃! γ : ℝ → E, γ 0 = x₀ ∧ ∀ t, HasDerivAt γ (f (γ t)) t
```

### `flow_rescale`

**Section 3.1, time scaling.** Running a solution at speed k solves the field multiplied by k. No hypotheses on f.

```lean
theorem flow_rescale {f : E → E} {γ : ℝ → E} (hγ : ∀ t, HasDerivAt γ (f (γ t)) t) (k : ℝ) :
    ∀ t, HasDerivAt (fun s => γ (k * s)) (k • f (γ (k * t))) t
```

### `flow_losses`

**Section 1.1, equation (1).** For c > 0, weights pᵢ ≥ 0 with ∑pᵢ = 1 and C² losses fᵢ on a finite-dimensional inner product space, ẋ = −G(x) has a unique solution on all of ℝ through every point. Strong convexity is not needed.

```lean
theorem flow_losses (hc : 0 < c) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) {f : ι → E → ℝ}
    (hf : ∀ i, ContDiff ℝ 2 (f i)) (x₀ : E) :
    ∃! γ : ℝ → E, γ 0 = x₀ ∧
      ∀ t, HasDerivAt γ (-weightedField p c (fun i => _root_.gradient (f i)) (γ t)) t
```

### `flow_eight_lipschitz`

**Section 3.1, eight quadratics, and Section 1.1, equation (1).** The clipped descent field of the eight quadratics is globally Lipschitz and bounded by the cap, for every real η.

```lean
theorem flow_eight_lipschitz {c : ℝ} (hc : 0 < c) (η : ℝ) :
    (∃ K, LipschitzWith K (clippedField c η)) ∧ ∀ x, ‖clippedField c η x‖ ≤ c
```

### `flow_eight`

**Section 3.1 and Section 3.3, the eight-loss flow.** For every cap c > 0 and every speed k, in particular k = 1 for equation (1) and k = 2 at c = 1/2 for the doubled time of Section 3.1, the eight-loss flow has a unique solution on all of ℝ through every point.

```lean
theorem flow_eight {c : ℝ} (hc : 0 < c) (η k : ℝ) (x₀ : Coord) :
    ∃! γ : ℝ → Coord, γ 0 = x₀ ∧ ∀ t, HasDerivAt γ (k • clippedField c η (γ t)) t
```

## Dynamics above the threshold

[Clipping.Dynamics](Clipping/Dynamics.lean), [Clipping.DynamicsTurn](Clipping/DynamicsTurn.lean), [Clipping.DynamicsOrbit](Clipping/DynamicsOrbit.lean)

All parameters satisfy 0 < η ≤ 10⁻¹⁰ (`cap`); the paper’s choice η = min{10⁻¹⁰, (B−K)/16} is one such value. Fη = `unitField η` is the doubled-time clipped flow on the saturated ball. Horizontal points are written η s p(θ) with p(θ) = (cos θ, −sin θ, 0), θ increasing clockwise and ℓ = log s, so the annulus 𝒜η corresponds to the strip −log 5 ≤ ℓ ≤ 0. `turnRate` is dℓ/dθ = ηP/Q with P, Q from `driftP`, `driftQ`. `turnField` clamps ℓ to the strip so that the scalar equation is globally Lipschitz; on the strip it equals `turnRate`, and solutions starting in the strip never leave it. `turnCurve` is a chosen global solution, `oneTurn` follows one clockwise turn, and `flowCapField c η` is the field −G of equation (1) for the eight losses multiplied by 2c at cap c. `Set` is open. No statement is conditional.

```lean
def planarAnnulus (η : ℝ) : Set Coord := {x | x 2 = 0 ∧ η / 5 ≤ length3 x ∧ length3 x ≤ η}
def turnRate (η θ ℓ : ℝ) : ℝ :=
  η * driftP (Real.cos θ) (-Real.sin θ) η (Real.exp ℓ) /
    driftQ (Real.cos θ) (-Real.sin θ) η (Real.exp ℓ)
def turnField (η θ ℓ : ℝ) : ℝ := turnRate η θ (max (-Real.log 5) (min ℓ 0))
def turnCurve (η θ₀ ℓ₀ : ℝ) : ℝ → ℝ :=
  Classical.epsilon fun ℓ : ℝ → ℝ => ℓ θ₀ = ℓ₀ ∧ ∀ θ, HasDerivAt ℓ (turnField η θ (ℓ θ)) θ
def oneTurn (η ℓ₀ : ℝ) : ℝ := turnCurve η 0 ℓ₀ (2 * Real.pi)
def polarDir (θ : ℝ) : Coord := planeDir (Real.cos θ) (-Real.sin θ)
def flowCapField (c η : ℝ) (x : Coord) : Coord :=
  -(weightedField (fun _ : Frame => (1 / 8 : ℝ)) c
    (fun p (v : V ℝ) => (2 * c) • toLp 2 (sampleGrad η p (ofLp v))) (toLp 2 x)).ofLp
```

### `polar_point`

**Section 3.3, polar coordinates.** A nonzero horizontal point is ‖x‖ times a horizontal unit vector. Auxiliary.

```lean
theorem polar_point {x : Coord} (hx : x 2 = 0) (hr : 0 < length3 x) :
    (x 0 / length3 x)^2 + (x 1 / length3 x)^2 = 1 ∧
    x = length3 x • planeDir (x 0 / length3 x) (x 1 / length3 x)
```

### `polar_field`

**Section 3.3, equation (8) and the definitions of P and Q in the proof of Proposition 3.** At ηsp the unit field is sη³P p + sη²Q q, with q the clockwise quarter turn of p. The vertical component vanishes by `horizontal_field`.

```lean
theorem polar_field {x y η s : ℝ} (hu : x^2 + y^2 = 1) (hη : 0 < η) (hs : 0 < s) :
    unitField η ((η * s) • planeDir x y) =
      (s * η^3 * driftP x y η s) • planeDir x y + (s * η^2 * driftQ x y η s) • planeTurn x y
```

### `polar_signs`

**Section 3.3, proof of Proposition 3.** In Cartesian terms ⟪z, Fη(z)⟫ = s²η⁴P and the clockwise angular component z₂F₁ − z₁F₂ equals s²η³Q, so they have the signs of P and Q.

```lean
theorem polar_signs {x y η s : ℝ} (hu : x^2 + y^2 = 1) (hη : 0 < η) (hs : 0 < s) :
    let z := (η * s) • planeDir x y
    z ⬝ᵥ unitField η z = s^2 * η^4 * driftP x y η s ∧
    z 1 * unitField η z 0 - z 0 * unitField η z 1 = s^2 * η^3 * driftQ x y η s
```

### `planar_continuous`

**Section 3.3, proof of Proposition 3.** Fη is continuous on the saturated ball ‖x‖ ≤ η, since every gradient there has length above 1/2.

```lean
theorem planar_continuous {η : ℝ} (hη : 0 ≤ η) (hc : η ≤ cap) {x : Coord}
    (hx : length3 x ≤ η) : ContinuousAt (unitField η) x
```

### `planar_invariant`

**Section 3.1, reflection symmetry.** The plane x₃ = 0 is invariant under the eight-loss clipped flow at every cap and speed. This adds the uniqueness step to the tangency of `horizontal_field`.

```lean
theorem planar_invariant {c : ℝ} (hc : 0 < c) (η k : ℝ) {γ : ℝ → Coord}
    (hγ : ∀ t, HasDerivAt γ (k • clippedField c η (γ t)) t) (h0 : γ 0 2 = 0) :
    ∀ t, γ t 2 = 0
```

### `annulus_boundary`

**Section 3.3, Proposition 3.** On 𝒜η the unit field points strictly inward on the outer circle and strictly outward on the inner circle, and its clockwise angular component exceeds 0.4η‖x‖².

```lean
theorem annulus_boundary {η : ℝ} (hη : 0 < η) (hc : η ≤ cap) {x : Coord}
    (hx : x ∈ planarAnnulus η) :
    (length3 x = η → x ⬝ᵥ unitField η x < 0) ∧ (length3 x = η / 5 → 0 < x ⬝ᵥ unitField η x) ∧
    0.4 * η * length3 x ^ 2 < x 1 * unitField η x 0 - x 0 * unitField η x 1
```

### `annulus_invariant`

**Section 3.3, Proposition 3.** The annulus is forward invariant for the doubled clipped flow at cap 1/2. `annulus_forward` extends this to every cap.

```lean
theorem annulus_invariant {η : ℝ} (hη : 0 < η) (hc : η ≤ cap) {γ : ℝ → Coord}
    (hγ : ∀ t, HasDerivAt γ ((2 : ℝ) • clippedField (1 / 2) η (γ t)) t)
    (h0 : γ 0 ∈ planarAnnulus η) : ∀ t, 0 ≤ t → γ t ∈ planarAnnulus η
```

### `annulus_angular`

**Section 3.3, Proposition 3.** Along such a solution the angular speed is strictly positive for all forward time: the clockwise angular component of the velocity exceeds 0.4η‖γ‖².

```lean
theorem annulus_angular {η : ℝ} (hη : 0 < η) (hc : η ≤ cap) {γ : ℝ → Coord}
    (hγ : ∀ t, HasDerivAt γ ((2 : ℝ) • clippedField (1 / 2) η (γ t)) t)
    (h0 : γ 0 ∈ planarAnnulus η) (t : ℝ) (ht : 0 ≤ t) :
    0.4 * η * length3 (γ t) ^ 2 < γ t 1 * deriv γ t 0 - γ t 0 * deriv γ t 1
```

### `polar_unit`

**Section 3.3, polar coordinates.** p(θ) is a unit vector. Auxiliary.

```lean
theorem polar_unit (θ : ℝ) : Real.cos θ ^ 2 + (-Real.sin θ) ^ 2 = 1
```

### `polar_length`

**Section 3.3, polar coordinates.** For a horizontal unit vector, c(x, y, 0) has Euclidean length c when c ≥ 0. Auxiliary.

```lean
theorem polar_length {x y c : ℝ} (hu : x^2 + y^2 = 1) (hc : 0 ≤ c) :
    length3 (c • planeDir x y) = c
```

### `turn_exp`

**Section 3.3, scaled annulus.** The strip −log 5 ≤ ℓ ≤ 0 corresponds to 1/5 ≤ s ≤ 1. Auxiliary.

```lean
theorem turn_exp {ℓ : ℝ} (hl : ℓ ∈ Icc (-Real.log 5) 0) :
    1 / 5 ≤ Real.exp ℓ ∧ Real.exp ℓ ≤ 1
```

### `turn_bounds`

**Section 3.3, proof of Proposition 3.** On the strip |ηP/Q| < 20η, the slope is negative on the outer circle and positive on the inner circle. This restates the signs of `drift_signs` in the coordinates (θ, ℓ).

```lean
theorem turn_bounds {η θ ℓ : ℝ} (hη : 0 < η) (hc : η ≤ cap) (hl : ℓ ∈ Icc (-Real.log 5) 0) :
    |turnRate η θ ℓ| < 20 * η ∧ (ℓ = 0 → turnRate η θ ℓ < 0) ∧
    (ℓ = -Real.log 5 → 0 < turnRate η θ ℓ)
```

### `turn_slope`

**Section 3.3, hyperbolic attraction in the proof of Proposition 3.** ηP/Q is differentiable in ℓ on the strip with −50η ≤ ∂ℓ(ηP/Q) ≤ −η/10. The paper states ∂ℓ(ηP/Q) < 0 uniformly; Lean gives explicit bounds from `drift_contraction`, `drift_radial` and `drift_angular`.

```lean
theorem turn_slope {η θ ℓ : ℝ} (hη : 0 < η) (hc : η ≤ cap) (hl : ℓ ∈ Icc (-Real.log 5) 0) :
    ∃ d, HasDerivAt (turnRate η θ) d ℓ ∧ d ≤ -(η / 10) ∧ -(50 * η) ≤ d
```

### `turn_secant`

**Section 3.3, hyperbolic attraction.** Mean value form of `turn_slope`: every secant slope of ηP/Q over the strip lies in [−50η, −η/10].

```lean
theorem turn_secant {η θ a b : ℝ} (hη : 0 < η) (hc : η ≤ cap) (ha : a ∈ Icc (-Real.log 5) 0)
    (hb : b ∈ Icc (-Real.log 5) 0) (hab : b < a) :
    -(50 * η) * (a - b) ≤ turnRate η θ a - turnRate η θ b ∧
      turnRate η θ a - turnRate η θ b ≤ -(η / 10) * (a - b)
```

### `turn_continuous`

**Section 3.3, proof of Proposition 3.** P and Q are jointly continuous in (θ, ℓ) for ℓ ≤ 0, that is, on the saturated ball. Auxiliary for the one-turn map.

```lean
theorem turn_continuous {η : ℝ} (hη : 0 < η) (hc : η ≤ cap) {θ ℓ : ℝ} (hl : ℓ ≤ 0) :
    ContinuousAt (fun q : ℝ × ℝ => driftP (Real.cos q.1) (-Real.sin q.1) η (Real.exp q.2))
      (θ, ℓ) ∧
    ContinuousAt (fun q : ℝ × ℝ => driftQ (Real.cos q.1) (-Real.sin q.1) η (Real.exp q.2))
      (θ, ℓ)
```

### `turn_field_eq`

**Section 3.3, scalar equation.** On the strip the clamped slope is ηP/Q. Auxiliary.

```lean
theorem turn_field_eq {η θ ℓ : ℝ} (hl : ℓ ∈ Icc (-Real.log 5) 0) :
    turnField η θ ℓ = turnRate η θ ℓ
```

### `turn_field`

**Section 3.3, scalar equation dℓ/dθ = ηP/Q.** The clamped slope is bounded by 20η, 1-Lipschitz in ℓ, jointly continuous and 2π-periodic in θ.

```lean
theorem turn_field {η : ℝ} (hη : 0 < η) (hc : η ≤ cap) :
    (∀ θ ℓ, |turnField η θ ℓ| ≤ 20 * η) ∧ (∀ θ, LipschitzWith 1 (turnField η θ)) ∧
    Continuous (fun q : ℝ × ℝ => turnField η q.1 q.2) ∧
    ∀ θ ℓ, turnField η (θ + 2 * Real.pi) ℓ = turnField η θ ℓ
```

### `turn_exists`

**Section 3.3, scalar equation.** The clamped equation has a solution on all of ℝ through every point, by `flow_exists`.

```lean
theorem turn_exists {η : ℝ} (hη : 0 < η) (hc : η ≤ cap) (θ₀ ℓ₀ : ℝ) :
    ∃ ℓ : ℝ → ℝ, ℓ θ₀ = ℓ₀ ∧ ∀ θ, HasDerivAt ℓ (turnField η θ (ℓ θ)) θ
```

### `turn_strip`

**Section 3.3, proof of Proposition 3.** A solution starting in the strip stays there for all larger angles, so it solves dℓ/dθ = ηP/Q without the clamp.

```lean
theorem turn_strip {η : ℝ} (hη : 0 < η) (hc : η ≤ cap) {ℓ : ℝ → ℝ}
    (hℓ : ∀ θ, HasDerivAt ℓ (turnField η θ (ℓ θ)) θ) {θ₀ : ℝ}
    (h0 : ℓ θ₀ ∈ Icc (-Real.log 5) 0) : ∀ θ, θ₀ ≤ θ → ℓ θ ∈ Icc (-Real.log 5) 0
```

### `turn_contraction`

**Section 3.3, hyperbolic attraction.** Two solutions starting in the strip approach each other at least at the rate exp(−η(θ−θ₀)/10).

```lean
theorem turn_contraction {η : ℝ} (hη : 0 < η) (hc : η ≤ cap) {ℓ₁ ℓ₂ : ℝ → ℝ}
    (h1 : ∀ θ, HasDerivAt ℓ₁ (turnField η θ (ℓ₁ θ)) θ)
    (h2 : ∀ θ, HasDerivAt ℓ₂ (turnField η θ (ℓ₂ θ)) θ) {θ₀ : ℝ}
    (h10 : ℓ₁ θ₀ ∈ Icc (-Real.log 5) 0) (h20 : ℓ₂ θ₀ ∈ Icc (-Real.log 5) 0) :
    ∀ θ, θ₀ ≤ θ → |ℓ₁ θ - ℓ₂ θ| ≤ Real.exp (-(η / 10) * (θ - θ₀)) * |ℓ₁ θ₀ - ℓ₂ θ₀|
```

### `turn_curve`

**Section 3.3, scalar equation.** `turnCurve` solves the clamped equation with the prescribed value at θ₀.

```lean
theorem turn_curve {η : ℝ} (hη : 0 < η) (hc : η ≤ cap) (θ₀ ℓ₀ : ℝ) :
    turnCurve η θ₀ ℓ₀ θ₀ = ℓ₀ ∧
    ∀ θ, HasDerivAt (turnCurve η θ₀ ℓ₀) (turnField η θ (turnCurve η θ₀ ℓ₀ θ)) θ
```

### `turn_unique`

**Section 3.3, scalar equation.** Every global solution equals the `turnCurve` through any of its values.

```lean
theorem turn_unique {η : ℝ} (hη : 0 < η) (hc : η ≤ cap) {ℓ : ℝ → ℝ}
    (hℓ : ∀ θ, HasDerivAt ℓ (turnField η θ (ℓ θ)) θ) (θ₀ : ℝ) :
    ℓ = turnCurve η θ₀ (ℓ θ₀)
```

### `turn_order`

**Section 3.3, hyperbolic attraction.** Solutions starting in the strip keep their order, and their gap shrinks no faster than exp(−50η(θ−θ₀)).

```lean
theorem turn_order {η : ℝ} (hη : 0 < η) (hc : η ≤ cap) {ℓ₁ ℓ₂ : ℝ → ℝ}
    (h1 : ∀ θ, HasDerivAt ℓ₁ (turnField η θ (ℓ₁ θ)) θ)
    (h2 : ∀ θ, HasDerivAt ℓ₂ (turnField η θ (ℓ₂ θ)) θ) {θ₀ : ℝ}
    (h10 : ℓ₁ θ₀ ∈ Icc (-Real.log 5) 0) (h20 : ℓ₂ θ₀ ∈ Icc (-Real.log 5) 0)
    (h12 : ℓ₂ θ₀ ≤ ℓ₁ θ₀) :
    ∀ θ, θ₀ ≤ θ → Real.exp (-(50 * η) * (θ - θ₀)) * (ℓ₁ θ₀ - ℓ₂ θ₀) ≤ ℓ₁ θ - ℓ₂ θ
```

### `oneTurn_contraction`

**Section 3.3, proof of Proposition 3.** Following one full clockwise turn defines a self-map of the strip, the scaled interval [1/5,1] in the coordinate ℓ = log s, and it is a contraction with rate exp(−πη/5) < 1, hence continuous.

```lean
theorem oneTurn_contraction {η : ℝ} (hη : 0 < η) (hc : η ≤ cap) :
    MapsTo (oneTurn η) (Icc (-Real.log 5) 0) (Icc (-Real.log 5) 0) ∧
    ∀ a ∈ Icc (-Real.log 5) 0, ∀ b ∈ Icc (-Real.log 5) 0,
      |oneTurn η a - oneTurn η b| ≤ Real.exp (-(Real.pi * η / 5)) * |a - b|
```

### `hyperbolic_return`

**Section 3.3, hyperbolic attraction.** Every difference quotient of the one-turn map on the strip lies in [exp(−100πη), exp(−πη/5)], a compact subinterval of (0,1).

```lean
theorem hyperbolic_return {η a b : ℝ} (hη : 0 < η) (hc : η ≤ cap)
    (ha : a ∈ Icc (-Real.log 5) 0) (hb : b ∈ Icc (-Real.log 5) 0) (hab : a ≠ b) :
    Real.exp (-(100 * Real.pi * η)) ≤ (oneTurn η a - oneTurn η b) / (a - b) ∧
      (oneTurn η a - oneTurn η b) / (a - b) ≤ Real.exp (-(Real.pi * η / 5))
```

### `oneTurn_fixed`

**Section 3.3, proof of Proposition 3.** The one-turn map has a fixed point in the strip. Existence follows the paper through `return_fixed_point` applied to s ↦ exp(oneTurn η (log s)) on [1/5,1]; uniqueness follows from the contraction.

```lean
theorem oneTurn_fixed {η : ℝ} (hη : 0 < η) (hc : η ≤ cap) :
    ∃! ℓ, ℓ ∈ Icc (-Real.log 5) 0 ∧ oneTurn η ℓ = ℓ
```

### `turn_periodic`

**Section 3.3, proof of Proposition 3.** The solution through a fixed point is 2π-periodic in θ and stays in the strip for all angles.

```lean
theorem turn_periodic {η : ℝ} (hη : 0 < η) (hc : η ≤ cap) {ℓ₀ : ℝ}
    (h0 : ℓ₀ ∈ Icc (-Real.log 5) 0) (hfix : oneTurn η ℓ₀ = ℓ₀) :
    Function.Periodic (turnCurve η 0 ℓ₀) (2 * Real.pi) ∧
    ∀ θ, turnCurve η 0 ℓ₀ θ ∈ Icc (-Real.log 5) 0
```

### `angular_time`

**Section 3.3, time and angle.** A continuous speed m ≤ h ≤ M with m > 0 gives an increasing bijection ϑ with dϑ/dt = h(ϑ), ϑ(0) = θ₀ and ϑ(t) ≥ θ₀ + mt for t ≥ 0. A 2π-periodic speed makes every full turn take the same time T > 0. Auxiliary.

```lean
theorem angular_time {h : ℝ → ℝ} {m M : ℝ} (hc : Continuous h) (hm : 0 < m)
    (hlo : ∀ θ, m ≤ h θ) (hhi : ∀ θ, h θ ≤ M) (θ₀ : ℝ) :
    ∃ ϑ : ℝ → ℝ, ϑ 0 = θ₀ ∧ StrictMono ϑ ∧ Function.Surjective ϑ ∧
      (∀ t, HasDerivAt ϑ (h (ϑ t)) t) ∧
      (∀ t, 0 ≤ t → θ₀ + m * t ≤ ϑ t) ∧
      (Function.Periodic h (2 * Real.pi) → ∃ T > 0, ∀ t, ϑ (t + T) = ϑ t + 2 * Real.pi)
```

### `polar_deriv`

**Section 3.3, polar coordinates.** dp/dθ is the clockwise quarter turn q(θ). Auxiliary.

```lean
theorem polar_deriv (θ : ℝ) :
    HasDerivAt polarDir (planeTurn (Real.cos θ) (-Real.sin θ)) θ
```

### `angular_speed`

**Section 3.3, equation (8).** Along any continuous ℓ(θ), clamped to the strip, the angular speed θ̇ = ηQ is continuous and lies in [2η/5, 21η/50].

```lean
theorem angular_speed {η : ℝ} (hη : 0 < η) (hc : η ≤ cap) {L : ℝ → ℝ} (hL : Continuous L) :
    Continuous (fun θ => η * driftQ (Real.cos θ) (-Real.sin θ) η
      (Real.exp (max (-Real.log 5) (min (L θ) 0)))) ∧
    ∀ θ, 2 * η / 5 ≤ η * driftQ (Real.cos θ) (-Real.sin θ) η
      (Real.exp (max (-Real.log 5) (min (L θ) 0))) ∧
      η * driftQ (Real.cos θ) (-Real.sin θ) η
        (Real.exp (max (-Real.log 5) (min (L θ) 0))) ≤ 21 * η / 50
```

### `planar_lift`

**Section 3.3, proof of Proposition 3.** After the time change dθ/dt = ηQ, a solution ℓ(θ) of the scalar equation gives the curve η e^{ℓ(ϑ(t))} p(ϑ(t)), which solves ẋ = Fη(x) whenever ℓ(ϑ(t)) is in the strip. The angle advances at least at rate 2η/5.

```lean
theorem planar_lift {η : ℝ} (hη : 0 < η) (hc : η ≤ cap) {L : ℝ → ℝ}
    (hL : ∀ θ, HasDerivAt L (turnField η θ (L θ)) θ) (θ₀ : ℝ) :
    ∃ ϑ : ℝ → ℝ, ϑ 0 = θ₀ ∧ StrictMono ϑ ∧ Function.Surjective ϑ ∧
      (∀ t, 0 ≤ t → θ₀ + 2 * η / 5 * t ≤ ϑ t) ∧
      (∀ t, L (ϑ t) ∈ Icc (-Real.log 5) 0 →
        HasDerivAt (fun t => (η * Real.exp (L (ϑ t))) • polarDir (ϑ t))
          (unitField η ((η * Real.exp (L (ϑ t))) • polarDir (ϑ t))) t) ∧
      (Function.Periodic L (2 * Real.pi) → ∃ T > 0, ∀ t, ϑ (t + T) = ϑ t + 2 * Real.pi)
```

### `polar_scale`

**Section 3.3, polar coordinates.** ‖c p(θ)‖ = |c|. Auxiliary.

```lean
theorem polar_scale (c θ : ℝ) : length3 (c • polarDir θ) = |c|
```

### `polar_angle`

**Section 3.3, polar coordinates.** Every point of 𝒜η has the form η e^ℓ p(θ) with ℓ in the strip.

```lean
theorem polar_angle {η : ℝ} (hη : 0 < η) {x : Coord} (hx : x ∈ planarAnnulus η) :
    ∃ θ ℓ, ℓ ∈ Icc (-Real.log 5) 0 ∧ x = (η * Real.exp ℓ) • polarDir θ
```

### `polar_solution`

**Section 3.3, proof of Proposition 3, reduction to dℓ/dθ = ηP/Q.** Let G be globally Lipschitz with G = kFη on the ball ‖x‖ ≤ η, k > 0. Every solution of ẋ = G(x) starting in 𝒜η equals η e^{ℓ(ψ(kt))} p(ψ(kt)) for t ≥ 0, where ℓ solves the scalar equation from a point of the strip and ψ grows at least at rate 2η/5.

```lean
theorem polar_solution {η k : ℝ} {K : ℝ≥0} {G : Coord → Coord} (hη : 0 < η) (hc : η ≤ cap)
    (hk : 0 < k) (hGl : LipschitzWith K G) (hG : ∀ x, length3 x ≤ η → G x = k • unitField η x)
    {γ : ℝ → Coord} (hγ : ∀ t, HasDerivAt γ (G (γ t)) t) (h0 : γ 0 ∈ planarAnnulus η) :
    ∃ θ₀ ℓ₀ : ℝ, ∃ ψ : ℝ → ℝ, ℓ₀ ∈ Icc (-Real.log 5) 0 ∧ ψ 0 = θ₀ ∧
      (∀ u, 0 ≤ u → θ₀ + 2 * η / 5 * u ≤ ψ u) ∧
      ∀ t, 0 ≤ t →
        γ t = (η * Real.exp (turnCurve η θ₀ ℓ₀ (ψ (k * t)))) • polarDir (ψ (k * t))
```

### `annulus_forward`

**Section 3.3, Proposition 3.** The annulus is forward invariant for every such G. By `planar_saturated` and `flow_cap_scale` this covers the eight-loss flow at every cap c ≤ 1/2 and the flow with losses multiplied by 2c at every cap c > 0.

```lean
theorem annulus_forward {η k : ℝ} {K : ℝ≥0} {G : Coord → Coord} (hη : 0 < η) (hc : η ≤ cap)
    (hk : 0 < k) (hGl : LipschitzWith K G) (hG : ∀ x, length3 x ≤ η → G x = k • unitField η x)
    {γ : ℝ → Coord} (hγ : ∀ t, HasDerivAt γ (G (γ t)) t) (h0 : γ 0 ∈ planarAnnulus η) :
    ∀ t, 0 ≤ t → γ t ∈ planarAnnulus η
```

### `attract_orbit`

**Section 3.3, Proposition 3, periodic orbit and attraction in the plane.** The unit flow has a periodic solution in 𝒜η with minimal period T > 0. For every G as in `polar_solution`, each solution of ẋ = G(x) starting in 𝒜η is within η log 5 · exp(−η²kt/25) of the orbit at every time t ≥ 0. Attraction is proved for initial points in the annulus, which lies in the invariant plane x₃ = 0.

```lean
theorem attract_orbit {η : ℝ} (hη : 0 < η) (hc : η ≤ cap) :
    ∃ γs : ℝ → Coord, ∃ T > 0, (∀ t, HasDerivAt γs (unitField η (γs t)) t) ∧
      Function.Periodic γs T ∧ (∀ t, γs t ∈ planarAnnulus η) ∧ (∀ t ∈ Ioo 0 T, γs t ≠ γs 0) ∧
      ∀ (k : ℝ) (K : ℝ≥0) (G : Coord → Coord), 0 < k → LipschitzWith K G →
        (∀ x, length3 x ≤ η → G x = k • unitField η x) →
        ∀ γ : ℝ → Coord, (∀ t, HasDerivAt γ (G (γ t)) t) → γ 0 ∈ planarAnnulus η →
        ∀ t, 0 ≤ t → ∃ s,
          length3 (γ t - γs s) ≤ η * Real.log 5 * Real.exp (-(η ^ 2 * k * t / 25))
```

### `attract_closed`

**Section 3.3, uniqueness of the orbit.** A periodic curve that approaches the orbit of a continuous periodic curve at an exponential rate lies on that orbit. Auxiliary.

```lean
theorem attract_closed {γs δ : ℝ → Coord} {T T' C a : ℝ} (hT : 0 < T) (hT' : 0 < T')
    (ha : 0 < a) (hc : Continuous γs) (hp : Function.Periodic γs T)
    (hδ : Function.Periodic δ T')
    (hb : ∀ t, 0 ≤ t → ∃ s, length3 (δ t - γs s) ≤ C * Real.exp (-(a * t))) :
    ∀ t, δ t ∈ range γs
```

### `planar_saturated`

**Section 3.3, Proposition 3, saturation.** On the ball ‖x‖ ≤ η every gradient is clipped at any cap c ≤ 1/2, so the clipped field equals cFη. This extends `saturated_rescaling` from c = 1/2.

```lean
theorem planar_saturated {η c : ℝ} (hη : 0 ≤ η) (hc : η ≤ cap) (hc1 : c ≤ 1 / 2)
    (x : Coord) (hx : length3 x ≤ η) : clippedField c η x = c • unitField η x
```

### `flow_cap_scale`

**Section 3.4, cap.** Multiplying the eight losses by 2c gives C_c(2cg) = 2cC_{1/2}(g), so the flow at cap c is the flow at cap 1/2 run 2c times as fast. Lean applies `cap_scale` to the field of equation (1).

```lean
theorem flow_cap_scale {c : ℝ} (hc : 0 < c) (η : ℝ) (x : Coord) :
    flowCapField c η x = (2 * c) • clippedField (1 / 2) η x
```

### `orbit_exists`

**Section 3.3, Proposition 3, and Section 3.4, cap.** For every cap c > 0 the flow of equation (1) for the eight losses multiplied by 2c has a nonconstant periodic solution in 𝒜η with minimal period T. For c ≤ 1/2 the same curve solves the flow of the unscaled eight losses at cap c. Every solution of either flow starting in 𝒜η comes within η log 5 · exp(−η²ct/25) of the orbit, and every periodic solution starting in 𝒜η runs along it.

```lean
theorem orbit_exists {η c : ℝ} (hη : 0 < η) (hc : η ≤ cap) (hc0 : 0 < c) :
    ∃ γ : ℝ → Coord, ∃ T > 0, (∀ t, HasDerivAt γ (flowCapField c η (γ t)) t) ∧
      (c ≤ 1 / 2 → ∀ t, HasDerivAt γ (clippedField c η (γ t)) t) ∧
      Function.Periodic γ T ∧ (∀ t, γ t ∈ planarAnnulus η) ∧ (∀ t ∈ Ioo 0 T, γ t ≠ γ 0) ∧
      ∀ δ : ℝ → Coord, ((∀ t, HasDerivAt δ (flowCapField c η (δ t)) t) ∨
          (c ≤ 1 / 2 ∧ ∀ t, HasDerivAt δ (clippedField c η (δ t)) t)) →
        δ 0 ∈ planarAnnulus η →
        (∀ t, 0 ≤ t → ∃ s,
          length3 (δ t - γ s) ≤ η * Real.log 5 * Real.exp (-(η ^ 2 * c * t / 25))) ∧
        ∀ T' > 0, Function.Periodic δ T' → ∀ t, δ t ∈ range γ
```

### `hyperbolic_multiplier`

**Section 3.3, variational formula in the proof of Proposition 3.** At every ℓ₀ of the strip the one-turn map has derivative exp(∫₀^{2π} ∂ℓ(ηP/Q)(θ, ℓ(θ)) dθ) along the solution ℓ through ℓ₀, and the exponent lies in [−100πη, −πη/5], so the multiplier lies in (0,1). Lean proves the formula by dominated convergence of difference quotients rather than from a variational equation. The derivative is taken within the strip, which is one-sided at its endpoints.

```lean
theorem hyperbolic_multiplier {η ℓ₀ : ℝ} (hη : 0 < η) (hc : η ≤ cap)
    (h0 : ℓ₀ ∈ Icc (-Real.log 5) 0) :
    HasDerivWithinAt (oneTurn η)
      (Real.exp (∫ θ in (0)..(2 * Real.pi), deriv (turnRate η θ) (turnCurve η 0 ℓ₀ θ)))
      (Icc (-Real.log 5) 0) ℓ₀ ∧
    -(100 * Real.pi * η) ≤
      ∫ θ in (0)..(2 * Real.pi), deriv (turnRate η θ) (turnCurve η 0 ℓ₀ θ) ∧
    ∫ θ in (0)..(2 * Real.pi), deriv (turnRate η θ) (turnCurve η 0 ℓ₀ θ) ≤
      -(Real.pi * η / 5)
```

## Not formalized

- **From the local field to a periodic-orbit contradiction.** Theorem 1(1) is proved only conditionally. The single missing statement is that every smooth globally Lipschitz vector field on a finite-dimensional space has a global flow that is jointly C² in time and initial point; it is standard but not proved here, and `periodic_clipped_const_of_smooth_flows` takes it as the hypothesis `hflows`. Given it, that theorem is Theorem 1(1) for the clipped flow of C² strongly convex losses in every finite dimension, with the pointwise ratio bound Mᵢ(x)/mᵢ(x) ≤ K∗ or dimension at most 2; it uses a given periodic solution and no flow of the clipped field itself. Everything else in Section 2.2 is proved: Stokes’ identity for C² maps of a rectangle and for the cone, with the collapsed and cancelling edges; the derivative of the tangent Gram determinant, the trace on the tangent plane, the vanishing of density and two-form at points of lower rank and the persistence of lower rank; differentiation of the area under the integral and A′ = −∫T dA; I² ≤ −L·A·A′ and equation (4) for a transported surface; mollification, with the derivative formula, Jensen’s inequality giving equation (3) everywhere, the Lipschitz constant and uniform convergence; invariance of the inward ball; and the limit of the circulations, with an explicit error bound, together with the nonzero circulation of a nonconstant orbit. Two points differ from the paper’s route: Stokes’ identity is proved for C² maps, so the orbit is first replaced by a moving average instead of approximating the C¹ cone, and the field is composed with the projection onto a large ball, so that only globally Lipschitz smooth fields need flows. The related energy bounds for open trajectories and finite Euler steps remain outside scope.
- **Dynamics above the threshold.** Besides the drift bounds and signs of Proposition 3 and the field identities (tangency, oddness, saturation), the following are proved for every 0 < η ≤ 10⁻¹⁰. The eight-loss flow has unique global solutions at every cap, and the plane x₃ = 0 is invariant. The annulus 𝒜η is forward invariant for the doubled flow at cap 1/2, where the clockwise angular speed stays above 0.4η, for the flow at every cap c ≤ 1/2, and for the flow with losses multiplied by 2c at every cap c > 0. The scalar equation dℓ/dθ = ηP/Q is solved on the strip; its one-turn map is a self-map of the strip and a contraction with rate exp(−πη/5), with difference quotients in [exp(−100πη), exp(−πη/5)] and a unique fixed point. The time change dθ/dt = ηQ turns the periodic solution into a nonconstant periodic orbit of each of these flows in 𝒜η with minimal period T. Every trajectory of these flows starting in 𝒜η approaches this orbit at the explicit rate η log 5 · exp(−η²kt/25), where k is the speed relative to Fη (k = c at cap c), and every periodic trajectory starting in 𝒜η lies on it. The multiplier formula exp(∫₀^{2π} ∂ℓ(ηP/Q) dθ) ∈ (0,1) holds for the derivative of the one-turn map within the strip. Still missing are the strict contraction in x₃ along the orbit and the attraction of trajectories that start off the plane x₃ = 0, the transverse multiplier, and the identification of the scalar multiplier with a multiplier of the three-dimensional flow, which needs a section and smooth dependence on initial data. Forward invariance for the unit flow Fη itself, outside the clipped formulation, is also not proved.
- **The ten-loss construction.** The balancing result covers positive definiteness, the individual condition-number budget and the exact mean identity. The module Clipping.TenLoss adds the cancellation of the pair at zero, the planar formula with B_bal preserving the plane x₃ = 0, saturation, explicit uniform closeness of the two clipped gradients to ±ce, and convergence of the pair to zero in C¹ on bounded sets (values, full Fréchet derivatives and eventual smoothness). It also proves the cap scaling identity, the decomposition of the ten-loss field as (8/10)·c·Fη minus 1/10 of the pair on the saturated ball, the resulting C¹ convergence there, and persistence of an attracting fixed point for scalar maps under C¹-small perturbation. Global flows exist (`flow_losses` for equation (1) with any C² losses, `flow_eight` for the eight quadratics). Still missing are smooth dependence of the flows of the original and perturbed fields on initial data and on M, a local section transverse to the orbit with its implicit return time, the C¹ convergence of the return maps deduced from C¹ convergence of the fields, persistence on the two-dimensional section (multipliers inside the unit disk, invertibility of the derivative minus the identity), the reparametrization of orbits under cap scaling, and the identification of Bx ± Me₃ with the gradients of ½xᵀB_bal x ± Mx₃. Since the original periodic orbit is constructed (`orbit_exists`) but its hyperbolicity is proved only within the plane x₃ = 0, the existence of the attracting orbit of the ten-loss flow for large finite M remains outside scope.
