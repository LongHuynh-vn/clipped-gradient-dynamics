# The Sharp Condition-Number Threshold for Periodic Orbits in Per-Sample Clipped Gradient Flow

This index maps 653 Lean theorems to the paper’s numbered results. Section 2 develops the trace and circulation estimates for Theorem 1(1). Section 3 gives the eight-quadratic construction for Theorem 1(2) and the mean-conditioning extension for Theorem 1(3). Proposition 3 in Section 3.3 gives the explicit parameter choice.

The following twelve intermediate results in the proof of Theorem 1(1) are marked conditional because each takes as an explicit hypothesis a transported surface, a flow, or the existence of smooth flows that it does not construct, and its entry begins with the word Conditional. They are `transport_variation`, `transport_area_deriv`, `transport_circulation_bound`, `transport_cone_circulation`, `transport_energy_bound`, `transport_circulation_close`, `periodic_const_of_transport`, `periodic_const_of_flow`, `periodic_const_of_approx`, `periodic_const_of_smooth_flows`, `periodic_ball_const_of_smooth_flows` and `periodic_clipped_const_of_smooth_flows`. The hypothesis of the last three, that every smooth globally Lipschitz vector field has a global flow that is jointly C² in time and initial point, is proved in `smooth_flow_exists`. Theorem 1(1) therefore holds with no flow hypothesis: `periodic_clipped_const` states it with quadratic-form bounds on the Hessians and `periodic_clipped_const_eigenvalues` with the eigenvalue ratio of the paper. Theorem 1(2) and Theorem 1(3) are proved for every dimension d ≥ 3, every B > K∗ and every c > 0 as single statements: `sharpness_hyperbolic` and `mean_isotropy_hyperbolic` on any finite-dimensional real inner product space of dimension at least three, and `sharpness_euclidean_hyperbolic` and `mean_isotropy_euclidean_hyperbolic` on ℝ^d. In them one periodic orbit is both exponentially attracting (`AttractingPeriodicOrbit`) and hyperbolic in the sense that the derivative of the time-T map at a point of the orbit has the simple eigenvalue 1 and all other eigenvalues in the open unit disc (`HyperbolicAttractingOrbit`).

The full section formulation is proved by `sharpness_poincare` and `mean_isotropy_poincare`, with corresponding Euclidean statements. The transverse characteristic polynomial is (X − μ)(X − ν)(X − λ)^(d − 3). The new section on [orbital stability and asymptotic phase](#orbital-stability-and-asymptotic-phase) applies to these same orbits. The helper lemmas below that take a flow or section as input are applied to constructed witnesses. No external existence hypothesis remains in Theorem 1. For the alternative proof of part (3), `balanced_branch` fixes the original orbit and continues the attracting section fixed point to all sufficiently large finite M. See [persistence](#persistence-by-the-implicit-function-theorem) and [physical periods](#physical-periods-and-convergence).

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
| [Global solutions](#global-solutions-of-lipschitz-equations) | `ode_exists`, `ode_unique`, `ode_lipschitz_existsUnique`, `ode_linear_exists` |
| [Smooth dependence of flows](#smooth-dependence-of-flows-on-the-initial-point) | `flow_hasFDerivAt`, `flow_contDiff`, `lipschitz_flow_contDiff` |
| [Theorem 1(1)](#theorem-11-without-a-flow-hypothesis) | `smooth_flow_exists`, `periodic_clipped_const`, `periodic_clipped_const_eigenvalues` |
| [Analytic remainders](#analytic-remainders-and-normalized-drifts) | `binom_jet`, `tail_bound`, `remainder_tails`, `drift_signs`, `drift_contraction` |
| [Ten losses](#ten-losses-and-the-added-pair) | `pair_C1_small`, `pair_tendsto_C1`, `tenloss_C1` |
| [Flows](#flows-of-equation-1) | `flow_losses`, `flow_eight` |
| [Dynamics above the threshold](#dynamics-above-the-threshold) | `annulus_invariant`, `oneTurn_fixed`, `orbit_exists`, `hyperbolic_multiplier` |
| [Vertical contraction](#vertical-contraction-along-the-orbit) | `unit_block`, `vertical_rate_bound`, `orbit_vertical` |
| [Attraction off the plane](#attraction-off-the-plane) | `near_forward`, `near_vertical`, `orbit_near` |
| [Shifted planar dynamics](#shifted-planar-dynamics) | `shiftTurn_fixed`, `shift_orbit`, `shift_multiplier`, `shift_near_attract` |
| [Ten-loss orbit](#persistence-of-the-ten-loss-orbit) | `tenPair_plane`, `tenloss_orbit`, `tenloss_equation`, `tenloss_instance` |
| [Single statements](#theorem-12-and-13-as-single-statements) | `sharpness_three`, `mean_isotropy_three` |
| [Dimensions above three](#dimensions-above-three) | `sharpness`, `mean_isotropy`, `sharpness_euclidean`, `mean_isotropy_euclidean`, `block_attracting` |
| [Time-T map near an orbit](#derivative-of-the-time-t-map-near-an-orbit) | `local_flow_hasFDerivAt`, `ball_flow_hasFDerivAt`, `flow_fderiv_field` |
| [Hyperbolicity in the spectrum form](#hyperbolicity-in-the-spectrum-form) | `HyperbolicAttractingOrbit`, `sharpness_three_hyperbolic`, `mean_isotropy_three_hyperbolic`, `eight_hyperbolic`, `tenloss_hyperbolic`, `polar_return`, `shift_spectrum` |
| [Spectrum with an added block](#the-spectrum-with-an-added-symmetric-block) | `blockMap`, `block_spectrum`, `block_hyperbolic`, `commute_isometry_scalar` |
| [Hyperbolicity above three](#hyperbolicity-in-dimensions-above-three) | `sharpness_hyperbolic`, `mean_isotropy_hyperbolic`, `sharpness_euclidean_hyperbolic`, `mean_isotropy_euclidean_hyperbolic`, `model_hyperbolic`, `model_time_map`, `model_flow_isometry` |
| [Added factors](#variational-equation-of-the-added-block) | `added_field_deriv`, `added_cycle`, `eight_factored`, `ten_factored` |
| [Unit flow](#forward-invariance-for-the-unit-field) | `unit_forward`, `unit_annulus_invariant` |
| [Section](#implicit-section-return) | `implicit_crossing`, `poincare_charpoly`, `return_spectrum`, `factored_return` |
| [Theorem 1 with a return map](#theorem-1-with-a-transverse-return-map) | `sharpness_poincare`, `mean_isotropy_poincare`, `sharpness_euclidean_poincare`, `mean_isotropy_euclidean_poincare` |
| [Stability and phase](#orbital-stability-and-asymptotic-phase) | `adapted_norm`, `geometric_returns`, `crossing_offsets`, `paper_orbit_phase`, `phase_distance` |
| [Full polynomial](#expanded-floquet-formulas) | `eight_added_rate`, `added_variation`, `full_charpoly` |
| [Large-M limit](#the-reciprocal-parameter) | `smooth_shooting`, `uniform_C1_slice`, `moving_section`, `section_fixed_branch` |
| [Persistence](#persistence-by-the-implicit-function-theorem) | `pair_persistence`, `branch_limit`, `persistent_orbit`, `finite_return_regular`, `balanced_branch` |

### Reproduction

Lean and Mathlib are pinned to v4.37.0. The dependency manifest fixes Mathlib at `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. With Elan and Lake available, run the following in the project root. The first command retrieves matching compiled dependencies.

```sh
lake exe cache get
lake build
lake env lean Axioms.lean > AXIOMS.txt
```

[Clipping.lean](Clipping.lean) imports all proof modules. [Axioms.lean](Axioms.lean) queries every theorem. [AXIOMS.txt](AXIOMS.txt) contains the resulting dependency lists. Every list is exactly `[propext, Classical.choice, Quot.sound]`.

### Reading the statements

All declarations are in the `Clipping` namespace. Each section shows the relevant definitions and shared binders from its module, followed by the theorem headers without proof bodies. Lean generalizes only the section variables used in each header. Each entry states the matching formula or identifies an auxiliary implication, with differences in assumptions. The scope of each proof is described alongside its statements. The final [Not formalized](#not-formalized) list is empty for Theorem 1.

## Threshold and minimum

[Clipping.Threshold](Clipping/Threshold.lean)

In this section, the constant `K` always denotes K∗ = 5+4√2. The paper’s sample condition number is k = M/m. In particular `K` is never a variable global bound here (later sections reuse `K` as a local Lipschitz constant where bound in a header). Decimal literals in real expressions are exact rationals.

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

**Section 1.1, local Lipschitz continuity and boundedness of C_c.** If every gᵢ is C¹, for instance the gradient of a C² loss, then G is locally Lipschitz and bounded by c. The existence and uniqueness of global solutions that the paper deduces from these two properties are proved in `flow_losses`.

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

**Section 2.2, Theorem 1(1) for a Lipschitz field with equation (3) almost everywhere.** Conditional: every smooth k-Lipschitz field on E is assumed to have a jointly C² global flow. If G is globally k-Lipschitz with W² ≤ L·T for DG on every plane at almost every point of E, then every periodic solution of γ′ = −G(γ) is constant. Compared with the paper, the hypotheses are global and no ball is used. The hypothesis is proved in `smooth_flow_exists`, and `periodic_lipschitz_const` is the unconditional form.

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

**Section 2.2, Theorem 1(1) on the balls B ⊂ B′.** Conditional: every smooth k-Lipschitz field on E is assumed to have a jointly C² global flow. Let G be globally k-Lipschitz, pointing strictly outward on the sphere of radius r (so −G points inward), with W² ≤ L·T for DG at almost every point of the open ball of radius R > r. Then every periodic solution of γ′ = −G(γ) inside the closed ball of radius r is constant. The mollified fields keep the outward property, so their flows preserve the ball, and equation (3) is used only inside it; the balls are centred at 0. The hypothesis is proved in `smooth_flow_exists`, and `periodic_ball_const` is the unconditional form.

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

**Theorem 1(1), for the clipped flow of equation (1).** Conditional: every smooth globally Lipschitz field on E is assumed to have a jointly C² global flow. For C² losses on a finite-dimensional space with Hessians bounded below by aᵢ > 0 and pointwise bounds mᵢ(x) ≤ Hᵢ(x) ≤ Mᵢ(x), if Mᵢ(x)/mᵢ(x) ≤ K∗ everywhere or the dimension is at most 2, every periodic solution of equation (1) is constant. The losses, weights (pᵢ ≥ 0, sum 1) and threshold are those of the paper, with the pointwise ratio bound in place of K ≤ K∗. Inside the proof the field is composed with the projection onto a large ball, which makes it globally Lipschitz without changing it near the orbit, and `periodic_ball_const_of_smooth_flows` is applied with the inward ball of `inward_field`. The hypothesis is proved in `smooth_flow_exists`, and `periodic_clipped_const` is the unconditional form.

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

## Global solutions of Lipschitz equations

[Clipping.ODEGlobal](Clipping/ODEGlobal.lean)

General ODE results in a Banach space, with no clipping-specific content; the module imports only Mathlib. The field is time-dependent, continuous in time and Lipschitz in space, uniformly on compact time intervals, but need not be bounded (unlike `flow_exists`). A compact interval is cut into pieces of length at most 1/(2(K+1)), where Picard-Lindelöf applies on a ball whose radius is proportional to the length of the piece; the pieces are glued, the part before the initial time comes from the time-reversed field, and solutions on growing intervals are glued over ℝ by uniqueness. The autonomous globally Lipschitz field and the linear equation with continuous coefficient (operator and vector forms) follow. No statement is conditional.

```lean
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
```

### `ode_exists_local`

**Auxiliary, Section 2.2, flows of the smoothed fields in the proof of Theorem 1(1).** Local step with a uniform length: if the field is K-Lipschitz in space for times in [a, b] and 2K(b − a) ≤ 1, a solution from any point at time a lives on all of [a, b]. The length does not depend on the initial point.

```lean
theorem ode_exists_local [CompleteSpace E] {f : ℝ → E → E} (hc : ∀ x, Continuous fun t => f t x)
    {K : ℝ≥0} {a b : ℝ} (hab : a ≤ b) (hK : ∀ t ∈ Icc a b, LipschitzWith K (f t))
    (hKab : 2 * K * (b - a) ≤ 1) (y : E) :
    ∃ α : ℝ → E, α a = y ∧ ∀ t ∈ Icc a b, HasDerivWithinAt α (f t (α t)) (Icc a b) t
```

### `ode_glue`

**Auxiliary, Section 2.2, flows of the smoothed fields in the proof of Theorem 1(1).** Solutions on [c, d] and on [d, e] that agree at d combine into a solution on [c, e]. No Lipschitz condition is used.

```lean
theorem ode_glue {f : ℝ → E → E} {α β : ℝ → E} {c d e : ℝ} (hcd : c ≤ d) (hde : d ≤ e)
    (hα : ∀ t ∈ Icc c d, HasDerivWithinAt α (f t (α t)) (Icc c d) t)
    (hβ : ∀ t ∈ Icc d e, HasDerivWithinAt β (f t (β t)) (Icc d e) t) (hd : α d = β d) :
    ∀ t ∈ Icc c e, HasDerivWithinAt (fun s => if s ≤ d then α s else β s)
      (f t (if t ≤ d then α t else β t)) (Icc c e) t
```

### `ode_exists_Icc_right`

**Auxiliary, Section 2.2, flows of the smoothed fields in the proof of Theorem 1(1).** Forward existence on a compact interval: if the field is K-Lipschitz in space for times in [a, b], a solution starting at time a from any point lives on all of [a, b].

```lean
theorem ode_exists_Icc_right [CompleteSpace E] {f : ℝ → E → E}
    (hc : ∀ x, Continuous fun t => f t x) {K : ℝ≥0} {a b : ℝ} (hab : a ≤ b)
    (hK : ∀ t ∈ Icc a b, LipschitzWith K (f t)) (y : E) :
    ∃ α : ℝ → E, α a = y ∧ ∀ t ∈ Icc a b, HasDerivWithinAt α (f t (α t)) (Icc a b) t
```

### `ode_exists_Icc_left`

**Auxiliary, Section 2.2, flows of the smoothed fields in the proof of Theorem 1(1).** Backward existence on a compact interval: a solution ending at time b at any point lives on all of [a, b]. Lean derives it from the forward statement for the field (t, x) ↦ −f(−t, x).

```lean
theorem ode_exists_Icc_left [CompleteSpace E] {f : ℝ → E → E}
    (hc : ∀ x, Continuous fun t => f t x) {K : ℝ≥0} {a b : ℝ} (hab : a ≤ b)
    (hK : ∀ t ∈ Icc a b, LipschitzWith K (f t)) (y : E) :
    ∃ α : ℝ → E, α b = y ∧ ∀ t ∈ Icc a b, HasDerivWithinAt α (f t (α t)) (Icc a b) t
```

### `ode_exists_Icc`

**Auxiliary, Section 2.2, flows of the smoothed fields in the proof of Theorem 1(1).** Existence on a compact interval through any point at any time t₀ ∈ [a, b], for a field that is K-Lipschitz in space for times in [a, b].

```lean
theorem ode_exists_Icc [CompleteSpace E] {f : ℝ → E → E} (hc : ∀ x, Continuous fun t => f t x)
    {K : ℝ≥0} {a b : ℝ} (hK : ∀ t ∈ Icc a b, LipschitzWith K (f t)) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (x₀ : E) :
    ∃ α : ℝ → E, α t₀ = x₀ ∧ ∀ t ∈ Icc a b, HasDerivWithinAt α (f t (α t)) (Icc a b) t
```

### `ode_exists`

**Auxiliary, Section 2.2, flows of the smoothed fields in the proof of Theorem 1(1).** Global existence: a time-dependent field that is continuous in time and Lipschitz in space, uniformly on compact time intervals, has a solution on all of ℝ through every point. No bound on the field is assumed.

```lean
theorem ode_exists [CompleteSpace E] {f : ℝ → E → E} (hc : ∀ x, Continuous fun t => f t x)
    (hl : ∀ T : ℝ, ∃ K : ℝ≥0, ∀ t ∈ Icc (-T) T, LipschitzWith K (f t)) (t₀ : ℝ) (x₀ : E) :
    ∃ γ : ℝ → E, γ t₀ = x₀ ∧ ∀ t, HasDerivAt γ (f t (γ t)) t
```

### `ode_unique`

**Auxiliary, Section 2.2, flows of the smoothed fields in the proof of Theorem 1(1).** Global uniqueness under the same Lipschitz condition: two solutions on ℝ that agree at one time coincide. Completeness of the space is not needed.

```lean
theorem ode_unique {f : ℝ → E → E}
    (hl : ∀ T : ℝ, ∃ K : ℝ≥0, ∀ t ∈ Icc (-T) T, LipschitzWith K (f t)) {γ δ : ℝ → E}
    (hγ : ∀ t, HasDerivAt γ (f t (γ t)) t) (hδ : ∀ t, HasDerivAt δ (f t (δ t)) t) {t₀ : ℝ}
    (h0 : γ t₀ = δ t₀) : γ = δ
```

### `ode_lipschitz_existsUnique`

**Auxiliary, Section 2.2, flows of the smoothed fields in the proof of Theorem 1(1).** An autonomous globally Lipschitz field has exactly one solution on ℝ through each point. This is the existence of the flow of a smoothed field.

```lean
theorem ode_lipschitz_existsUnique [CompleteSpace E] {F : E → E} {K : ℝ≥0}
    (hF : LipschitzWith K F) (x₀ : E) :
    ∃! γ : ℝ → E, γ 0 = x₀ ∧ ∀ t, HasDerivAt γ (F (γ t)) t
```

### `ode_linear_lipschitz`

**Auxiliary, Section 2.2, flows of the smoothed fields in the proof of Theorem 1(1), variational equation.** A continuous family of operators A is uniformly Lipschitz on [−T, T], both acting on vectors and acting on operators by U ↦ A t ∘ U.

```lean
theorem ode_linear_lipschitz {A : ℝ → E →L[ℝ] E} (hA : Continuous A) (T : ℝ) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc (-T) T,
      LipschitzWith K (A t) ∧ LipschitzWith K fun U : E →L[ℝ] E => A t ∘L U
```

### `ode_linear_exists`

**Auxiliary, Section 2.2, flows of the smoothed fields in the proof of Theorem 1(1), variational equation.** Fundamental solution of a linear equation with continuous coefficient: a family of operators U on ℝ with U 0 = id and U′ t = A t ∘ U t. With A t the derivative of the field along a trajectory, this is the derivative of the flow in its initial point.

```lean
theorem ode_linear_exists [CompleteSpace E] {A : ℝ → E →L[ℝ] E} (hA : Continuous A) :
    ∃ U : ℝ → E →L[ℝ] E, U 0 = ContinuousLinearMap.id ℝ E ∧ ∀ t, HasDerivAt U (A t ∘L U t) t
```

### `ode_linear_unique`

**Auxiliary, Section 2.2, flows of the smoothed fields in the proof of Theorem 1(1), variational equation.** Two solutions on ℝ of U′ t = A t ∘ U t that agree at one time coincide.

```lean
theorem ode_linear_unique {A : ℝ → E →L[ℝ] E} (hA : Continuous A) {U V : ℝ → E →L[ℝ] E}
    (hU : ∀ t, HasDerivAt U (A t ∘L U t) t) (hV : ∀ t, HasDerivAt V (A t ∘L V t) t) {t₀ : ℝ}
    (h0 : U t₀ = V t₀) : U = V
```

### `ode_linear_existsUnique`

**Auxiliary, Section 2.2, flows of the smoothed fields in the proof of Theorem 1(1), variational equation.** The fundamental solution is unique.

```lean
theorem ode_linear_existsUnique [CompleteSpace E] {A : ℝ → E →L[ℝ] E} (hA : Continuous A) :
    ∃! U : ℝ → E →L[ℝ] E, U 0 = ContinuousLinearMap.id ℝ E ∧ ∀ t, HasDerivAt U (A t ∘L U t) t
```

### `ode_linear_vector_exists`

**Auxiliary, Section 2.2, flows of the smoothed fields in the proof of Theorem 1(1), variational equation.** Through every vector v₀ at every time t₀ there is a solution of v′ t = A t (v t) on all of ℝ.

```lean
theorem ode_linear_vector_exists [CompleteSpace E] {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    (t₀ : ℝ) (v₀ : E) : ∃ v : ℝ → E, v t₀ = v₀ ∧ ∀ t, HasDerivAt v (A t (v t)) t
```

### `ode_linear_vector_unique`

**Auxiliary, Section 2.2, flows of the smoothed fields in the proof of Theorem 1(1), variational equation.** Two solutions on ℝ of v′ t = A t (v t) that agree at one time coincide.

```lean
theorem ode_linear_vector_unique {A : ℝ → E →L[ℝ] E} (hA : Continuous A) {v w : ℝ → E}
    (hv : ∀ t, HasDerivAt v (A t (v t)) t) (hw : ∀ t, HasDerivAt w (A t (w t)) t) {t₀ : ℝ}
    (h0 : v t₀ = w t₀) : v = w
```

### `ode_linear_apply`

**Auxiliary, Section 2.2, flows of the smoothed fields in the proof of Theorem 1(1), variational equation.** A solution of the operator form applied to a fixed vector solves the vector form, so t ↦ U t v₀ is the solution through v₀ when U 0 = id.

```lean
theorem ode_linear_apply {A U : ℝ → E →L[ℝ] E} (hU : ∀ t, HasDerivAt U (A t ∘L U t) t) (v₀ : E) :
    ∀ t, HasDerivAt (fun s => U s v₀) (A t (U t v₀)) t
```

## Smooth dependence of flows on the initial point

[Clipping.ODEFlowDeriv](Clipping/ODEFlowDeriv.lean), [Clipping.ODEFlow](Clipping/ODEFlow.lean)

These two modules contain no clipping. They prove that a global flow of a C^n vector field on a finite-dimensional real normed space is jointly C^n in time and initial point, for 1 ≤ n ≤ ∞, and that a globally Lipschitz C^n field has such a flow. This supplies the smooth flows of the mollified fields that Section 2.2 uses without proof. A global flow of G is a map ψ : ℝ → X → X with ψ 0 p = p such that t ↦ ψ t p solves x′ = G(x) on all of ℝ for every p; no growth, boundedness or continuity of ψ in p is assumed, and these are proved. Time estimates are on symmetric intervals |t| ≤ T. The derivative of ψ t at p is characterized as the solution U of the variational equation U′ = DG(ψ t p) ∘ U, U(0) = id, among maps into the continuous linear maps X →L[ℝ] X. The first module takes all solutions as given; the second uses the existence theorems of the previous section for the linear variational equation and for the globally Lipschitz field. The binders below belong to consecutive sections of the two modules (Grönwall estimates, uniform estimates on balls, flows, globally Lipschitz fields); each header uses only the binders of its own section. `gronwallBound` is Mathlib's. No statement is conditional.

```lean
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {G : X → X} {ψ : ℝ → X → X}
```

### `gronwallBound_le_mul_exp`

**Auxiliary, Section 2.2 (Grönwall's inequality).** For K ≥ 0 and ε ≥ 0, Mathlib's Grönwall bound with initial value δ, rate K and forcing ε is at most (δ + εx)·exp(Kx). This replaces the case distinction K = 0 or K ≠ 0 by one explicit majorant.

```lean
theorem gronwallBound_le_mul_exp {δ K ε x : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε) :
    gronwallBound δ K ε x ≤ (δ + ε * x) * Real.exp (K * x)
```

### `norm_le_mul_exp_of_norm_deriv_le`

**Auxiliary, Section 2.2 (Grönwall's inequality).** Two-sided form: if z is differentiable on ℝ with ‖z′‖ ≤ K‖z‖ + ε for |t| ≤ T, then ‖z(t)‖ ≤ (‖z(0)‖ + εT)·exp(KT) for |t| ≤ T. Negative times are handled by reversing time. Holds in any real normed space.

```lean
theorem norm_le_mul_exp_of_norm_deriv_le {z z' : ℝ → E} {K ε T : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hz : ∀ t, HasDerivAt z (z' t) t) (hb : ∀ t, |t| ≤ T → ‖z' t‖ ≤ K * ‖z t‖ + ε) {t : ℝ}
    (ht : |t| ≤ T) : ‖z t‖ ≤ (‖z 0‖ + ε * T) * Real.exp (K * T)
```

### `norm_le_of_norm_deriv_le_of_norm_le`

**Auxiliary, Section 2.2 (Grönwall's inequality).** Form below a threshold: if ‖z′‖ ≤ K‖z‖ is known only at the times |t| ≤ T where ‖z(t)‖ ≤ ρ, and ‖z(0)‖ ≤ ρ·exp(−(K+1)T), then ‖z(t)‖ ≤ ρ for |t| ≤ T. This is the continuation argument that keeps a trajectory in the region where the field is Lipschitz.

```lean
theorem norm_le_of_norm_deriv_le_of_norm_le {z z' : ℝ → E} {K ρ T : ℝ} (hK : 0 ≤ K)
    (hρ : 0 < ρ) (hz : ∀ t, HasDerivAt z (z' t) t)
    (hb : ∀ t, |t| ≤ T → ‖z t‖ ≤ ρ → ‖z' t‖ ≤ K * ‖z t‖)
    (h0 : ‖z 0‖ ≤ ρ * Real.exp (-((K + 1) * T))) {t : ℝ} (ht : |t| ≤ T) : ‖z t‖ ≤ ρ
```

### `linear_flow_norm_le`

**Auxiliary, Section 2.2 (the flow derivative).** A solution of the linear equation U′ = A(t) ∘ U with ‖A(t)‖ ≤ M for |t| ≤ T satisfies ‖U(t)‖ ≤ ‖U(0)‖·exp(MT) there. The values U(t) are continuous linear maps from any normed space F into E.

```lean
theorem linear_flow_norm_le {A : ℝ → E →L[ℝ] E} {U : ℝ → F →L[ℝ] E} {M T : ℝ} (hM : 0 ≤ M)
    (hU : ∀ t, HasDerivAt U (A t ∘L U t) t) (hA : ∀ t, |t| ≤ T → ‖A t‖ ≤ M) {t : ℝ}
    (ht : |t| ≤ T) : ‖U t‖ ≤ ‖U 0‖ * Real.exp (M * T)
```

### `linear_flow_dist_le`

**Auxiliary, Section 2.2 (the flow derivative).** Dependence of a linear equation on its coefficient: if U′ = A ∘ U and V′ = B ∘ V with ‖A‖ ≤ M, ‖A − B‖ ≤ η and ‖V‖ ≤ N for |t| ≤ T, then ‖U(t) − V(t)‖ ≤ (‖U(0) − V(0)‖ + ηNT)·exp(MT) there.

```lean
theorem linear_flow_dist_le {A B : ℝ → E →L[ℝ] E} {U V : ℝ → F →L[ℝ] E} {M N η T : ℝ}
    (hM : 0 ≤ M) (hN : 0 ≤ N) (hη : 0 ≤ η) (hU : ∀ t, HasDerivAt U (A t ∘L U t) t)
    (hV : ∀ t, HasDerivAt V (B t ∘L V t) t) (hA : ∀ t, |t| ≤ T → ‖A t‖ ≤ M)
    (hAB : ∀ t, |t| ≤ T → ‖A t - B t‖ ≤ η) (hVN : ∀ t, |t| ≤ T → ‖V t‖ ≤ N) {t : ℝ}
    (ht : |t| ≤ T) : ‖U t - V t‖ ≤ (‖U 0 - V 0‖ + η * N * T) * Real.exp (M * T)
```

### `fderiv_bound_ball`

**Auxiliary, Section 2.2 (smooth fields on a ball).** A C¹ map on a finite-dimensional space has a derivative bounded by some M ≥ 0 on the ball of radius R, and is M-Lipschitz there.

```lean
theorem fderiv_bound_ball {G : X → Y} (hG : ContDiff ℝ 1 G) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ y, ‖y‖ ≤ R → ‖fderiv ℝ G y‖ ≤ M) ∧
      ∀ y y', ‖y‖ ≤ R → ‖y'‖ ≤ R → ‖G y' - G y‖ ≤ M * ‖y' - y‖
```

### `fderiv_remainder_uniform`

**Auxiliary, Section 2.2 (smooth fields on a ball).** Uniform differentiability on a ball: for ε > 0 there is δ > 0 with ‖G(y′) − G(y) − DG(y)(y′ − y)‖ ≤ ε‖y′ − y‖ whenever ‖y‖ ≤ R and ‖y′ − y‖ ≤ δ. The point y′ need not lie in the ball.

```lean
theorem fderiv_remainder_uniform {G : X → Y} (hG : ContDiff ℝ 1 G) (R : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ y y' : X, ‖y‖ ≤ R → ‖y' - y‖ ≤ δ →
      ‖G y' - G y - fderiv ℝ G y (y' - y)‖ ≤ ε * ‖y' - y‖
```

### `fderiv_uniform_ball`

**Auxiliary, Section 2.2 (smooth fields on a ball).** The derivative of a C¹ map on a finite-dimensional space is uniformly continuous on every ball, in ε, δ form with non-strict inequalities.

```lean
theorem fderiv_uniform_ball {G : X → Y} (hG : ContDiff ℝ 1 G) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y y' : X, ‖y‖ ≤ R → ‖y'‖ ≤ R → ‖y' - y‖ ≤ δ →
      ‖fderiv ℝ G y' - fderiv ℝ G y‖ ≤ ε
```

### `continuous_of_uniform_in_time`

**Auxiliary, Section 2.2 (joint regularity of a flow).** A family f(t, p) that is continuous in t for every p, and continuous in p uniformly for t in every interval |t| ≤ T, is jointly continuous. The parameter space and the target are pseudometric spaces.

```lean
theorem continuous_of_uniform_in_time {P Z : Type*} [PseudoMetricSpace P] [PseudoMetricSpace Z]
    {f : ℝ → P → Z} (ht : ∀ p, Continuous fun t => f t p)
    (hp : ∀ (T : ℝ) (p₀ : P) (ε : ℝ), 0 < ε → ∃ δ > 0, ∀ t p, |t| ≤ T → dist p p₀ ≤ δ →
      dist (f t p) (f t p₀) ≤ ε) : Continuous fun q : ℝ × P => f q.1 q.2
```

### `contDiff_succ_of_partial`

**Auxiliary, Section 2.2 (joint regularity of a flow).** If f(t, p) has derivative g(t, p) in the real variable t and Fréchet derivative U(t, p) in p, and g and U are jointly C^n, then f is jointly C^(n+1). The parameter space P is any real normed space; for n = 0 this is the statement that continuous partial derivatives give a C¹ map.

```lean
theorem contDiff_succ_of_partial {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ}
    {f g : ℝ → P → Y} {U : ℝ → P → P →L[ℝ] Y}
    (hg : ∀ t p, HasDerivAt (fun s => f s p) (g t p) t) (hU : ∀ t p, HasFDerivAt (f t) (U t p) p)
    (hgn : ContDiff ℝ n fun q : ℝ × P => g q.1 q.2)
    (hUn : ContDiff ℝ n fun q : ℝ × P => U q.1 q.2) :
    ContDiff ℝ (n + 1) fun q : ℝ × P => f q.1 q.2
```

### `flow_bounded`

**Auxiliary, Section 2.2 (the smooth flow Φ).** A global flow of a C¹ field on a finite-dimensional space is bounded on bounded sets over compact time intervals. Near each initial point the trajectories stay within distance one of its trajectory, by the threshold form of Grönwall's inequality, and a ball is covered by finitely many such neighbourhoods. The field need not be bounded or globally Lipschitz.

```lean
theorem flow_bounded (hG : ContDiff ℝ 1 G)
    (hψ : ∀ t p, HasDerivAt (fun s => ψ s p) (G (ψ t p)) t) (h0 : ∀ p, ψ 0 p = p) (T R : ℝ) :
    ∃ R' : ℝ, ∀ t p, |t| ≤ T → ‖p‖ ≤ R → ‖ψ t p‖ ≤ R'
```

### `flow_dist_le`

**Auxiliary, Section 2.2 (the smooth flow Φ).** Lipschitz dependence on the initial point: for all T and R there is C ≥ 0 with ‖ψ t p − ψ t q‖ ≤ C‖p − q‖ for |t| ≤ T and p, q in the ball of radius R.

```lean
theorem flow_dist_le (hG : ContDiff ℝ 1 G)
    (hψ : ∀ t p, HasDerivAt (fun s => ψ s p) (G (ψ t p)) t) (h0 : ∀ p, ψ 0 p = p) (T R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t p q, |t| ≤ T → ‖p‖ ≤ R → ‖q‖ ≤ R →
      ‖ψ t p - ψ t q‖ ≤ C * ‖p - q‖
```

### `flow_continuous`

**Auxiliary, Section 2.2 (the smooth flow Φ).** A global flow of a C¹ field on a finite-dimensional space is jointly continuous in time and initial point.

```lean
theorem flow_continuous (hG : ContDiff ℝ 1 G)
    (hψ : ∀ t p, HasDerivAt (fun s => ψ s p) (G (ψ t p)) t) (h0 : ∀ p, ψ 0 p = p) :
    Continuous fun q : ℝ × X => ψ q.1 q.2
```

### `flow_hasFDerivAt`

**Auxiliary, Section 2.2 (the flow derivative).** Differentiability in the initial point: if U solves the variational equation U′ = DG(ψ t p) ∘ U with U(0) = id along the trajectory of p, then ψ t has Fréchet derivative U(t) at p, for every t. The solution U is a hypothesis here; its existence is `variational_exists`.

```lean
theorem flow_hasFDerivAt (hG : ContDiff ℝ 1 G)
    (hψ : ∀ t p, HasDerivAt (fun s => ψ s p) (G (ψ t p)) t) (h0 : ∀ p, ψ 0 p = p) {p : X}
    {U : ℝ → X →L[ℝ] X} (hU : ∀ t, HasDerivAt U (fderiv ℝ G (ψ t p) ∘L U t) t)
    (hU0 : U 0 = ContinuousLinearMap.id ℝ X) (t : ℝ) : HasFDerivAt (ψ t) (U t) p
```

### `variational_bounded`

**Auxiliary, Section 2.2 (the flow derivative).** Solutions of the variational equation with U(0) = id are bounded in operator norm for |t| ≤ T and initial points in the ball of radius R.

```lean
theorem variational_bounded (hG : ContDiff ℝ 1 G)
    (hψ : ∀ t p, HasDerivAt (fun s => ψ s p) (G (ψ t p)) t) (h0 : ∀ p, ψ 0 p = p)
    {U : ℝ → X → X →L[ℝ] X}
    (hU : ∀ t p, HasDerivAt (fun s => U s p) (fderiv ℝ G (ψ t p) ∘L U t p) t)
    (hU0 : ∀ p, U 0 p = ContinuousLinearMap.id ℝ X) (T R : ℝ) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ t p, |t| ≤ T → ‖p‖ ≤ R → ‖U t p‖ ≤ N
```

### `variational_continuous`

**Auxiliary, Section 2.2 (the flow derivative).** Solutions of the variational equation with U(0) = id are jointly continuous in time and initial point, as maps into the continuous linear maps with the operator norm.

```lean
theorem variational_continuous (hG : ContDiff ℝ 1 G)
    (hψ : ∀ t p, HasDerivAt (fun s => ψ s p) (G (ψ t p)) t) (h0 : ∀ p, ψ 0 p = p)
    {U : ℝ → X → X →L[ℝ] X}
    (hU : ∀ t p, HasDerivAt (fun s => U s p) (fderiv ℝ G (ψ t p) ∘L U t p) t)
    (hU0 : ∀ p, U 0 p = ContinuousLinearMap.id ℝ X) :
    Continuous fun q : ℝ × X => U q.1 q.2
```

### `variational_exists`

**Auxiliary, Section 2.2 (the flow derivative).** Along any flow of a C¹ field on a finite-dimensional space, the variational equation has a solution with U(0) = id for every initial point. This is `ode_linear_exists` applied to A(t) = DG(ψ t p).

```lean
theorem variational_exists (hG : ContDiff ℝ 1 G)
    (hψ : ∀ t p, HasDerivAt (fun s => ψ s p) (G (ψ t p)) t) :
    ∃ U : ℝ → X → X →L[ℝ] X, (∀ p, U 0 p = ContinuousLinearMap.id ℝ X) ∧
      ∀ t p, HasDerivAt (fun s => U s p) (fderiv ℝ G (ψ t p) ∘L U t p) t
```

### `flow_contDiff_succ`

**Auxiliary, Section 2.2 (the smooth flow Φ).** A global flow of a C^(n+1) field on a finite-dimensional space is jointly C^(n+1), for every natural n. The proof is by induction on n over all finite-dimensional spaces: the pair (ψ, Dψ·v) is a global flow of the field (y, v) ↦ (G(y), DG(y)v) on X × X, which is C^n but in general not globally Lipschitz.

```lean
theorem flow_contDiff_succ (n : ℕ) (hG : ContDiff ℝ (n + 1) G)
    (hψ : ∀ t p, HasDerivAt (fun s => ψ s p) (G (ψ t p)) t) (h0 : ∀ p, ψ 0 p = p) :
    ContDiff ℝ (n + 1) fun q : ℝ × X => ψ q.1 q.2
```

### `flow_contDiff`

**Auxiliary, Section 2.2 (the smooth flow Φ).** A global flow of a C^n field on a finite-dimensional real normed space is jointly C^n in time and initial point, for every n in ℕ ∪ {∞} with n ≥ 1. The only hypotheses are the regularity of the field and that ψ is a global flow.

```lean
theorem flow_contDiff {n : ℕ∞} (hn : n ≠ 0) (hG : ContDiff ℝ n G)
    (hψ : ∀ t p, HasDerivAt (fun s => ψ s p) (G (ψ t p)) t) (h0 : ∀ p, ψ 0 p = p) :
    ContDiff ℝ n fun q : ℝ × X => ψ q.1 q.2
```

### `flow_fderiv_variational`

**Auxiliary, Section 2.2 (the flow derivative).** For a global flow of a C¹ field on a finite-dimensional space, every ψ t is differentiable, its derivative at time 0 is the identity, t ↦ D(ψ t)(p) solves the variational equation, and (t, p) ↦ D(ψ t)(p) is jointly continuous. This states the previous results with Mathlib's `fderiv` and no auxiliary solution.

```lean
theorem flow_fderiv_variational (hG : ContDiff ℝ 1 G)
    (hψ : ∀ t p, HasDerivAt (fun s => ψ s p) (G (ψ t p)) t) (h0 : ∀ p, ψ 0 p = p) :
    (∀ t, Differentiable ℝ (ψ t)) ∧ (∀ p, fderiv ℝ (ψ 0) p = ContinuousLinearMap.id ℝ X) ∧
      (∀ t p, HasDerivAt (fun s => fderiv ℝ (ψ s) p)
        (fderiv ℝ G (ψ t p) ∘L fderiv ℝ (ψ t) p) t) ∧
      Continuous fun q : ℝ × X => fderiv ℝ (ψ q.1) q.2
```

### `lipschitz_flow_norm_le`

**Auxiliary, Section 2.2 (Grönwall's inequality).** Growth for a globally K-Lipschitz field: a solution of γ′ = F(γ) on ℝ satisfies ‖γ(t)‖ ≤ (‖γ(0)‖ + ‖F(0)‖T)·exp(KT) for |t| ≤ T. Holds in any real normed space.

```lean
theorem lipschitz_flow_norm_le {F : E → E} {K : ℝ≥0} (hF : LipschitzWith K F) {γ : ℝ → E}
    (hγ : ∀ t, HasDerivAt γ (F (γ t)) t) {t T : ℝ} (ht : |t| ≤ T) :
    ‖γ t‖ ≤ (‖γ 0‖ + ‖F 0‖ * T) * Real.exp (K * T)
```

### `lipschitz_flow_dist_le`

**Auxiliary, Section 2.2 (Grönwall's inequality).** Dependence on the initial point for a globally K-Lipschitz field: two solutions on ℝ satisfy ‖γ(t) − δ(t)‖ ≤ ‖γ(0) − δ(0)‖·exp(KT) for |t| ≤ T, in both time directions. Holds in any real normed space.

```lean
theorem lipschitz_flow_dist_le {F : E → E} {K : ℝ≥0} (hF : LipschitzWith K F) {γ δ : ℝ → E}
    (hγ : ∀ t, HasDerivAt γ (F (γ t)) t) (hδ : ∀ t, HasDerivAt δ (F (δ t)) t) {t T : ℝ}
    (ht : |t| ≤ T) : ‖γ t - δ t‖ ≤ ‖γ 0 - δ 0‖ * Real.exp (K * T)
```

### `lipschitz_flow_contDiff`

**Section 2.2, the smooth flow Φ of the mollified field.** A globally Lipschitz vector field of class C^n on a finite-dimensional real normed space, n in ℕ ∪ {∞} with n ≥ 1, has a global flow Φ that is jointly C^n in time and initial point. The paper uses this for the mollified field without proof; Lean proves it for every such field and in every degree of smoothness.

```lean
theorem lipschitz_flow_contDiff {n : ℕ∞} (hn : n ≠ 0) {F : X → X} {K : ℝ≥0}
    (hF : ContDiff ℝ n F) (hK : LipschitzWith K F) :
    ∃ Φ : ℝ → X → X, ContDiff ℝ n (fun q : ℝ × X => Φ q.1 q.2) ∧
      (∀ t x, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t) ∧ ∀ x, Φ 0 x = x
```

## Theorem 1(1) without a flow hypothesis

[Clipping.StokesFlow](Clipping/StokesFlow.lean)

The setting and notation are those of the section on Stokes' identity and transported surfaces: E is a finite-dimensional real inner product space, μ an additive Haar measure, `T` and `W` the trace and skew part on a plane, `K` the constant K∗ = 5+4√2, and `weightedField p c g` the field G of equation (1). The module combines the conditional theorems of that section with the flows of the previous section. No statement is conditional: the second, third and fourth theorems below are the corresponding conditional theorems with the hypothesis `hflows` removed, and the last one states Theorem 1(1) with the eigenvalues of the Hessians, as in the paper. There the Hessian of fᵢ at x is the linear operator `fderiv ℝ (gradient (f i)) x`, the derivative of the gradient, and an eigenvalue is a real number with `Module.End.HasEigenvalue`.

```lean
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
```

### `smooth_flow_exists`

**Section 2.2, the smooth flow Φ of the mollified field.** Every smooth globally Lipschitz field F on E has a global flow of x′ = −F(x) that is jointly C² in time and initial point. This is exactly the hypothesis `hflows` of the three conditional theorems, for every Lipschitz constant k.

```lean
theorem smooth_flow_exists (k : ℝ≥0) (F : E → E) (hF : ContDiff ℝ ∞ F)
    (hk : LipschitzWith k F) : ∃ Φ : ℝ → E → E,
      ContDiff ℝ 2 (fun q : ℝ × E => Φ q.1 q.2) ∧
      (∀ τ x, HasDerivAt (fun r => Φ r x) (-F (Φ τ x)) τ) ∧ ∀ x, Φ 0 x = x
```

### `periodic_lipschitz_const`

**Section 2.2, Theorem 1(1) for a Lipschitz field with equation (3) almost everywhere.** If G is globally k-Lipschitz with W² ≤ L·T for DG on every plane at almost every point of E, then every periodic solution of γ′ = −G(γ) is constant. Compared with the paper, the hypotheses are global and no ball is used. This is `periodic_const_of_smooth_flows` with no flow hypothesis.

```lean
theorem periodic_lipschitz_const [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {G : E → E} {k : ℝ≥0} {L P : ℝ} {γ : ℝ → E} (hG : LipschitzWith k G)
    (hL : 0 ≤ L)
    (hskew : ∀ᵐ x ∂μ, ∀ e v : E, ‖e‖ = 1 → ‖v‖ = 1 → ⟪e, v⟫ = 0 →
      W (fderiv ℝ G x) e v ^ 2 ≤ L * T (fderiv ℝ G x) e v)
    (hP : 0 < P) (hγ : ∀ t, HasDerivAt γ (-G (γ t)) t) (hper : ∀ t, γ (t + P) = γ t) (t : ℝ) :
    γ t = γ 0
```

### `periodic_ball_const`

**Section 2.2, Theorem 1(1) on the balls B ⊂ B′.** Let G be globally k-Lipschitz, pointing strictly outward on the sphere of radius r (so −G points inward), with W² ≤ L·T for DG at almost every point of the open ball of radius R > r. Then every periodic solution of γ′ = −G(γ) inside the closed ball of radius r is constant. The balls are centred at 0. This is `periodic_ball_const_of_smooth_flows` with no flow hypothesis.

```lean
theorem periodic_ball_const [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {G : E → E} {k : ℝ≥0} {L P r R : ℝ} {γ : ℝ → E}
    (hG : LipschitzWith k G) (hL : 0 ≤ L) (hrR : r < R)
    (hskew : ∀ᵐ x ∂μ, ‖x‖ < R → ∀ e v : E, ‖e‖ = 1 → ‖v‖ = 1 → ⟪e, v⟫ = 0 →
      W (fderiv ℝ G x) e v ^ 2 ≤ L * T (fderiv ℝ G x) e v)
    (hin : ∀ x, ‖x‖ = r → 0 < ⟪x, G x⟫)
    (hP : 0 < P) (hγ : ∀ t, HasDerivAt γ (-G (γ t)) t) (hper : ∀ t, γ (t + P) = γ t)
    (hγr : ∀ t, ‖γ t‖ ≤ r) (t : ℝ) : γ t = γ 0
```

### `periodic_clipped_const`

**Theorem 1(1), for the clipped flow of equation (1), with form bounds.** For C² losses on a finite-dimensional inner product space with Hessians bounded below by aᵢ > 0 and pointwise bounds mᵢ(x) ≤ Hᵢ(x) ≤ Mᵢ(x), if Mᵢ(x)/mᵢ(x) ≤ K∗ everywhere or the dimension is at most 2, every periodic solution of equation (1) is constant. The losses, weights (pᵢ ≥ 0, sum 1) and threshold are those of the paper, with the bounds mᵢ, Mᵢ on the Hessian forms as data in place of the eigenvalues; `periodic_clipped_const_eigenvalues` removes them. No flow is assumed: the statement uses a given periodic solution, and the flows of the mollified fields inside the proof come from `lipschitz_flow_contDiff`.

```lean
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
    (hper : ∀ t, γ (t + P) = γ t) (t : ℝ) : γ t = γ 0
```

### `periodic_clipped_const_eigenvalues`

**Theorem 1(1).** Let the losses fᵢ be C² with D²fᵢ(x)[v,v] ≥ aᵢ‖v‖², aᵢ > 0, on a finite-dimensional inner product space, with weights pᵢ ≥ 0 of sum 1 and c > 0. If any two eigenvalues μ, ν of every Hessian Hᵢ(x) satisfy μ ≤ K∗ν, which is λmax(Hᵢ(x))/λmin(Hᵢ(x)) ≤ K∗ for all i and x, that is K ≤ K∗, or if the dimension is at most 2, then every periodic solution of equation (1) is constant. In dimension at most 2 nothing is assumed about K, where the paper asks for K finite. Lean takes for mᵢ(x) and Mᵢ(x) the infimum and supremum of the Rayleigh quotient of Hᵢ(x), which are eigenvalues of this symmetric operator, and applies `periodic_clipped_const`.

```lean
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

**Section 3.3, hyperbolic attraction in the proof of Proposition 3.** In the coordinate ℓ = log s the derivatives of P and Q are s∂ₛP and s∂ₛQ, and ∂_ℓ(ηP/Q) < 0 at every point of the scaled annulus. This is the integrand of the multiplier formula. The trajectory, the integral and the one-turn map are constructed in [Dynamics above the threshold](#dynamics-above-the-threshold) (`hyperbolic_multiplier`).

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

**Section 3.4, cap scaling in the completion of Theorem 1(2).** C_c(2cg) = 2cC_{1/2}(g) for c > 0, the identity behind multiplying all eight losses by 2c. The reparametrization of orbits is in `flow_rescale` and `flow_cap_scale`, used in `orbit_exists`.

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

**Section 3.4, proof of Theorem 1(3).** As M → ∞ the ten-loss field tends uniformly to (8/10)·c·Fη on the closed ball ‖x‖ ≤ η, and on the open ball the difference is eventually smooth with full derivative tending uniformly to zero. Lean allows any continuous linear B and unit e, with 0 ≤ η ≤ 10⁻¹⁰ and c > 0. The open ball is a neighborhood of each of its compact subsets; that the periodic orbit lies in it follows from `orbit_near`, which places the orbit strictly inside the annulus.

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

**Section 3.4, persistence step in the proof of Theorem 1(3).** If f(s₀) = s₀, |f′(s₀)| < 1 and f′ is continuous at s₀, then for each ε > 0 there are r ≤ ε and δ > 0 such that every g that is differentiable on [s₀−r,s₀+r] and δ-close to f in value and derivative there has a unique fixed point in that interval, again with |g′| < 1. This is the one-dimensional version of the persistence argument. The paper’s return map acts on a two-dimensional section and is not constructed; `tenloss_orbit` obtains the ten-loss orbit by a different route.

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

## Vertical contraction along the orbit

[Clipping.DynamicsVertical](Clipping/DynamicsVertical.lean)

All parameters satisfy 0 < η ≤ 10⁻¹⁰ (`cap`). On the saturated ball ‖x‖ ≤ η every sample gradient has length above 1/2, so the unit field Fη = `unitField η` is smooth there, and every flow of `orbit_exists` equals c Fη on the larger ball ‖x‖ ≤ 2η. Each of the eight frames fixes e₃ up to sign, so the derivative of the third component of Fη in the direction e₃ is −λ(x), where λ(x) = `verticalRate η x` is the average over the frames of the vertical diagonal entry of (I − vvᵀ)Hη divided by ‖g‖, with g the unrotated gradient and v = g/‖g‖. The bound of the paper, a² − (44·11 + 2)η ≤ vertical entry, gives λ(x) ≥ (a² − 486η)/(1 + 11η) > 4. The reflection S of Section 3.1 makes the horizontal components of Fη even in x₃, and Fη maps the plane x₃ = 0 into itself, which gives the block form of the derivative on the plane. The vertical variational equation along the orbit is then the scalar equation z′ = −cλ(γ(t))z. No statement is conditional.

```lean
def verticalDir : Coord := ![0, 0, 1]
def planarPart (x : Coord) : Coord := ![x 0, x 1, 0]
def verticalRate (η : ℝ) (x : Coord) : ℝ :=
  (1 / 8) * ∑ p : Frame, vertical η (normalize (gradient η seed (toLp 2 ((frame p)ᵀ *ᵥ x)))) /
    ‖gradient η seed (toLp 2 ((frame p)ᵀ *ᵥ x))‖
```

### `length3_sq`

**Auxiliary.** The squared Euclidean length is the dot product.

```lean
theorem length3_sq (x : Coord) : length3 x ^ 2 = x ⬝ᵥ x
```

### `frame_axis`

**Section 3.1, symmetries R and S.** Each of the eight frames fixes the vertical axis up to a sign d with d² = 1, both for Uᵀ and for U. Auxiliary.

```lean
theorem frame_axis (p : Frame) :
    ∃ d : ℝ, d ^ 2 = 1 ∧ (frame p)ᵀ *ᵥ verticalDir = d • verticalDir ∧
      ∀ z : Coord, (frame p *ᵥ z) 2 = d * z 2
```

### `sample_gradient`

**Section 3.1, rotated frames.** A sample gradient is the rotated copy of the unrotated gradient g = u + Hη Uᵀx, and both have the same length. Auxiliary.

```lean
theorem sample_gradient (η : ℝ) (p : Frame) (x : Coord) :
    sampleGrad η p x = frame p *ᵥ (gradient η seed (toLp 2 ((frame p)ᵀ *ᵥ x))).ofLp ∧
    length3 (sampleGrad η p x) = ‖gradient η seed (toLp 2 ((frame p)ᵀ *ᵥ x))‖
```

### `normalize_line`

**Auxiliary, Section 3.3, last paragraph of the proof of Proposition 3.** Derivative at s = 0 of the third component of g/‖g‖ along the line g + sw.

```lean
theorem normalize_line {g w : Coord} (hg : length3 g ≠ 0) :
    HasDerivAt (fun s : ℝ => (length3 (g + s • w))⁻¹ * (g + s • w) 2)
      ((w 2 - g 2 * (g ⬝ᵥ w) / length3 g ^ 2) / length3 g) 0
```

### `vertical_formula`

**Auxiliary, Section 3.3, last paragraph of the proof of Proposition 3.** For v = z/‖z‖, the vertical diagonal entry of (I − vvᵀ)Hη equals (He₃)₃ − z₃⟪z, He₃⟫/‖z‖².

```lean
theorem vertical_formula (η : ℝ) (z : Coord) :
    vertical η (normalize (toLp 2 z)) =
      (H η *ᵥ verticalDir) 2 - z 2 * (z ⬝ᵥ (H η *ᵥ verticalDir)) / length3 z ^ 2
```

### `frame_dot`

**Auxiliary.** The frames are orthogonal and preserve the dot product.

```lean
theorem frame_dot (p : Frame) (u v : Coord) : (frame p *ᵥ u) ⬝ᵥ (frame p *ᵥ v) = u ⬝ᵥ v
```

### `unit_vertical_deriv`

**Section 3.3, last paragraph of the proof of Proposition 3.** On the saturated ball the third component of Fη has derivative −λ(x) in the direction e₃.

```lean
theorem unit_vertical_deriv {η : ℝ} (hη : 0 ≤ η) (hc : η ≤ cap) {x : Coord}
    (hx : length3 x ≤ η) :
    HasDerivAt (fun s : ℝ => unitField η (x + s • verticalDir) 2) (-verticalRate η x) 0
```

### `vertical_rate_bound`

**Section 3.3, last paragraph of the proof of Proposition 3.** On the saturated ball, λ(x) ≥ (a² − (44·11 + 2)η)/(1 + 11η), and λ(x) > 4. The first bound is the paper's bound on the vertical entry divided by ‖g‖ ≤ 1 + 11η; the explicit constant λ₀ = 4 is new.

```lean
theorem vertical_rate_bound {η : ℝ} (hη : 0 ≤ η) (hc : η ≤ cap) {x : Coord}
    (hx : length3 x ≤ η) :
    (a^2 - (44 * 11 + 2) * η) / (1 + 11 * η) ≤ verticalRate η x ∧ 4 < verticalRate η x
```

### `unit_contDiffAt`

**Section 3.3, smoothness on the saturated ball.** Fη is smooth at every point where no sample gradient vanishes, in particular on the saturated ball.

```lean
theorem unit_contDiffAt {η : ℝ} {x : Coord} (hx : ∀ p, length3 (sampleGrad η p x) ≠ 0)
    {n : WithTop ℕ∞} : ContDiffAt ℝ n (unitField η) x
```

### `unit_block`

**Section 3.3, last paragraph of the proof of Proposition 3, and Section 3.1, reflection S.** At a point of the saturated ball with x₃ = 0, the derivative of Fη maps the plane x₃ = 0 into itself and maps e₃ to −λ(x)e₃.

```lean
theorem unit_block {η : ℝ} (hη : 0 ≤ η) (hc : η ≤ cap) {x : Coord} (hx2 : x 2 = 0)
    (hx : length3 x ≤ η) :
    HasFDerivAt (unitField η) (fderiv ℝ (unitField η) x) x ∧
    (∀ v : Coord, v 2 = 0 → fderiv ℝ (unitField η) x v 2 = 0) ∧
    fderiv ℝ (unitField η) x verticalDir = -verticalRate η x • verticalDir
```

### `planar_split`

**Auxiliary.** A point is its horizontal part plus x₃e₃.

```lean
theorem planar_split (x : Coord) : planarPart x + x 2 • verticalDir = x
```

### `unit_vertical_sign`

**Section 3.3, nonlinear form of the vertical contraction.** On the saturated ball, x₃F₃(x) ≤ −4x₃². Lean integrates `unit_vertical_deriv` and `vertical_rate_bound` along the vertical segment from the horizontal part, where F₃ vanishes.

```lean
theorem unit_vertical_sign {η : ℝ} (hη : 0 ≤ η) (hc : η ≤ cap) {x : Coord}
    (hx : length3 x ≤ η) : x 2 * unitField η x 2 ≤ -4 * x 2 ^ 2
```

### `vertical_rate_fderiv`

**Auxiliary.** On the saturated ball λ(x) is minus the vertical diagonal entry of the derivative of Fη.

```lean
theorem vertical_rate_fderiv {η : ℝ} (hη : 0 ≤ η) (hc : η ≤ cap) {x : Coord}
    (hx : length3 x ≤ η) :
    verticalRate η x = -(fderiv ℝ (unitField η) x verticalDir 2)
```

### `length3_continuous`

**Auxiliary.** The Euclidean length is continuous.

```lean
theorem length3_continuous : Continuous length3
```

### `vertical_rate_continuousOn`

**Auxiliary.** λ is continuous on the saturated ball.

```lean
theorem vertical_rate_continuousOn {η : ℝ} (hη : 0 ≤ η) (hc : η ≤ cap) :
    ContinuousOn (verticalRate η) {x | length3 x ≤ η}
```

### `wide_saturated`

**Section 3.2, saturation.** Every sample gradient still has length above 1/2 on the larger ball ‖x‖ ≤ 2η. Auxiliary.

```lean
theorem wide_saturated {η : ℝ} (hη : 0 ≤ η) (hc : η ≤ cap) (x : Coord)
    (hx : length3 x ≤ 2 * η) (p : Frame) : 1 / 2 < length3 (sampleGrad η p x)
```

### `clipped_wide`

**Section 3.4, cap.** On the ball ‖x‖ ≤ 2η the clipped field at any cap c ≤ 1/2 is cFη.

```lean
theorem clipped_wide {η c : ℝ} (hη : 0 ≤ η) (hc : η ≤ cap) (hc1 : c ≤ 1 / 2) (x : Coord)
    (hx : length3 x ≤ 2 * η) : clippedField c η x = c • unitField η x
```

### `cap_wide`

**Section 3.4, cap.** On the ball ‖x‖ ≤ 2η the field of the eight losses multiplied by 2c is cFη, at any cap c > 0.

```lean
theorem cap_wide {η c : ℝ} (hη : 0 ≤ η) (hc : η ≤ cap) (hc0 : 0 < c) (x : Coord)
    (hx : length3 x ≤ 2 * η) : flowCapField c η x = c • unitField η x
```

### `fderiv_wide`

**Auxiliary.** A field equal to kFη on the ball ‖x‖ ≤ 2η has derivative kDFη at every point of the saturated ball.

```lean
theorem fderiv_wide {η k : ℝ} (hη : 0 < η) (hc : η ≤ cap) {G : Coord → Coord}
    (hG : ∀ x, length3 x ≤ 2 * η → G x = k • unitField η x) {x : Coord} (hx : length3 x ≤ η) :
    HasFDerivAt G (k • fderiv ℝ (unitField η) x) x ∧
      fderiv ℝ G x = k • fderiv ℝ (unitField η) x
```

### `vertical_rate_integral`

**Section 3.3, vertical multiplier.** Along a continuous curve in the saturated ball, t ↦ λ(γ(t)) is continuous and ∫₀ᵗ λ(γ(s)) ds ≥ 4t for t ≥ 0.

```lean
theorem vertical_rate_integral {η : ℝ} (hη : 0 ≤ η) (hc : η ≤ cap) {γ : ℝ → Coord}
    (hγc : Continuous γ) (hA : ∀ t, length3 (γ t) ≤ η) :
    Continuous (fun t => verticalRate η (γ t)) ∧
      ∀ t, 0 ≤ t → 4 * t ≤ ∫ s in (0)..t, verticalRate η (γ s)
```

### `vertical_variational`

**Section 3.3, last paragraph of the proof of Proposition 3.** Let G equal kFη on the ball ‖x‖ ≤ 2η and let γ be a continuous curve in 𝒜η. The derivative DG(γ(t)) maps the plane into itself and e₃ to −kλ(γ(t))e₃, so every solution of the variational equation v′ = DG(γ(t))v has v₃(t) = v₃(0) exp(−k∫₀ᵗ λ(γ(s)) ds).

```lean
theorem vertical_variational {η k : ℝ} (hη : 0 < η) (hc : η ≤ cap) {G : Coord → Coord}
    (hG : ∀ x, length3 x ≤ 2 * η → G x = k • unitField η x) {γ : ℝ → Coord}
    (hγc : Continuous γ) (hA : ∀ t, γ t ∈ planarAnnulus η) :
    (∀ t, (∀ v : Coord, v 2 = 0 → fderiv ℝ G (γ t) v 2 = 0) ∧
      fderiv ℝ G (γ t) verticalDir = -(k * verticalRate η (γ t)) • verticalDir) ∧
    ∀ v : ℝ → Coord, (∀ t, HasDerivAt v (fderiv ℝ G (γ t) (v t)) t) →
      ∀ t, v t 2 = v 0 2 * Real.exp (-(k * ∫ s in (0)..t, verticalRate η (γ s)))
```

### `vertical_multiplier`

**Section 3.3, vertical multiplier.** For a continuous curve in the saturated ball and k, T > 0, the multiplier exp(−k∫₀ᵀ λ(γ(t)) dt) lies in (0, exp(−4kT)], so in (0, 1).

```lean
theorem vertical_multiplier {η k T : ℝ} (hη : 0 ≤ η) (hc : η ≤ cap) (hk : 0 < k) (hT : 0 < T)
    {γ : ℝ → Coord} (hγc : Continuous γ) (hA : ∀ t, length3 (γ t) ≤ η) :
    0 < Real.exp (-(k * ∫ t in (0)..T, verticalRate η (γ t))) ∧
    Real.exp (-(k * ∫ t in (0)..T, verticalRate η (γ t))) ≤ Real.exp (-(4 * k * T)) ∧
    Real.exp (-(4 * k * T)) < 1
```

### `orbit_vertical`

**Section 3.3, Proposition 3, vertical part of the linearization; Theorem 1(2).** For the flow of the eight losses multiplied by 2c at any cap c > 0, along a solution γ in 𝒜η (in particular the orbit of `orbit_exists`): the derivative of the field maps the plane into itself and e₃ to −cλ(γ(t))e₃, and for c ≤ 1/2 the clipped field has the same derivative there; the vertical component of every variational solution is v₃(0) exp(−c∫₀ᵗ λ(γ(s)) ds), with |v₃(t)| ≤ |v₃(0)| exp(−4ct); the vertical multiplier over any T > 0 lies in (0, exp(−4cT)] ⊂ (0, 1).

```lean
theorem orbit_vertical {η c T : ℝ} (hη : 0 < η) (hc : η ≤ cap) (hc0 : 0 < c) (hT : 0 < T)
    {γ : ℝ → Coord} (hγ : ∀ t, HasDerivAt γ (flowCapField c η (γ t)) t)
    (hA : ∀ t, γ t ∈ planarAnnulus η) :
    (∀ t, (∀ v : Coord, v 2 = 0 → fderiv ℝ (flowCapField c η) (γ t) v 2 = 0) ∧
      fderiv ℝ (flowCapField c η) (γ t) verticalDir =
        -(c * verticalRate η (γ t)) • verticalDir ∧
      (c ≤ 1 / 2 → fderiv ℝ (clippedField c η) (γ t) = fderiv ℝ (flowCapField c η) (γ t))) ∧
    (∀ v : ℝ → Coord, (∀ t, HasDerivAt v (fderiv ℝ (flowCapField c η) (γ t) (v t)) t) →
      ∀ t, 0 ≤ t → v t 2 = v 0 2 * Real.exp (-(c * ∫ s in (0)..t, verticalRate η (γ s))) ∧
        |v t 2| ≤ |v 0 2| * Real.exp (-(4 * c * t))) ∧
    0 < Real.exp (-(c * ∫ t in (0)..T, verticalRate η (γ t))) ∧
    Real.exp (-(c * ∫ t in (0)..T, verticalRate η (γ t))) ≤ Real.exp (-(4 * c * T)) ∧
    Real.exp (-(4 * c * T)) < 1
```

## Attraction off the plane

[Clipping.DynamicsNear](Clipping/DynamicsNear.lean)

All parameters satisfy 0 < η ≤ 10⁻¹⁰. The neighbourhood is N = `nearAnnulus η` = {η/5 ≤ ‖x′‖, ‖x‖ ≤ η, |x₃| ≤ η³/1000}, where x′ = (x₁, x₂, 0) and both lengths are Euclidean; it lies in the saturated ball and contains 𝒜η. On N, Fη points strictly inward on the sphere ‖x‖ = η (the radial drift is below −0.68·0.99η⁴ against a vertical perturbation of at most 0.022η⁴), strictly outward horizontally on the cylinder ‖x′‖ = η/5 (drift at least 0.00648η⁴ against at most 0.0044η⁴), and strictly toward the plane on |x₃| = η³/1000 (x₃F₃ ≤ −4x₃²). These come from the radial drift bounds of Proposition 3, the 22-Lipschitz bound of Fη on the saturated ball, and `unit_vertical_sign`. Hence N is forward invariant for every field equal to kFη (k > 0) on the saturated ball, and |x₃(t)| ≤ |x₃(0)|e^{−4kt}. For the attraction, the horizontal part x′(t) is an approximate solution with error at most 22k|x₃(t)|; Grönwall (Lipschitz constant 44k in the sup norm) against the planar solution restarted from x′(23t/24) costs at most (|x₃(0)|/2)e^{−2kt}, and the planar attraction of `orbit_exists` over the remaining time 23t/24 gives the rate exp(−η²kt/600). `near_attract` takes the planar attraction as a hypothesis on γ; `orbit_near` supplies it from `orbit_exists`. No statement is conditional.

```lean
def nearAnnulus (η : ℝ) : Set Coord :=
  {x | η / 5 ≤ length3 (planarPart x) ∧ length3 x ≤ η ∧ |x 2| ≤ η ^ 3 / 1000}
```

### `length3_add_le`

**Auxiliary.** The Euclidean length satisfies the triangle inequality.

```lean
theorem length3_add_le (u v : Coord) : length3 (u + v) ≤ length3 u + length3 v
```

### `length3_smul`

**Auxiliary.** The Euclidean length is absolutely homogeneous.

```lean
theorem length3_smul (c : ℝ) (u : Coord) : length3 (c • u) = |c| * length3 u
```

### `norm_le_length3`

**Auxiliary.** The sup norm is at most the Euclidean length.

```lean
theorem norm_le_length3 (v : Coord) : ‖v‖ ≤ length3 v
```

### `length3_le_two_norm`

**Auxiliary.** The Euclidean length is at most twice the sup norm.

```lean
theorem length3_le_two_norm (v : Coord) : length3 v ≤ 2 * ‖v‖
```

### `dot_abs_le`

**Auxiliary.** Cauchy-Schwarz for the dot product and the Euclidean length.

```lean
theorem dot_abs_le (u v : Coord) : |u ⬝ᵥ v| ≤ length3 u * length3 v
```

### `planar_part_props`

**Auxiliary.** The horizontal part is linear, lies in the plane, is no longer than the point, and differs from it by |x₃|.

```lean
theorem planar_part_props (x y : Coord) (c : ℝ) :
    planarPart (x - y) = planarPart x - planarPart y ∧ planarPart (c • x) = c • planarPart x ∧
    planarPart x 2 = 0 ∧ length3 (planarPart x) ≤ length3 x ∧
    length3 (x - planarPart x) = |x 2|
```

### `normalize_lipschitz`

**Auxiliary, Section 3.4, clipping rule.** Normalization g ↦ g/‖g‖ is 2-Lipschitz on vectors of length at least 1/2, where it is twice the clipping at cap 1/2.

```lean
theorem normalize_lipschitz {g h : Coord} (hg : 1 / 2 ≤ length3 g) (hh : 1 / 2 ≤ length3 h) :
    length3 ((length3 g)⁻¹ • g - (length3 h)⁻¹ • h) ≤ 2 * length3 (g - h)
```

### `sample_lipschitz`

**Auxiliary, Section 3.2, operator bound.** Each sample gradient is 11-Lipschitz in the Euclidean length.

```lean
theorem sample_lipschitz {η : ℝ} (hz : ‖η‖ ≤ 1 / 48) (p : Frame) (x y : Coord) :
    length3 (sampleGrad η p x - sampleGrad η p y) ≤ 11 * length3 (x - y)
```

### `unit_lipschitz_ball`

**Section 3.2, saturated ball.** Fη is 22-Lipschitz on the saturated ball, in the Euclidean length.

```lean
theorem unit_lipschitz_ball {η : ℝ} (hη : 0 ≤ η) (hc : η ≤ cap) {x y : Coord}
    (hx : length3 x ≤ η) (hy : length3 y ≤ η) :
    length3 (unitField η x - unitField η y) ≤ 22 * length3 (x - y)
```

### `planar_drift_bounds`

**Section 3.3, Proposition 3, radial drift.** On 𝒜η, with r = ‖x‖, (1/2 − 0.008)η²r² − C_hi r⁴ ≤ ⟪x, Fη(x)⟫ ≤ (1/2 + 0.008)η²r² − C_lo r⁴. This is `drift_radial` with `damping_bounds` and `error_bounds` in Cartesian form.

```lean
theorem planar_drift_bounds {η : ℝ} (hη : 0 < η) (hc : η ≤ cap) {x : Coord} (hx2 : x 2 = 0)
    (hlo : η / 5 ≤ length3 x) (hhi : length3 x ≤ η) :
    x ⬝ᵥ unitField η x ≤ 0.508 * η ^ 2 * length3 x ^ 2 - cLo * length3 x ^ 4 ∧
    0.492 * η ^ 2 * length3 x ^ 2 - cHi * length3 x ^ 4 ≤ x ⬝ᵥ unitField η x
```

### `constant_bounds`

**Auxiliary, Section 3.3, constants of Proposition 3.** 4.828 < a² < 4.83, C_lo > 1.207 and C_hi < 8.25.

```lean
theorem constant_bounds : 4.828 < a ^ 2 ∧ a ^ 2 < 4.83 ∧ 1.207 < cLo ∧ cHi < 8.25
```

### `near_boundary`

**Section 3.3, Proposition 3 off the plane.** At a point of N, Fη points strictly inward on the sphere ‖x‖ = η, strictly outward (horizontally) on the cylinder ‖x′‖ = η/5, and strictly toward the plane on |x₃| = η³/1000.

```lean
theorem near_boundary {η : ℝ} (hη : 0 < η) (hc : η ≤ cap) {x : Coord}
    (hx : x ∈ nearAnnulus η) :
    (length3 x = η → x ⬝ᵥ unitField η x < 0) ∧
    (length3 (planarPart x) = η / 5 → 0 < planarPart x ⬝ᵥ unitField η x) ∧
    (|x 2| = η ^ 3 / 1000 → x 2 * unitField η x 2 < 0)
```

### `near_iff`

**Auxiliary.** Membership in N in squared form.

```lean
theorem near_iff {η : ℝ} (hη : 0 ≤ η) (x : Coord) :
    x ∈ nearAnnulus η ↔ (η / 5) ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 ∧ x ⬝ᵥ x ≤ η ^ 2 ∧
      x 2 ^ 2 ≤ (η ^ 3 / 1000) ^ 2
```

### `forward_of_boundary`

**Auxiliary.** Forward invariance from strict boundary behaviour: finitely many differentiable functions that are nonpositive at time 0, each with negative derivative whenever it vanishes while all are nonpositive, stay nonpositive for t ≥ 0.

```lean
theorem forward_of_boundary {ι : Type*} [Finite ι] {f f' : ι → ℝ → ℝ}
    (hf : ∀ i t, HasDerivAt (f i) (f' i t) t) (h0 : ∀ i, f i 0 ≤ 0)
    (hb : ∀ t, 0 ≤ t → (∀ j, f j t ≤ 0) → ∀ i, f i t = 0 → f' i t < 0) :
    ∀ t, 0 ≤ t → ∀ i, f i t ≤ 0
```

### `near_forward`

**Theorem 1(2), Section 3.3, Proposition 3 off the plane.** For every field G equal to kFη (k > 0) on the saturated ball, solutions starting in N stay in N for all forward time, hence in the saturated ball.

```lean
theorem near_forward {η k : ℝ} {G : Coord → Coord} (hη : 0 < η) (hc : η ≤ cap) (hk : 0 < k)
    (hG : ∀ x, length3 x ≤ η → G x = k • unitField η x) {δ : ℝ → Coord}
    (hδ : ∀ t, HasDerivAt δ (G (δ t)) t) (h0 : δ 0 ∈ nearAnnulus η) :
    ∀ t, 0 ≤ t → δ t ∈ nearAnnulus η
```

### `near_vertical`

**Theorem 1(2), Section 3.3, vertical contraction.** For every field G equal to kFη (k > 0) on the saturated ball, along a solution that stays in the ball for t ≥ 0, |x₃(t)| ≤ |x₃(0)|e^{−4kt}.

```lean
theorem near_vertical {η k : ℝ} {G : Coord → Coord} (hη : 0 < η) (hc : η ≤ cap) (hk : 0 < k)
    (hG : ∀ x, length3 x ≤ η → G x = k • unitField η x) {δ : ℝ → Coord}
    (hδ : ∀ t, HasDerivAt δ (G (δ t)) t) (hin : ∀ t, 0 ≤ t → length3 (δ t) ≤ η) :
    ∀ t, 0 ≤ t → |δ t 2| ≤ |δ 0 2| * Real.exp (-(4 * k * t))
```

### `planar_eq_sub`

**Auxiliary.** The horizontal part is the point minus its vertical component.

```lean
theorem planar_eq_sub (x : Coord) : planarPart x = x - x 2 • verticalDir
```

### `near_attract`

**Theorem 1(2), Section 3.3, attraction off the plane.** Let G be globally Lipschitz and equal to kFη on the saturated ball (k > 0), and let γ attract the planar solutions starting in 𝒜η at the rate of `orbit_exists`. Every solution starting in N comes within (η log 5 + 2|x₃(0)|) exp(−η²kt/600) of γ at every time t ≥ 0.

```lean
theorem near_attract {η k : ℝ} {K : ℝ≥0} {G : Coord → Coord} (hη : 0 < η) (hc : η ≤ cap)
    (hk : 0 < k) (hGl : LipschitzWith K G) (hG : ∀ x, length3 x ≤ η → G x = k • unitField η x)
    {γ : ℝ → Coord}
    (hatt : ∀ α : ℝ → Coord, (∀ t, HasDerivAt α (G (α t)) t) → α 0 ∈ planarAnnulus η →
      ∀ t, 0 ≤ t → ∃ s, length3 (α t - γ s) ≤
        η * Real.log 5 * Real.exp (-(η ^ 2 * k * t / 25)))
    {δ : ℝ → Coord} (hδ : ∀ t, HasDerivAt δ (G (δ t)) t) (h0 : δ 0 ∈ nearAnnulus η) :
    ∀ t, 0 ≤ t → ∃ s, length3 (δ t - γ s) ≤
      (η * Real.log 5 + 2 * |δ 0 2|) * Real.exp (-(η ^ 2 * k * t / 600))
```

### `planar_near`

**Auxiliary.** 𝒜η lies in N.

```lean
theorem planar_near {η : ℝ} (hη : 0 ≤ η) {x : Coord} (hx : x ∈ planarAnnulus η) :
    x ∈ nearAnnulus η
```

### `orbit_interior`

**Section 3.3, Proposition 3.** A periodic solution in 𝒜η of a field equal to kFη (k > 0) on the saturated ball stays strictly inside 𝒜η: its length lies in [m, M] with η/5 < m and M < η. At an extremum of the length the radial derivative vanishes, while the field is strictly inward on the outer circle and strictly outward on the inner one.

```lean
theorem orbit_interior {η k T : ℝ} {G : Coord → Coord} (hη : 0 < η) (hc : η ≤ cap) (hk : 0 < k)
    (hG : ∀ x, length3 x ≤ η → G x = k • unitField η x) (hT : 0 < T) {γ : ℝ → Coord}
    (hγ : ∀ t, HasDerivAt γ (G (γ t)) t) (hp : Function.Periodic γ T)
    (hA : ∀ t, γ t ∈ planarAnnulus η) :
    ∃ m M : ℝ, η / 5 < m ∧ M < η ∧ ∀ t, m ≤ length3 (γ t) ∧ length3 (γ t) ≤ M
```

### `near_of_close`

**Auxiliary.** N contains the closed ball of radius min(η − M, m − η/5, η³/1000) around every point y of the plane with m ≤ ‖y‖ ≤ M.

```lean
theorem near_of_close {η m M : ℝ} {x y : Coord} (hy2 : y 2 = 0) (hm : m ≤ length3 y)
    (hM : length3 y ≤ M)
    (hx : length3 (x - y) ≤ min (min (η - M) (m - η / 5)) (η ^ 3 / 1000)) :
    x ∈ nearAnnulus η
```

### `orbit_near`

**Theorem 1(2) and Section 3.3, Proposition 3 in three dimensions, at any cap c > 0.** The periodic orbit γ of `orbit_exists` (for the eight losses multiplied by 2c, and for the unscaled losses at cap c ≤ 1/2) lies strictly inside 𝒜η and has vertical multiplier exp(−c∫₀ᵀ λ(γ(t)) dt) in (0, exp(−4cT)] ⊂ (0, 1). Every solution of either flow starting in N stays in N, satisfies |x₃(t)| ≤ |x₃(0)|e^{−4ct}, and comes within (η log 5 + 2|x₃(0)|) exp(−η²ct/600) of the orbit at every time t ≥ 0. N contains every point within some distance ρ > 0 of the orbit (ρ is not explicit), so the orbit attracts a neighbourhood of itself in three dimensions. The statement is convergence to the orbit as a set; asymptotic phase is not addressed here (see `paper_orbit_phase` below).

```lean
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
      ∃ ρ > 0, ∀ x : Coord, (∃ s, length3 (x - γ s) ≤ ρ) → x ∈ nearAnnulus η
```

## Shifted planar dynamics

[Clipping.TenLossTurn](Clipping/TenLossTurn.lean), [Clipping.TenLossOrbit](Clipping/TenLossOrbit.lean)

These two modules redo the one-turn analysis of Section 3.3 for a planar field whose radial drift is shifted. All parameters satisfy 0 < η ≤ 10⁻¹⁰ (`cap`). On the plane the ten-loss field of Theorem 1(3) is (8/10)c times Fη − η²κ(log(‖x‖/η))x, so in the polar coordinates η e^ℓ p(θ) of Section 3.3 the radial drift P becomes P − κ(ℓ) while the angular drift Q is unchanged, and the scalar equation becomes dℓ/dθ = η(P − κ(ℓ))/Q (`shiftRate`). The shift κ is only assumed small on the strip −log 5 ≤ ℓ ≤ 0 (`smallShift`: differentiable there with |κ| ≤ 1/100 and |κ′| ≤ 1/100). Under this assumption every estimate of `turn_bounds`, `turn_slope` and the one-turn theory survives with the same constants up to |rate| < 21η: the end signs use the margins P(1) < −0.69 and P(1/5) > 0.16 (`drift_ends`), the slope stays in [−50η, −η/10], the one-turn map `shiftTurn` is a contraction of the strip with rate exp(−πη/5) and has a unique fixed point, and the orbit through it attracts the annulus. `shiftField` clamps ℓ to the strip, `shiftCurve` is a chosen global solution, and `shiftUnit η κ` is the shifted planar field. Every hypothesis is stated in the Lean headers; κ is arbitrary apart from `smallShift κ`, which the ten-loss instance supplies in `tenShift_small`.

```lean
def smallShift (κ : ℝ → ℝ) : Prop :=
  ∀ ℓ ∈ Icc (-Real.log 5) 0, ∃ d, HasDerivAt κ d ℓ ∧ |κ ℓ| ≤ 1 / 100 ∧ |d| ≤ 1 / 100
def shiftRate (η : ℝ) (κ : ℝ → ℝ) (θ ℓ : ℝ) : ℝ :=
  η * (driftP (Real.cos θ) (-Real.sin θ) η (Real.exp ℓ) - κ ℓ) /
    driftQ (Real.cos θ) (-Real.sin θ) η (Real.exp ℓ)
def shiftField (η : ℝ) (κ : ℝ → ℝ) (θ ℓ : ℝ) : ℝ :=
  shiftRate η κ θ (max (-Real.log 5) (min ℓ 0))
def shiftCurve (η : ℝ) (κ : ℝ → ℝ) (θ₀ ℓ₀ : ℝ) : ℝ → ℝ :=
  Classical.epsilon fun ℓ : ℝ → ℝ => ℓ θ₀ = ℓ₀ ∧ ∀ θ, HasDerivAt ℓ (shiftField η κ θ (ℓ θ)) θ
def shiftTurn (η : ℝ) (κ : ℝ → ℝ) (ℓ₀ : ℝ) : ℝ := shiftCurve η κ 0 ℓ₀ (2 * Real.pi)
def shiftUnit (η : ℝ) (κ : ℝ → ℝ) (x : Coord) : Coord :=
  unitField η x - (η ^ 2 * κ (Real.log (length3 x / η))) • x
```

### `drift_ends`

**Section 3.3, proof of Proposition 3, adapted to Theorem 1(3).** On the unit circle of directions the radial drift satisfies P(1) < −0.69 on the outer circle and P(1/5) > 0.16 on the inner circle. These margins absorb a radial shift of size 1/100.

```lean
theorem drift_ends {x y η : ℝ} (hη : 0 < η) (hc : η ≤ cap) (hu : x ^ 2 + y ^ 2 = 1) :
    driftP x y η 1 < -0.69 ∧ 0.16 < driftP x y η (1 / 5)
```

### `shift_bounds`

**Section 3.3, proof of Proposition 3, adapted to Theorem 1(3).** On the strip |η(P − κ)/Q| < 21η, the slope is negative on the outer circle and positive on the inner circle.

```lean
theorem shift_bounds {η : ℝ} {κ : ℝ → ℝ} (hη : 0 < η) (hc : η ≤ cap) (hκ : smallShift κ)
    {θ ℓ : ℝ} (hl : ℓ ∈ Icc (-Real.log 5) 0) :
    |shiftRate η κ θ ℓ| < 21 * η ∧ (ℓ = 0 → shiftRate η κ θ ℓ < 0) ∧
    (ℓ = -Real.log 5 → 0 < shiftRate η κ θ ℓ)
```

### `shift_slope`

**Section 3.3, hyperbolic attraction, adapted to Theorem 1(3).** η(P − κ)/Q is differentiable in ℓ on the strip with −50η ≤ ∂ℓ(η(P − κ)/Q) ≤ −η/10, the same bounds as `turn_slope`.

```lean
theorem shift_slope {η : ℝ} {κ : ℝ → ℝ} (hη : 0 < η) (hc : η ≤ cap) (hκ : smallShift κ)
    {θ ℓ : ℝ} (hl : ℓ ∈ Icc (-Real.log 5) 0) :
    ∃ d, HasDerivAt (shiftRate η κ θ) d ℓ ∧ d ≤ -(η / 10) ∧ -(50 * η) ≤ d
```

### `shift_secant`

**Section 3.3, adapted to Theorem 1(3).** Secant form of `shift_slope` on the strip. Auxiliary.

```lean
theorem shift_secant {η : ℝ} {κ : ℝ → ℝ} (hη : 0 < η) (hc : η ≤ cap) (hκ : smallShift κ)
    {θ a b : ℝ} (ha : a ∈ Icc (-Real.log 5) 0) (hb : b ∈ Icc (-Real.log 5) 0) (hab : b < a) :
    -(50 * η) * (a - b) ≤ shiftRate η κ θ a - shiftRate η κ θ b ∧
      shiftRate η κ θ a - shiftRate η κ θ b ≤ -(η / 10) * (a - b)
```

### `shift_field_eq`

**Auxiliary.** On the strip the clamped field equals the shifted rate.

```lean
theorem shift_field_eq {η : ℝ} {κ : ℝ → ℝ} {θ ℓ : ℝ} (hl : ℓ ∈ Icc (-Real.log 5) 0) :
    shiftField η κ θ ℓ = shiftRate η κ θ ℓ
```

### `shift_field`

**Auxiliary, Section 3.3 adapted to Theorem 1(3).** The clamped field is bounded by 21η, 1-Lipschitz in ℓ, jointly continuous and 2π-periodic in θ.

```lean
theorem shift_field {η : ℝ} {κ : ℝ → ℝ} (hη : 0 < η) (hc : η ≤ cap) (hκ : smallShift κ) :
    (∀ θ ℓ, |shiftField η κ θ ℓ| ≤ 21 * η) ∧ (∀ θ, LipschitzWith 1 (shiftField η κ θ)) ∧
    Continuous (fun q : ℝ × ℝ => shiftField η κ q.1 q.2) ∧
    ∀ θ ℓ, shiftField η κ (θ + 2 * Real.pi) ℓ = shiftField η κ θ ℓ
```

### `shift_exists`

**Auxiliary.** The clamped scalar equation has a global solution through every point.

```lean
theorem shift_exists {η : ℝ} {κ : ℝ → ℝ} (hη : 0 < η) (hc : η ≤ cap) (hκ : smallShift κ)
    (θ₀ ℓ₀ : ℝ) : ∃ ℓ : ℝ → ℝ, ℓ θ₀ = ℓ₀ ∧ ∀ θ, HasDerivAt ℓ (shiftField η κ θ (ℓ θ)) θ
```

### `shift_strip`

**Section 3.3, invariant annulus, adapted to Theorem 1(3).** A solution starting in the strip stays in it for all larger angles.

```lean
theorem shift_strip {η : ℝ} {κ : ℝ → ℝ} (hη : 0 < η) (hc : η ≤ cap) (hκ : smallShift κ)
    {ℓ : ℝ → ℝ} (hℓ : ∀ θ, HasDerivAt ℓ (shiftField η κ θ (ℓ θ)) θ) {θ₀ : ℝ}
    (h0 : ℓ θ₀ ∈ Icc (-Real.log 5) 0) : ∀ θ, θ₀ ≤ θ → ℓ θ ∈ Icc (-Real.log 5) 0
```

### `shift_contraction`

**Section 3.3, hyperbolic attraction, adapted to Theorem 1(3).** Two solutions in the strip approach each other at rate exp(−η(θ − θ₀)/10).

```lean
theorem shift_contraction {η : ℝ} {κ : ℝ → ℝ} (hη : 0 < η) (hc : η ≤ cap) (hκ : smallShift κ)
    {ℓ₁ ℓ₂ : ℝ → ℝ} (h1 : ∀ θ, HasDerivAt ℓ₁ (shiftField η κ θ (ℓ₁ θ)) θ)
    (h2 : ∀ θ, HasDerivAt ℓ₂ (shiftField η κ θ (ℓ₂ θ)) θ) {θ₀ : ℝ}
    (h10 : ℓ₁ θ₀ ∈ Icc (-Real.log 5) 0) (h20 : ℓ₂ θ₀ ∈ Icc (-Real.log 5) 0) :
    ∀ θ, θ₀ ≤ θ → |ℓ₁ θ - ℓ₂ θ| ≤ Real.exp (-(η / 10) * (θ - θ₀)) * |ℓ₁ θ₀ - ℓ₂ θ₀|
```

### `shift_curve`

**Auxiliary.** The chosen curve passes through the given point and solves the clamped equation.

```lean
theorem shift_curve {η : ℝ} {κ : ℝ → ℝ} (hη : 0 < η) (hc : η ≤ cap) (hκ : smallShift κ)
    (θ₀ ℓ₀ : ℝ) : shiftCurve η κ θ₀ ℓ₀ θ₀ = ℓ₀ ∧
    ∀ θ, HasDerivAt (shiftCurve η κ θ₀ ℓ₀) (shiftField η κ θ (shiftCurve η κ θ₀ ℓ₀ θ)) θ
```

### `shift_unique`

**Auxiliary.** Every solution of the clamped equation is the chosen curve through its own value.

```lean
theorem shift_unique {η : ℝ} {κ : ℝ → ℝ} (hη : 0 < η) (hc : η ≤ cap) (hκ : smallShift κ)
    {ℓ : ℝ → ℝ} (hℓ : ∀ θ, HasDerivAt ℓ (shiftField η κ θ (ℓ θ)) θ) (θ₀ : ℝ) :
    ℓ = shiftCurve η κ θ₀ (ℓ θ₀)
```

### `shift_order`

**Section 3.3, adapted to Theorem 1(3).** Ordered solutions in the strip separate at least at rate exp(−50η(θ − θ₀)). Auxiliary, used for the lower multiplier bound.

```lean
theorem shift_order {η : ℝ} {κ : ℝ → ℝ} (hη : 0 < η) (hc : η ≤ cap) (hκ : smallShift κ)
    {ℓ₁ ℓ₂ : ℝ → ℝ} (h1 : ∀ θ, HasDerivAt ℓ₁ (shiftField η κ θ (ℓ₁ θ)) θ)
    (h2 : ∀ θ, HasDerivAt ℓ₂ (shiftField η κ θ (ℓ₂ θ)) θ) {θ₀ : ℝ}
    (h10 : ℓ₁ θ₀ ∈ Icc (-Real.log 5) 0) (h20 : ℓ₂ θ₀ ∈ Icc (-Real.log 5) 0)
    (h12 : ℓ₂ θ₀ ≤ ℓ₁ θ₀) :
    ∀ θ, θ₀ ≤ θ → Real.exp (-(50 * η) * (θ - θ₀)) * (ℓ₁ θ₀ - ℓ₂ θ₀) ≤ ℓ₁ θ - ℓ₂ θ
```

### `shiftTurn_contraction`

**Section 3.3, proof of Proposition 3, adapted to Theorem 1(3).** The shifted one-turn map maps the strip into itself and is a contraction with rate exp(−πη/5).

```lean
theorem shiftTurn_contraction {η : ℝ} {κ : ℝ → ℝ} (hη : 0 < η) (hc : η ≤ cap)
    (hκ : smallShift κ) :
    MapsTo (shiftTurn η κ) (Icc (-Real.log 5) 0) (Icc (-Real.log 5) 0) ∧
    ∀ a ∈ Icc (-Real.log 5) 0, ∀ b ∈ Icc (-Real.log 5) 0,
      |shiftTurn η κ a - shiftTurn η κ b| ≤ Real.exp (-(Real.pi * η / 5)) * |a - b|
```

### `shift_return`

**Section 3.3, hyperbolic attraction, adapted to Theorem 1(3).** Every difference quotient of the shifted one-turn map on the strip lies in [exp(−100πη), exp(−πη/5)].

```lean
theorem shift_return {η : ℝ} {κ : ℝ → ℝ} {a b : ℝ} (hη : 0 < η) (hc : η ≤ cap)
    (hκ : smallShift κ) (ha : a ∈ Icc (-Real.log 5) 0) (hb : b ∈ Icc (-Real.log 5) 0)
    (hab : a ≠ b) :
    Real.exp (-(100 * Real.pi * η)) ≤ (shiftTurn η κ a - shiftTurn η κ b) / (a - b) ∧
      (shiftTurn η κ a - shiftTurn η κ b) / (a - b) ≤ Real.exp (-(Real.pi * η / 5))
```

### `shiftTurn_fixed`

**Section 3.3, proof of Proposition 3, adapted to Theorem 1(3).** The shifted one-turn map has a unique fixed point in the strip.

```lean
theorem shiftTurn_fixed {η : ℝ} {κ : ℝ → ℝ} (hη : 0 < η) (hc : η ≤ cap) (hκ : smallShift κ) :
    ∃! ℓ, ℓ ∈ Icc (-Real.log 5) 0 ∧ shiftTurn η κ ℓ = ℓ
```

### `shift_periodic`

**Section 3.3, adapted to Theorem 1(3).** The solution through a fixed point is 2π-periodic in θ and stays in the strip.

```lean
theorem shift_periodic {η : ℝ} {κ : ℝ → ℝ} (hη : 0 < η) (hc : η ≤ cap) (hκ : smallShift κ)
    {ℓ₀ : ℝ} (h0 : ℓ₀ ∈ Icc (-Real.log 5) 0) (hfix : shiftTurn η κ ℓ₀ = ℓ₀) :
    Function.Periodic (shiftCurve η κ 0 ℓ₀) (2 * Real.pi) ∧
    ∀ θ, shiftCurve η κ 0 ℓ₀ θ ∈ Icc (-Real.log 5) 0
```

### `polar_mem`

**Auxiliary.** A point η e^ℓ p(θ) with ℓ in the strip lies in the annulus.

```lean
theorem polar_mem {η ℓ : ℝ} (hη : 0 < η) (hl : ℓ ∈ Icc (-Real.log 5) 0) (θ : ℝ) :
    (η * Real.exp ℓ) • polarDir θ ∈ planarAnnulus η
```

### `shift_lift`

**Section 3.3, polar coordinates, adapted to Theorem 1(3).** A solution ℓ(θ) of the shifted scalar equation lifts to a solution of x′ = (Fη − η²κx)(x) by a strictly increasing time change ϑ with ϑ(t) ≥ θ₀ + 2ηt/5; if ℓ is 2π-periodic the lift is periodic.

```lean
theorem shift_lift {η : ℝ} {κ : ℝ → ℝ} (hη : 0 < η) (hc : η ≤ cap) {L : ℝ → ℝ}
    (hL : ∀ θ, HasDerivAt L (shiftField η κ θ (L θ)) θ) (θ₀ : ℝ) :
    ∃ ϑ : ℝ → ℝ, ϑ 0 = θ₀ ∧ StrictMono ϑ ∧ Function.Surjective ϑ ∧
      (∀ t, 0 ≤ t → θ₀ + 2 * η / 5 * t ≤ ϑ t) ∧
      (∀ t, L (ϑ t) ∈ Icc (-Real.log 5) 0 →
        HasDerivAt (fun t => (η * Real.exp (L (ϑ t))) • polarDir (ϑ t))
          (shiftUnit η κ ((η * Real.exp (L (ϑ t))) • polarDir (ϑ t))) t) ∧
      (Function.Periodic L (2 * Real.pi) → ∃ T > 0, ∀ t, ϑ (t + T) = ϑ t + 2 * Real.pi)
```

### `shift_solution`

**Section 3.3, adapted to Theorem 1(3).** For a globally Lipschitz G equal to k(Fη − η²κx) on the annulus (k > 0), every solution starting in the annulus is, for t ≥ 0, the polar lift of a solution of the shifted scalar equation, with angle at least θ₀ + 2ηkt/5.

```lean
theorem shift_solution {η k : ℝ} {κ : ℝ → ℝ} {K : ℝ≥0} {G : Coord → Coord} (hη : 0 < η)
    (hc : η ≤ cap) (hκ : smallShift κ) (hk : 0 < k) (hGl : LipschitzWith K G)
    (hG : ∀ x ∈ planarAnnulus η, G x = k • shiftUnit η κ x)
    {γ : ℝ → Coord} (hγ : ∀ t, HasDerivAt γ (G (γ t)) t) (h0 : γ 0 ∈ planarAnnulus η) :
    ∃ θ₀ ℓ₀ : ℝ, ∃ ψ : ℝ → ℝ, ℓ₀ ∈ Icc (-Real.log 5) 0 ∧ ψ 0 = θ₀ ∧
      (∀ u, 0 ≤ u → θ₀ + 2 * η / 5 * u ≤ ψ u) ∧
      ∀ t, 0 ≤ t →
        γ t = (η * Real.exp (shiftCurve η κ θ₀ ℓ₀ (ψ (k * t)))) • polarDir (ψ (k * t))
```

### `shift_forward`

**Section 3.3, invariant annulus, adapted to Theorem 1(3).** The annulus is forward invariant for every such G.

```lean
theorem shift_forward {η k : ℝ} {κ : ℝ → ℝ} {K : ℝ≥0} {G : Coord → Coord} (hη : 0 < η)
    (hc : η ≤ cap) (hκ : smallShift κ) (hk : 0 < k) (hGl : LipschitzWith K G)
    (hG : ∀ x ∈ planarAnnulus η, G x = k • shiftUnit η κ x)
    {γ : ℝ → Coord} (hγ : ∀ t, HasDerivAt γ (G (γ t)) t) (h0 : γ 0 ∈ planarAnnulus η) :
    ∀ t, 0 ≤ t → γ t ∈ planarAnnulus η
```

### `shift_orbit`

**Section 3.3, Proposition 3, adapted to Theorem 1(3).** The shifted planar field has a periodic solution in the annulus with minimal period T > 0, through η e^{ℓ₀} p(0) with ℓ₀ the fixed point of the shifted one-turn map. For every k > 0 and every globally Lipschitz G equal to k(Fη − η²κx) on the annulus, each solution of x′ = G(x) starting in the annulus comes within η log 5 exp(−η²kt/25) of the orbit at time t ≥ 0.

```lean
theorem shift_orbit {η : ℝ} {κ : ℝ → ℝ} (hη : 0 < η) (hc : η ≤ cap) (hκ : smallShift κ) :
    ∃ γs : ℝ → Coord, ∃ T > 0, (∀ t, HasDerivAt γs (shiftUnit η κ (γs t)) t) ∧
      Function.Periodic γs T ∧ (∀ t, γs t ∈ planarAnnulus η) ∧ (∀ t ∈ Ioo 0 T, γs t ≠ γs 0) ∧
      (∃ ℓ₀ ∈ Icc (-Real.log 5) 0, shiftTurn η κ ℓ₀ = ℓ₀ ∧
        γs 0 = (η * Real.exp ℓ₀) • polarDir 0) ∧
      ∀ (k : ℝ) (K : ℝ≥0) (G : Coord → Coord), 0 < k → LipschitzWith K G →
        (∀ x ∈ planarAnnulus η, G x = k • shiftUnit η κ x) →
        ∀ γ : ℝ → Coord, (∀ t, HasDerivAt γ (G (γ t)) t) → γ 0 ∈ planarAnnulus η →
        ∀ t, 0 ≤ t → ∃ s,
          length3 (γ t - γs s) ≤ η * Real.log 5 * Real.exp (-(η ^ 2 * k * t / 25))
```

### `shift_multiplier`

**Section 3.3, multiplier formula, adapted to Theorem 1(3).** At every ℓ₀ of the strip the shifted one-turn map has derivative (within the strip) exp(∫₀^{2π} ∂ℓ(η(P − κ)/Q)(θ, ℓ(θ)) dθ) along the solution through ℓ₀, and the exponent lies in [−100πη, −πη/5], so the multiplier lies in (0,1).

```lean
theorem shift_multiplier {η ℓ₀ : ℝ} {κ : ℝ → ℝ} (hη : 0 < η) (hc : η ≤ cap)
    (hκ : smallShift κ) (h0 : ℓ₀ ∈ Icc (-Real.log 5) 0) :
    HasDerivWithinAt (shiftTurn η κ)
      (Real.exp (∫ θ in (0)..(2 * Real.pi), deriv (shiftRate η κ θ) (shiftCurve η κ 0 ℓ₀ θ)))
      (Icc (-Real.log 5) 0) ℓ₀ ∧
    -(100 * Real.pi * η) ≤
      ∫ θ in (0)..(2 * Real.pi), deriv (shiftRate η κ θ) (shiftCurve η κ 0 ℓ₀ θ) ∧
    ∫ θ in (0)..(2 * Real.pi), deriv (shiftRate η κ θ) (shiftCurve η κ 0 ℓ₀ θ) ≤
      -(Real.pi * η / 5)
```

## Persistence of the ten-loss orbit

[Clipping.TenLossNear](Clipping/TenLossNear.lean), [Clipping.TenLossMain](Clipping/TenLossMain.lean), [Clipping.TenLossEquation](Clipping/TenLossEquation.lean)

Theorem 1(3) in dimension three, for every cap c > 0, every 0 < η ≤ 10⁻¹⁰ and every λ (written `l`), for all M above the explicit threshold `tenThreshold c η l`. **The route differs from the paper.** The paper fixes the original orbit, takes a local section with its implicit return time, and argues that the return maps of the perturbed fields converge in C¹, so that the attracting fixed point persists by the implicit function theorem. The direct argument in this section uses three facts. The section return for the resulting orbit is constructed later. First (step 1), the mean Hessian is isotropic on the plane (`mean_hessian`), so B_bal acts there as the scalar β = 5λ − 4c(a² − η²) (`tenBal_plane`), and on the plane the pair contributes exactly the radial term 2cβx/√(M² + β²‖x‖²) (`tenPair_plane`). On the saturated ball the ten-loss field is therefore (8/10)c(Fη + R_M) (`tenloss_decomp`), with R_M = −(1/(8c)) times the pair, which on the annulus equals −η²κ_M(log(‖x‖/η))x with κ_M(ℓ) = β/(4η²√(M² + β²η²e^{2ℓ})) (`tenPert_radial`). Second (step 2), κ_M′ = −κ_M w²/(M² + w²) with w = βηe^ℓ, so |κ_M′| ≤ |κ_M| ≤ |β|/(4η²M) ≤ 1/100 for M ≥ 25|β|/η² + 1 (`tenShift_small`), and the shifted planar theory of the previous section gives the orbit, its planar attraction and its planar multiplier. Third (step 3), R_M has zero vertical component on the plane and is Lipschitz on the saturated ball with constant ε = ‖B_bal‖/(4(M − ‖B_bal‖η)) ≤ 1 (`tenPert_lipschitz`, by the mean value inequality and `pair_deriv_norm_le`), which is all the near-plane analysis needs. With R and ε ≤ 1 the vertical sign weakens from x₃F₃ ≤ −4x₃² to x₃(F + R)₃ ≤ −3x₃², the boundary margins of the neighbourhood become −0.6732 + 0.01 + 0.023 < 0 on the sphere and 0.00648 − 0.0004 − 0.0046 > 0 on the cylinder, and the Grönwall step of `near_attract` runs with Lipschitz constant 46k and error 23k|x₃| (k = (8/10)c), keeping the final rate exp(−η²kt/600). The planar multiplier is the derivative of the one-turn map of the shifted polar equation in the coordinate ℓ = log(‖x‖/η) on the ray θ = 0, linked to the flow through the polar representation of solutions (`shift_solution`); in this section it is not stated as an eigenvalue of the derivative of the time-T map, which is done in `tenloss_hyperbolic` (section [Hyperbolicity in the spectrum form](#hyperbolicity-in-the-spectrum-form)). The vertical multiplier is exp(∫₀ᵀ (DG(γ t)e₃)₃ dt), the factor by which the vertical component of every solution of the variational equation is multiplied over one period, since DG(γ t) maps the plane into itself. Constants of the paper are unchanged; the threshold for M is explicit, and the smallness 1/100 of κ_M and the bound ε ≤ 1 are internal choices that `tenThreshold` guarantees. No statement is conditional.

```lean
def tenBal (c η l : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := balance ((2 * c) • meanConj (H η)) l
def tenB (c η l : ℝ) : V ℝ →L[ℝ] V ℝ := toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (tenBal c η l)
def tenAxis : V ℝ := EuclideanSpace.single 2 1
def tenBeta (c η l : ℝ) : ℝ := 5 * l - 4 * c * (a ^ 2 - η ^ 2)
def tenShift (c η l M : ℝ) (ℓ : ℝ) : ℝ :=
  tenBeta c η l / (4 * η ^ 2 * √(M ^ 2 + (tenBeta c η l * (η * Real.exp ℓ)) ^ 2))
def tenPert (c η l M : ℝ) (x : Coord) : Coord :=
  -(1 / (8 * c)) • (pairField c (tenB c η l) tenAxis M (toLp 2 x)).ofLp
def tenFlow (c η l M : ℝ) : Coord → Coord := tenField c η (tenB c η l) tenAxis M
def tenThreshold (c η l : ℝ) : ℝ :=
  max (25 * |tenBeta c η l| / η ^ 2 + 1) (c + ‖tenB c η l‖ * (η + 1) + 1)
def quadLoss (u : V ℝ) (A : V ℝ →L[ℝ] V ℝ) (v : V ℝ) : ℝ := ⟪u, v⟫ + 1 / 2 * ⟪v, A v⟫
def seedB (c η : ℝ) (p : Frame) : V ℝ →L[ℝ] V ℝ :=
  (2 * c) • toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (frame p * H η * (frame p)ᵀ)
def tenLoss (c η l M : ℝ) : Frame ⊕ Fin 2 → V ℝ → ℝ
  | Sum.inl p => quadLoss ((2 * c) • toLp 2 (frame p *ᵥ seed.ofLp)) (seedB c η p)
  | Sum.inr i => quadLoss (![M, -M] i • tenAxis) (tenB c η l)
```

### `tenloss_orbit`

**Section 3.4, Theorem 1(3), persistence of the attracting orbit (direct route, not the paper's return-map argument).** Main statement. For M ≥ `tenThreshold c η l` the ten-loss flow x′ = G(x), G = `tenFlow c η l M` (cap c, the eight seed losses multiplied by 2c, the pair ½xᵀB_bal x ± Mx₃, all with weight 1/10), has a nonconstant periodic solution γ in the plane x₃ = 0 with minimal period T, strictly inside the annulus. It passes through ηe^{ℓ₀}p(0) with ℓ₀ a fixed point of the shifted one-turn map, whose derivative (the planar multiplier) lies in [exp(−100πη), exp(−πη/5)] ⊂ (0,1). The vertical multiplier exp(∫₀ᵀ (DG(γ t)e₃)₃ dt) lies in (0, exp(−3(8/10)cT)] ⊂ (0,1). Every solution starting in the annulus comes within η log 5 exp(−η²(8/10)ct/25) of the orbit, and every periodic solution starting there runs along it. Every solution starting in the neighbourhood N = {η/5 ≤ ‖x′‖, ‖x‖ ≤ η, |x₃| ≤ η³/1000} stays in N, satisfies |x₃(t)| ≤ |x₃(0)|exp(−3(8/10)ct), and comes within (η log 5 + 2|x₃(0)|)exp(−η²(8/10)ct/600) of the orbit; N contains every point within some distance ρ > 0 of the orbit. The threshold M₀ of the paper's statement is `tenThreshold c η l`, explicit.

```lean
theorem tenloss_orbit {c η l M : ℝ} (hc0 : 0 < c) (hη : 0 < η) (hc : η ≤ cap)
    (hM : tenThreshold c η l ≤ M) :
    ∃ γ : ℝ → Coord, ∃ T > 0, (∀ t, HasDerivAt γ (tenFlow c η l M (γ t)) t) ∧
      Function.Periodic γ T ∧ (∀ t, γ t ∈ planarAnnulus η) ∧ (∀ t ∈ Ioo 0 T, γ t ≠ γ 0) ∧
      (∀ t, η / 5 < length3 (γ t) ∧ length3 (γ t) < η) ∧
      (∃ ℓ₀ ∈ Icc (-Real.log 5) 0, shiftTurn η (tenShift c η l M) ℓ₀ = ℓ₀ ∧
        γ 0 = (η * Real.exp ℓ₀) • polarDir 0 ∧
        ∃ μ, HasDerivWithinAt (shiftTurn η (tenShift c η l M)) μ (Icc (-Real.log 5) 0) ℓ₀ ∧
          Real.exp (-(100 * Real.pi * η)) ≤ μ ∧ μ ≤ Real.exp (-(Real.pi * η / 5)) ∧
          Real.exp (-(Real.pi * η / 5)) < 1) ∧
      0 < Real.exp (∫ t in (0)..T, fderiv ℝ (tenFlow c η l M) (γ t) verticalDir 2) ∧
      Real.exp (∫ t in (0)..T, fderiv ℝ (tenFlow c η l M) (γ t) verticalDir 2) ≤
        Real.exp (-(3 * (8 / 10 * c) * T)) ∧
      Real.exp (-(3 * (8 / 10 * c) * T)) < 1 ∧
      (∀ δ : ℝ → Coord, (∀ t, HasDerivAt δ (tenFlow c η l M (δ t)) t) →
        δ 0 ∈ planarAnnulus η →
        (∀ t, 0 ≤ t → ∃ s, length3 (δ t - γ s) ≤
          η * Real.log 5 * Real.exp (-(η ^ 2 * (8 / 10 * c) * t / 25))) ∧
        ∀ T' > 0, Function.Periodic δ T' → ∀ t, δ t ∈ range γ) ∧
      (∀ δ : ℝ → Coord, (∀ t, HasDerivAt δ (tenFlow c η l M (δ t)) t) →
        δ 0 ∈ nearAnnulus η → ∀ t, 0 ≤ t →
          δ t ∈ nearAnnulus η ∧ |δ t 2| ≤ |δ 0 2| * Real.exp (-(3 * (8 / 10 * c) * t)) ∧
          ∃ s, length3 (δ t - γ s) ≤
            (η * Real.log 5 + 2 * |δ 0 2|) * Real.exp (-(η ^ 2 * (8 / 10 * c) * t / 600))) ∧
      ∃ ρ > 0, ∀ x : Coord, (∃ s, length3 (x - γ s) ≤ ρ) → x ∈ nearAnnulus η
```

### `tenloss_equation`

**Section 3.4, Theorem 1(3), the ten losses.** The ten losses (`tenLoss`) are smooth, the weights 1/10 are nonnegative and sum to one, and the ten-loss field is the right side −∑ᵢ(1/10)C_c(∇fᵢ) of equation (1) for them. The eight seed losses multiplied by 2c are v ↦ 2c(⟨U_p u, v⟩ + ½⟨v, U_p Hη U_pᵀ v⟩), and the pair is ½vᵀB_bal v ± Mv₃ (`tenLoss_pair`).

```lean
theorem tenloss_equation (c η l M : ℝ) :
    (∀ i, ContDiff ℝ 2 (tenLoss c η l M i)) ∧ (∀ _ : Frame ⊕ Fin 2, (0 : ℝ) ≤ 1 / 10) ∧
    ∑ _ : Frame ⊕ Fin 2, (1 / 10 : ℝ) = 1 ∧
    ∀ x : Coord, tenFlow c η l M x = (-weightedField (fun _ : Frame ⊕ Fin 2 => (1 / 10 : ℝ)) c
      (fun i => _root_.gradient (tenLoss c η l M i)) (toLp 2 x)).ofLp
```

### `tenloss_solutions`

**Section 1.1 and Section 3.4, Theorem 1(3), the flow.** A curve in coordinates solves x′ = G(x) exactly when its image in the Euclidean space solves equation (1) for the ten losses, and equation (1) has exactly one solution on all of ℝ through every point (from `flow_losses`).

```lean
theorem tenloss_solutions {c : ℝ} (hc : 0 < c) (η l M : ℝ) :
    (∀ δ : ℝ → Coord, (∀ t, HasDerivAt δ (tenFlow c η l M (δ t)) t) ↔
      ∀ t, HasDerivAt (fun s => toLp 2 (δ s))
        (-weightedField (fun _ : Frame ⊕ Fin 2 => (1 / 10 : ℝ)) c
          (fun i => _root_.gradient (tenLoss c η l M i)) (toLp 2 (δ t))) t) ∧
    ∀ x₀ : V ℝ, ∃! γ : ℝ → V ℝ, γ 0 = x₀ ∧
      ∀ t, HasDerivAt γ (-weightedField (fun _ : Frame ⊕ Fin 2 => (1 / 10 : ℝ)) c
        (fun i => _root_.gradient (tenLoss c η l M i)) (γ t)) t
```

### `tenloss_instance`

**Section 3.4, condition (balance), Theorem 1(3), the instance.** The extreme eigenvalues of the mean Hessian 2cH̄ of the eight losses after cap scaling are m₀ = c(a² − η²) and M₀ = 2c(a² + 3). For a bound B > 1 (written `Bc`) and λ > 4(BM₀ − m₀)/(5(B − 1)), B_bal = 5λI − 4·2cH̄ is positive definite with condition number below B, and the mean Hessian of the ten losses, (8·2cH̄ + 2B_bal)/10, is λI. This applies `balancing` with the eigenvalue bounds discharged. The eight seed Hessians 2cU_pHηU_pᵀ have the condition number of Hη, which lies below B for η = `etaFor B` by `condition_budget` (part (2)).

```lean
theorem tenloss_instance {c η Bc l : ℝ} (hc0 : 0 < c) (hBc : 1 < Bc)
    (hl : 4 * (Bc * (2 * c * (a ^ 2 + 3)) - c * (a ^ 2 - η ^ 2)) / (5 * (Bc - 1)) < l) :
    (tenBal c η l).PosDef ∧ spectralRatio (balance_hermitian (tenMean_hermitian c η) l) < Bc ∧
    (1 / 10 : ℝ) • ((8 : ℝ) • ((2 * c) • meanConj (H η)) + (2 : ℝ) • tenBal c η l) =
      l • (1 : Matrix (Fin 3) (Fin 3) ℝ)
```

### `tenloss_vertical`

**Section 3.4, Theorem 1(3), vertical multiplier.** Along any periodic orbit of the ten-loss flow in the annulus (M above the threshold), DG(γ t) maps the plane x₃ = 0 into itself, its vertical entry μ(t) = (DG(γ t)e₃)₃ is at most −3(8/10)c, the vertical component of every solution of the variational equation is v₃(0)exp(∫₀ᵗμ), and the vertical multiplier exp(∫₀ᵀμ) lies in (0, exp(−3(8/10)cT)] ⊂ (0,1).

```lean
theorem tenloss_vertical {c η l M T : ℝ} (hc0 : 0 < c) (hη : 0 < η) (hc : η ≤ cap)
    (hM : tenThreshold c η l ≤ M) (hT : 0 < T) {γ : ℝ → Coord}
    (hγ : ∀ t, HasDerivAt γ (tenFlow c η l M (γ t)) t) (hp : Function.Periodic γ T)
    (hA : ∀ t, γ t ∈ planarAnnulus η) :
    (∀ t, (∀ v : Coord, v 2 = 0 → fderiv ℝ (tenFlow c η l M) (γ t) v 2 = 0) ∧
      fderiv ℝ (tenFlow c η l M) (γ t) verticalDir 2 ≤ -(3 * (8 / 10 * c))) ∧
    (∀ v : ℝ → Coord, (∀ t, HasDerivAt v (fderiv ℝ (tenFlow c η l M) (γ t) (v t)) t) →
      ∀ t, v t 2 =
        v 0 2 * Real.exp (∫ s in (0)..t, fderiv ℝ (tenFlow c η l M) (γ s) verticalDir 2)) ∧
    0 < Real.exp (∫ t in (0)..T, fderiv ℝ (tenFlow c η l M) (γ t) verticalDir 2) ∧
    Real.exp (∫ t in (0)..T, fderiv ℝ (tenFlow c η l M) (γ t) verticalDir 2) ≤
      Real.exp (-(3 * (8 / 10 * c) * T)) ∧
    Real.exp (-(3 * (8 / 10 * c) * T)) < 1
```

### `tenBal_plane`

**Section 3.4, "the plane of the orbit is preserved by B_bal by symmetry", step 1.** On the plane x₃ = 0, B_bal acts as the scalar β = 5λ − 4c(a² − η²).

```lean
theorem tenBal_plane (c η l : ℝ) (x : Coord) (hx : x 2 = 0) :
    tenBal c η l *ᵥ x = tenBeta c η l • x
```

### `tenPair_plane`

**Section 3.4, clipped sum of the pair on the plane, step 1.** For M ≥ c the pair contributes 2cβx/√(M² + β²‖x‖²) on the plane.

```lean
theorem tenPair_plane {c η l M : ℝ} (hM : c ≤ M) (x : Coord) (hx : x 2 = 0) :
    (pairField c (tenB c η l) tenAxis M (toLp 2 x)).ofLp =
      (2 * c * tenBeta c η l / √(M ^ 2 + tenBeta c η l ^ 2 * length3 x ^ 2)) • x
```

### `tenPert_radial`

**Section 3.4, step 1.** On the annulus the perturbation is the radial shift R_M(x) = −η²κ_M(log(‖x‖/η))x.

```lean
theorem tenPert_radial {c η l M : ℝ} (hη : 0 < η) (hc0 : 0 < c) (hM : c ≤ M) {x : Coord}
    (hx : x ∈ planarAnnulus η) :
    tenPert c η l M x = -(η ^ 2 * tenShift c η l M (Real.log (length3 x / η))) • x
```

### `tenPert_vert`

**Section 3.4, step 3.** On the plane the perturbation has zero vertical component.

```lean
theorem tenPert_vert {c η l M : ℝ} (hM : c ≤ M) (x : Coord) (hx : x 2 = 0) :
    tenPert c η l M x 2 = 0
```

### `tenPert_lipschitz`

**Section 3.4, derivative bound c‖B_bal‖/(M − sup‖B_bal x‖) of the paper, step 3.** On the saturated ball the perturbation is Lipschitz with constant ‖B_bal‖/(4(M − ‖B_bal‖η)), by the mean value inequality on the closed ball and `pair_deriv_norm_le`.

```lean
theorem tenPert_lipschitz {c η l M : ℝ} (hc0 : 0 < c) (hM : c + ‖tenB c η l‖ * η < M)
    {x y : Coord} (hx : length3 x ≤ η) (hy : length3 y ≤ η) :
    length3 (tenPert c η l M x - tenPert c η l M y) ≤
      ‖tenB c η l‖ / (4 * (M - ‖tenB c η l‖ * η)) * length3 (x - y)
```

### `tenShift_deriv`

**Section 3.4, step 2.** Derivative of the radial shift: κ_M′ = −κ_M·w²/(M² + w²) with w = βηe^ℓ.

```lean
theorem tenShift_deriv {β η M ℓ : ℝ} (hη : 0 < η) (hM : 0 < M) :
    HasDerivAt (fun ℓ => β / (4 * η ^ 2 * √(M ^ 2 + (β * (η * Real.exp ℓ)) ^ 2)))
      (-(β / (4 * η ^ 2 * √(M ^ 2 + (β * (η * Real.exp ℓ)) ^ 2))) *
        ((β * (η * Real.exp ℓ)) ^ 2 / (M ^ 2 + (β * (η * Real.exp ℓ)) ^ 2))) ℓ
```

### `tenShift_small`

**Section 3.4, "the pair tends to zero in C¹", step 2.** For M ≥ 25|β|/η² + 1 the radial shift is small on the strip: |κ_M| ≤ |β|/(4η²M) ≤ 1/100 and |κ_M′| ≤ |κ_M|.

```lean
theorem tenShift_small {c η l M : ℝ} (hη : 0 < η) (hM : 25 * |tenBeta c η l| / η ^ 2 + 1 ≤ M) :
    smallShift (tenShift c η l M)
```

### `tenloss_decomp`

**Section 3.4, "the remaining field is the original one multiplied by 8/10".** On the saturated ball the ten-loss field is (8/10)c(Fη + R_M).

```lean
theorem tenloss_decomp {c η l M : ℝ} (hc0 : 0 < c) (hη : 0 ≤ η) (hc : η ≤ cap) (x : Coord)
    (hx : length3 x ≤ η) :
    tenField c η (tenB c η l) tenAxis M x = (8 / 10 * c) • (unitField η x + tenPert c η l M x)
```

### `tenloss_lipschitz`

**Section 1.1, global flow.** The ten-loss field is globally Lipschitz for any B, e and M.

```lean
theorem tenloss_lipschitz {c : ℝ} (hc : 0 < c) (η : ℝ) (B : V ℝ →L[ℝ] V ℝ) (e : V ℝ) (M : ℝ) :
    ∃ K, LipschitzWith K (tenField c η B e M)
```

### `tenloss_flow`

**Section 1.1, global flow.** The ten-loss flow has exactly one solution on all of ℝ through every point (from `ode_lipschitz_existsUnique`).

```lean
theorem tenloss_flow {c : ℝ} (hc : 0 < c) (η : ℝ) (B : V ℝ →L[ℝ] V ℝ) (e : V ℝ) (M : ℝ)
    (x₀ : Coord) :
    ∃! δ : ℝ → Coord, δ 0 = x₀ ∧ ∀ t, HasDerivAt δ (tenField c η B e M (δ t)) t
```

### `tenloss_contDiffAt`

**Section 3.4, smoothness near the orbit.** Where ‖x‖ < η and M > c + ‖B‖η the ten-loss field is C^n for every n.

```lean
theorem tenloss_contDiffAt {n : WithTop ℕ∞} {c η M : ℝ} (hc0 : 0 < c) (hη : 0 ≤ η)
    (hc : η ≤ cap) (B : V ℝ →L[ℝ] V ℝ) {e : V ℝ} (he : ‖e‖ = 1) (hM : c + ‖B‖ * η < M)
    {x : Coord} (hx : length3 x < η) : ContDiffAt ℝ n (tenField c η B e M) x
```

### `tenloss_setup`

**Section 3.4, steps 1 to 3 collected.** For M above the threshold: κ_M is small, M > c + ‖B_bal‖η, ε ≤ 1, R_M has zero vertical component on the plane, is radial on the annulus and ε-Lipschitz on the saturated ball, the field is (8/10)c(Fη + R_M) there, and it is globally Lipschitz.

```lean
theorem tenloss_setup {c η l M : ℝ} (hc0 : 0 < c) (hη : 0 < η) (hc : η ≤ cap)
    (hM : tenThreshold c η l ≤ M) :
    smallShift (tenShift c η l M) ∧ c + ‖tenB c η l‖ * η < M ∧
    ‖tenB c η l‖ / (4 * (M - ‖tenB c η l‖ * η)) ≤ 1 ∧
    (∀ x, x 2 = 0 → length3 x ≤ η → tenPert c η l M x 2 = 0) ∧
    (∀ x ∈ planarAnnulus η,
      tenPert c η l M x = -(η ^ 2 * tenShift c η l M (Real.log (length3 x / η))) • x) ∧
    (∀ x y, length3 x ≤ η → length3 y ≤ η →
      length3 (tenPert c η l M x - tenPert c η l M y) ≤
        ‖tenB c η l‖ / (4 * (M - ‖tenB c η l‖ * η)) * length3 (x - y)) ∧
    (∀ x, length3 x ≤ η →
      tenFlow c η l M x = (8 / 10 * c) • (unitField η x + tenPert c η l M x)) ∧
    ∃ K, LipschitzWith K (tenFlow c η l M)
```

### `abs_vert_le`

**Auxiliary.** The vertical component is at most the Euclidean length.

```lean
theorem abs_vert_le (v : Coord) : |v 2| ≤ length3 v
```

### `shift_vertical_sign`

**Section 3.3, vertical contraction, for the perturbed field.** If R has zero vertical component on the plane and is ε-Lipschitz on the saturated ball with ε ≤ 1, then x₃(Fη + R)₃(x) ≤ −3x₃² there (against −4x₃² for Fη alone, `unit_vertical_sign`).

```lean
theorem shift_vertical_sign {η ε : ℝ} {R : Coord → Coord} (hη : 0 ≤ η) (hc : η ≤ cap)
    (hε : ε ≤ 1) (hR0 : ∀ x, x 2 = 0 → length3 x ≤ η → R x 2 = 0)
    (hR2 : ∀ x y, length3 x ≤ η → length3 y ≤ η → length3 (R x - R y) ≤ ε * length3 (x - y))
    {x : Coord} (hx : length3 x ≤ η) :
    x 2 * (unitField η x + R x) 2 ≤ -3 * x 2 ^ 2
```

### `shift_on_annulus`

**Auxiliary.** A field equal to k(Fη + R) on the saturated ball, with R radial on the annulus, equals k(Fη − η²κx) on the annulus.

```lean
theorem shift_on_annulus {η k : ℝ} {κ : ℝ → ℝ} {R G : Coord → Coord}
    (hR1 : ∀ x ∈ planarAnnulus η, R x = -(η ^ 2 * κ (Real.log (length3 x / η))) • x)
    (hG : ∀ x, length3 x ≤ η → G x = k • (unitField η x + R x)) :
    ∀ x ∈ planarAnnulus η, G x = k • shiftUnit η κ x
```

### `shift_boundary`

**Section 3.3, attraction off the plane, for the perturbed field.** On the neighbourhood, Fη + R points strictly inward on the sphere ‖x‖ = η, strictly outward horizontally on the cylinder ‖x′‖ = η/5, and strictly toward the plane on |x₃| = η³/1000.

```lean
theorem shift_boundary {η ε : ℝ} {κ : ℝ → ℝ} {R : Coord → Coord} (hη : 0 < η) (hc : η ≤ cap)
    (hκ : smallShift κ) (hε : ε ≤ 1)
    (hR0 : ∀ x, x 2 = 0 → length3 x ≤ η → R x 2 = 0)
    (hR1 : ∀ x ∈ planarAnnulus η, R x = -(η ^ 2 * κ (Real.log (length3 x / η))) • x)
    (hR2 : ∀ x y, length3 x ≤ η → length3 y ≤ η → length3 (R x - R y) ≤ ε * length3 (x - y))
    {x : Coord} (hx : x ∈ nearAnnulus η) :
    (length3 x = η → x ⬝ᵥ (unitField η x + R x) < 0) ∧
    (length3 (planarPart x) = η / 5 → 0 < planarPart x ⬝ᵥ (unitField η x + R x)) ∧
    (|x 2| = η ^ 3 / 1000 → x 2 * (unitField η x + R x) 2 < 0)
```

### `shift_near_forward`

**Section 3.3, attraction off the plane, for the perturbed field.** The neighbourhood is forward invariant for every field equal to k(Fη + R) on the saturated ball (k > 0).

```lean
theorem shift_near_forward {η ε k : ℝ} {κ : ℝ → ℝ} {R G : Coord → Coord} (hη : 0 < η)
    (hc : η ≤ cap) (hκ : smallShift κ) (hε : ε ≤ 1) (hk : 0 < k)
    (hR0 : ∀ x, x 2 = 0 → length3 x ≤ η → R x 2 = 0)
    (hR1 : ∀ x ∈ planarAnnulus η, R x = -(η ^ 2 * κ (Real.log (length3 x / η))) • x)
    (hR2 : ∀ x y, length3 x ≤ η → length3 y ≤ η → length3 (R x - R y) ≤ ε * length3 (x - y))
    (hG : ∀ x, length3 x ≤ η → G x = k • (unitField η x + R x)) {δ : ℝ → Coord}
    (hδ : ∀ t, HasDerivAt δ (G (δ t)) t) (h0 : δ 0 ∈ nearAnnulus η) :
    ∀ t, 0 ≤ t → δ t ∈ nearAnnulus η
```

### `shift_near_vertical`

**Section 3.3, vertical contraction, for the perturbed field.** Along a solution that stays in the saturated ball, |x₃(t)| ≤ |x₃(0)|exp(−3kt).

```lean
theorem shift_near_vertical {η ε k : ℝ} {R G : Coord → Coord} (hη : 0 < η) (hc : η ≤ cap)
    (hε : ε ≤ 1) (hk : 0 < k) (hR0 : ∀ x, x 2 = 0 → length3 x ≤ η → R x 2 = 0)
    (hR2 : ∀ x y, length3 x ≤ η → length3 y ≤ η → length3 (R x - R y) ≤ ε * length3 (x - y))
    (hG : ∀ x, length3 x ≤ η → G x = k • (unitField η x + R x)) {δ : ℝ → Coord}
    (hδ : ∀ t, HasDerivAt δ (G (δ t)) t) (hin : ∀ t, 0 ≤ t → length3 (δ t) ≤ η) :
    ∀ t, 0 ≤ t → |δ t 2| ≤ |δ 0 2| * Real.exp (-(3 * k * t))
```

### `shift_near_attract`

**Section 3.3, attraction off the plane, for the perturbed field.** If γ attracts the planar solutions at rate η log 5 exp(−η²kt/25), every solution starting in the neighbourhood comes within (η log 5 + 2|x₃(0)|)exp(−η²kt/600) of γ. Grönwall runs with Lipschitz constant 46k and error 23k|x₃| from time 23t/24.

```lean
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
      (η * Real.log 5 + 2 * |δ 0 2|) * Real.exp (-(η ^ 2 * k * t / 600))
```

### `shift_interior`

**Section 3.3, for the perturbed field.** A periodic solution in the annulus lies strictly inside it: its length stays in [m, M′] with η/5 < m and M′ < η.

```lean
theorem shift_interior {η ε k T : ℝ} {κ : ℝ → ℝ} {R G : Coord → Coord} (hη : 0 < η)
    (hc : η ≤ cap) (hκ : smallShift κ) (hε : ε ≤ 1) (hk : 0 < k)
    (hR0 : ∀ x, x 2 = 0 → length3 x ≤ η → R x 2 = 0)
    (hR1 : ∀ x ∈ planarAnnulus η, R x = -(η ^ 2 * κ (Real.log (length3 x / η))) • x)
    (hR2 : ∀ x y, length3 x ≤ η → length3 y ≤ η → length3 (R x - R y) ≤ ε * length3 (x - y))
    (hG : ∀ x, length3 x ≤ η → G x = k • (unitField η x + R x)) (hT : 0 < T)
    {γ : ℝ → Coord} (hγ : ∀ t, HasDerivAt γ (G (γ t)) t) (hp : Function.Periodic γ T)
    (hA : ∀ t, γ t ∈ planarAnnulus η) :
    ∃ m M : ℝ, η / 5 < m ∧ M < η ∧ ∀ t, m ≤ length3 (γ t) ∧ length3 (γ t) ≤ M
```

### `shift_vertical_variational`

**Section 3.3, vertical variational equation, for the perturbed field.** Along a continuous curve in the plane strictly inside the saturated ball, at whose points G is C¹, DG(γ t) maps the plane into itself, μ(t) = (DG(γ t)e₃)₃ is continuous and at most −3k, and v₃(t) = v₃(0)exp(∫₀ᵗμ) for every solution of v′ = DG(γ t)v. The bound μ ≤ −3k comes from the slope of G₃ along the vertical line and `shift_vertical_sign`.

```lean
theorem shift_vertical_variational {η ε k : ℝ} {R G : Coord → Coord} (hη : 0 < η)
    (hc : η ≤ cap) (hε : ε ≤ 1) (hk : 0 < k) (hR0 : ∀ x, x 2 = 0 → length3 x ≤ η → R x 2 = 0)
    (hR2 : ∀ x y, length3 x ≤ η → length3 y ≤ η → length3 (R x - R y) ≤ ε * length3 (x - y))
    (hG : ∀ x, length3 x ≤ η → G x = k • (unitField η x + R x)) {γ : ℝ → Coord}
    (hγc : Continuous γ) (hγ2 : ∀ t, γ t 2 = 0) (hin : ∀ t, length3 (γ t) < η)
    (hd : ∀ t, ContDiffAt ℝ 1 G (γ t)) :
    Continuous (fun t => fderiv ℝ G (γ t) verticalDir 2) ∧
    (∀ t, (∀ v : Coord, v 2 = 0 → fderiv ℝ G (γ t) v 2 = 0) ∧
      fderiv ℝ G (γ t) verticalDir 2 ≤ -(3 * k)) ∧
    ∀ v : ℝ → Coord, (∀ t, HasDerivAt v (fderiv ℝ G (γ t) (v t)) t) →
      ∀ t, v t 2 = v 0 2 * Real.exp (∫ s in (0)..t, fderiv ℝ G (γ s) verticalDir 2)
```

### `shift_vertical_multiplier`

**Section 3.3, vertical multiplier.** A continuous vertical entry μ ≤ −3k gives a multiplier exp(∫₀ᵀμ) in (0, exp(−3kT)] ⊂ (0,1).

```lean
theorem shift_vertical_multiplier {k T : ℝ} {μ : ℝ → ℝ} (hμ : Continuous μ)
    (hb : ∀ t, μ t ≤ -(3 * k)) (hk : 0 < k) (hT : 0 < T) :
    0 < Real.exp (∫ t in (0)..T, μ t) ∧
    Real.exp (∫ t in (0)..T, μ t) ≤ Real.exp (-(3 * k * T)) ∧ Real.exp (-(3 * k * T)) < 1
```

### `quadLoss_contDiff`

**Auxiliary.** A quadratic loss is smooth.

```lean
theorem quadLoss_contDiff (u : V ℝ) (A : V ℝ →L[ℝ] V ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (quadLoss u A)
```

### `quadLoss_gradient`

**Auxiliary.** For self-adjoint A the loss v ↦ ⟨u, v⟩ + ½⟨v, Av⟩ has gradient u + Av.

```lean
theorem quadLoss_gradient {A : V ℝ →L[ℝ] V ℝ} (hA : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) (u : V ℝ) :
    _root_.gradient (quadLoss u A) = fun v => u + A v
```

### `tenMean_hermitian`

**Section 3.4.** The mean Hessian 2cH̄ of the eight losses after cap scaling is symmetric.

```lean
theorem tenMean_hermitian (c η : ℝ) : ((2 * c) • meanConj (H η)).IsHermitian
```

### `tenB_symm`

**Section 3.4.** B_bal is self-adjoint.

```lean
theorem tenB_symm (c η l : ℝ) (v w : V ℝ) : ⟪tenB c η l v, w⟫ = ⟪v, tenB c η l w⟫
```

### `seedB_symm`

**Section 3.1.** The Hessian 2cU_pHηU_pᵀ of a seed loss after cap scaling is self-adjoint.

```lean
theorem seedB_symm (c η : ℝ) (p : Frame) (v w : V ℝ) :
    ⟪seedB c η p v, w⟫ = ⟪v, seedB c η p w⟫
```

### `tenLoss_pair`

**Section 3.4, "add the losses ½xᵀB_bal x ± Mx₃".** The two added losses are ½vᵀB_bal v + Mv₃ and ½vᵀB_bal v − Mv₃.

```lean
theorem tenLoss_pair (c η l M : ℝ) (v : V ℝ) :
    tenLoss c η l M (Sum.inr 0) v = 1 / 2 * ⟪v, tenB c η l v⟫ + M * v 2 ∧
    tenLoss c η l M (Sum.inr 1) v = 1 / 2 * ⟪v, tenB c η l v⟫ - M * v 2
```

### `tenLoss_gradient`

**Section 3.4, identification of the gradients.** The gradients of the ten losses are 2c g_p(v) for the seed losses (g_p the sample gradient) and B_bal v ± Me₃ for the pair.

```lean
theorem tenLoss_gradient (c η l M : ℝ) :
    (∀ p (v : V ℝ), _root_.gradient (tenLoss c η l M (Sum.inl p)) v =
      (2 * c) • toLp 2 (sampleGrad η p v.ofLp)) ∧
    (∀ v : V ℝ, _root_.gradient (tenLoss c η l M (Sum.inr 0)) v = tenB c η l v + M • tenAxis) ∧
    (∀ v : V ℝ, _root_.gradient (tenLoss c η l M (Sum.inr 1)) v = tenB c η l v - M • tenAxis)
```

## Theorem 1(2) and 1(3) as single statements

[Clipping.Sharpness](Clipping/Sharpness.lean)

Theorem 1(2) and Theorem 1(3) in dimension three, each as one theorem worded as in the paper. Four definitions are stated for any real inner product space E and any finite index type, so that the same words apply in other dimensions. `quadraticLoss u A` is v ↦ ⟨u, v⟩ + ½⟨v, Av⟩. `clippedFlow c f` is the right side −∑ᵢ (1/card ι) C_c(∇fᵢ) of equation (1) with equal weights, written through `weightedField` and `gradient` exactly as the field of `periodic_clipped_const_eigenvalues` (Theorem 1(1)) with weights 1/card ι. `AttractingPeriodicOrbit F γ T` says that T > 0, γ solves x′ = F(x) on all of ℝ, γ is T-periodic, γ(t) ≠ γ(0) for 0 < t < T (so γ is nonconstant and T is its minimal period), and a neighbourhood of the orbit is attracted exponentially: for some ρ > 0, C and r > 0, every solution δ on ℝ with δ(0) within distance ρ of a point of the orbit has, at every time t ≥ 0, a point γ(s) of the orbit within C exp(−rt) of δ(t). `balanceOp H̄ λ` is 5λI − 4H̄. The eight losses are those of Section 3.4 after cap scaling, fᵢ(v) = 2c(⟨U_p u, v⟩ + ½⟨v, U_p Hη U_pᵀ v⟩) for the frame p labelled by i ∈ Fin 8 (`frameIndex`, from `finProdFinEquiv`), with η = `etaFor B` = min{10⁻¹⁰, (B − K)/16}; the two added losses of Theorem 1(3) are ½vᵀB_bal v ± Mv₃. The proofs assemble `condition_budget`, `orbit_near`, `flow_cap_scale`, `cancellation`, `tenloss_orbit`, `tenloss_equation` and `balance_margin`. The statements differ from the paper's sentences as follows. (i) Dimension three only (`V ℝ`); the extension to every dimension at least three by the identity block of Section 3.4 is `sharpness` and `mean_isotropy` (on ℝ^d: `sharpness_euclidean` and `mean_isotropy_euclidean`), section [Dimensions above three](#dimensions-above-three). (ii) "Hyperbolic attracting periodic orbit" is replaced by `AttractingPeriodicOrbit`, exponential attraction of a neighbourhood of the orbit; hyperbolicity in the spectrum form is not claimed in these two theorems and is added in `sharpness_three_hyperbolic` and `mean_isotropy_three_hyperbolic` (section [Hyperbolicity in the spectrum form](#hyperbolicity-in-the-spectrum-form)). The two multipliers are stated separately: for the eight losses the planar multiplier (derivative of the one-turn map) in `hyperbolic_multiplier` and the vertical multiplier in `orbit_near`, for the ten losses both in `tenloss_orbit`. The attraction bound is uniform on the tube and not proportional to the initial distance to the orbit (it contains the term η log 5 of the planar estimate), so the stronger stability estimate requires the later argument in `paper_orbit_phase`. (iii) The losses are indexed by Fin 8 and by Fin 8 ⊕ Fin 2. (iv) Condition numbers below B are stated in the eigenvalue language of `periodic_clipped_const_eigenvalues`: every eigenvalue of each Hessian is positive and any two eigenvalues μ, ν of the same Hessian satisfy μ < Bν. Each Hessian is also identified with the derivative of the gradient of its loss at every point. Strong convexity is Mathlib's `StrongConvexOn univ m` with one m > 0 for all losses. (v) "The minimizer of the mean loss remains an unbiased equilibrium" is stated as: the mean loss has a strict global minimizer x₀ and the field of equation (1) vanishes at x₀ (in the proof x₀ = 0). (vi) In Theorem 1(3), "sufficiently large λ" is stated as: there is λ₀ such that every λ > λ₀ works (λ is `l`; the proof takes λ₀ = 4(BM₀ − m₀)/(5(B − 1)) with m₀ = c(a² − η²) and M₀ = 2c(a² + 3), condition (balance)). The constant M of the added pair is chosen for each λ (the proof takes M = `tenThreshold c η l`; `ten_orbit` holds for every M at least that), and the orbit comes from `tenloss_orbit`, whose route differs from the paper's return-map argument (section [Persistence of the ten-loss orbit](#persistence-of-the-ten-loss-orbit)). No statement is conditional.

```lean
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def quadraticLoss (u : E) (A : E →L[ℝ] E) (v : E) : ℝ := ⟪u, v⟫ + 1 / 2 * ⟪v, A v⟫
def clippedFlow [CompleteSpace E] {ι : Type*} [Fintype ι] (c : ℝ) (f : ι → E → ℝ) (x : E) : E :=
  -weightedField (fun _ : ι => 1 / (Fintype.card ι : ℝ)) c (fun i => _root_.gradient (f i)) x
def AttractingPeriodicOrbit (F : E → E) (γ : ℝ → E) (T : ℝ) : Prop :=
  0 < T ∧ (∀ t, HasDerivAt γ (F (γ t)) t) ∧ Function.Periodic γ T ∧
    (∀ t ∈ Ioo 0 T, γ t ≠ γ 0) ∧
    ∃ ρ > 0, ∃ C r : ℝ, 0 < r ∧ ∀ δ : ℝ → E, (∀ t, HasDerivAt δ (F (δ t)) t) →
      (∃ s, ‖δ 0 - γ s‖ ≤ ρ) → ∀ t, 0 ≤ t → ∃ s, ‖δ t - γ s‖ ≤ C * Real.exp (-(r * t))
def balanceOp (Hbar : E →L[ℝ] E) (l : ℝ) : E →L[ℝ] E :=
  (5 * l) • ContinuousLinearMap.id ℝ E - (4 : ℝ) • Hbar
def frameIndex : Fin 8 ≃ Frame := (finProdFinEquiv (m := 4) (n := 2)).symm
def eightU (c : ℝ) (i : Fin 8) : V ℝ := (2 * c) • toLp 2 (frame (frameIndex i) *ᵥ seed.ofLp)
def eightA (c η : ℝ) (i : Fin 8) : V ℝ →L[ℝ] V ℝ := seedB c η (frameIndex i)
def tenIndex : Fin 8 ⊕ Fin 2 ≃ Frame ⊕ Fin 2 := Equiv.sumCongr frameIndex (Equiv.refl _)
```

### `sharpness_three`

**Theorem 1(2) in dimension three.** Main statement. For every B > K = 5 + 4√2 and every cap c > 0 there are eight quadratic losses fᵢ(v) = ⟨uᵢ, v⟩ + ½⟨v, Aᵢv⟩ on ℝ³, i ∈ Fin 8, such that: each Aᵢ is self-adjoint and is the Hessian of fᵢ at every point; all fᵢ are m-strongly convex for one m > 0; every eigenvalue of each Aᵢ is positive and any two eigenvalues μ, ν of the same Aᵢ satisfy μ < Bν (individual condition numbers strictly below B); the field of equation (1) with equal weights 1/8 and cap c has an attracting periodic orbit (`AttractingPeriodicOrbit`); and the mean loss (1/8)∑ᵢ fᵢ has a strict global minimizer x₀ at which the field of equation (1) vanishes. The witnesses are `eightU c` and `eightA c (etaFor B)` (`eight_losses`). Differences from the paper's sentence: dimension three, exponential attraction of a neighbourhood instead of hyperbolicity, index type Fin 8 (see the section introduction).

```lean
theorem sharpness_three {B c : ℝ} (hB : K < B) (hc : 0 < c) :
    ∃ (u : Fin 8 → V ℝ) (A : Fin 8 → V ℝ →L[ℝ] V ℝ),
      (∀ i, IsSelfAdjoint (A i) ∧
        ∀ x, fderiv ℝ (_root_.gradient (quadraticLoss (u i) (A i))) x = A i) ∧
      (∃ m > 0, ∀ i, StrongConvexOn univ m (quadraticLoss (u i) (A i))) ∧
      (∀ i μ, Module.End.HasEigenvalue (A i : V ℝ →ₗ[ℝ] V ℝ) μ → 0 < μ) ∧
      (∀ i μ ν, Module.End.HasEigenvalue (A i : V ℝ →ₗ[ℝ] V ℝ) μ →
        Module.End.HasEigenvalue (A i : V ℝ →ₗ[ℝ] V ℝ) ν → μ < B * ν) ∧
      (∃ γ T, AttractingPeriodicOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T) ∧
      ∃ x₀, (∀ x, x ≠ x₀ → (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x₀ <
          (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x) ∧
        clippedFlow c (fun i => quadraticLoss (u i) (A i)) x₀ = 0
```

### `mean_isotropy_three`

**Theorem 1(3) in dimension three, both sentences.** Main statement. For every B > K and every cap c > 0 there are eight losses (uᵢ, Aᵢ) with all the properties of `sharpness_three`, and λ₀ such that for every λ > λ₀ (written `l`), with H̄ = (1/8)∑ᵢ Aᵢ and B_bal = 5λI − 4H̄ (`balanceOp`), there is M for which the ten losses f indexed by Fin 8 ⊕ Fin 2, namely the eight fᵢ and the two losses v ↦ ±Mv₃ + ½⟨v, B_bal v⟩ (linear terms ±Me₃ with e₃ = `EuclideanSpace.single 2 1`), satisfy: B_bal is self-adjoint; each of the ten losses has Hessian Aᵢ or B_bal at every point; all ten are m-strongly convex for one m > 0; every eigenvalue of B_bal is positive and any two satisfy μ < Bν, so with the eight Hessians all ten condition numbers are strictly below B; the mean Hessian (1/10)(∑ᵢ Aᵢ + 2B_bal) is λI; the field of equation (1) with equal weights 1/10 and cap c has an attracting periodic orbit (`AttractingPeriodicOrbit`); and the mean loss (1/10)∑ₖ fₖ has a strict global minimizer at which the field of equation (1) vanishes. The second sentence of Theorem 1(3) is the choice B_bal = 5λI − 4H̄ for both added Hessians. Differences from the paper's sentences: dimension three, exponential attraction of a neighbourhood instead of hyperbolicity, index type Fin 8 ⊕ Fin 2, λ₀ and M as in (vi) of the section introduction.

```lean
theorem mean_isotropy_three {B c : ℝ} (hB : K < B) (hc : 0 < c) :
    ∃ (u : Fin 8 → V ℝ) (A : Fin 8 → V ℝ →L[ℝ] V ℝ),
      (∀ i, IsSelfAdjoint (A i) ∧
        ∀ x, fderiv ℝ (_root_.gradient (quadraticLoss (u i) (A i))) x = A i) ∧
      (∃ m > 0, ∀ i, StrongConvexOn univ m (quadraticLoss (u i) (A i))) ∧
      (∀ i μ, Module.End.HasEigenvalue (A i : V ℝ →ₗ[ℝ] V ℝ) μ → 0 < μ) ∧
      (∀ i μ ν, Module.End.HasEigenvalue (A i : V ℝ →ₗ[ℝ] V ℝ) μ →
        Module.End.HasEigenvalue (A i : V ℝ →ₗ[ℝ] V ℝ) ν → μ < B * ν) ∧
      (∃ γ T, AttractingPeriodicOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T) ∧
      (∃ x₀, (∀ x, x ≠ x₀ → (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x₀ <
          (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x) ∧
        clippedFlow c (fun i => quadraticLoss (u i) (A i)) x₀ = 0) ∧
      ∃ l₀ : ℝ, ∀ l, l₀ < l → ∃ Bbal : V ℝ →L[ℝ] V ℝ,
        Bbal = balanceOp ((1 / 8 : ℝ) • ∑ i, A i) l ∧
        ∃ (M : ℝ) (f : Fin 8 ⊕ Fin 2 → V ℝ → ℝ),
          f = Sum.elim (fun i => quadraticLoss (u i) (A i))
            (fun j => quadraticLoss (![M, -M] j • EuclideanSpace.single 2 1) Bbal) ∧
          IsSelfAdjoint Bbal ∧
          (∀ k x, fderiv ℝ (_root_.gradient (f k)) x = Sum.elim A (fun _ => Bbal) k) ∧
          (∃ m > 0, ∀ k, StrongConvexOn univ m (f k)) ∧
          (∀ μ, Module.End.HasEigenvalue (Bbal : V ℝ →ₗ[ℝ] V ℝ) μ → 0 < μ) ∧
          (∀ μ ν, Module.End.HasEigenvalue (Bbal : V ℝ →ₗ[ℝ] V ℝ) μ →
            Module.End.HasEigenvalue (Bbal : V ℝ →ₗ[ℝ] V ℝ) ν → μ < B * ν) ∧
          (1 / 10 : ℝ) • (∑ i, A i + (2 : ℝ) • Bbal) = l • ContinuousLinearMap.id ℝ (V ℝ) ∧
          (∃ γ T, AttractingPeriodicOrbit (clippedFlow c f) γ T) ∧
          ∃ x₀, (∀ x, x ≠ x₀ → (1 / 10 : ℝ) * ∑ k, f k x₀ < (1 / 10 : ℝ) * ∑ k, f k x) ∧
            clippedFlow c f x₀ = 0
```

### `eight_losses`

**Theorem 1(2) in dimension three, with the witnesses.** The conjuncts of `sharpness_three` for uᵢ = `eightU c i` and Aᵢ = `eightA c (etaFor B) i`. Strong convexity holds with m = 2cλ_min(Hη).

```lean
theorem eight_losses {B c : ℝ} (hB : K < B) (hc : 0 < c) :
    (∀ i, IsSelfAdjoint (eightA c (etaFor B) i) ∧ ∀ x, fderiv ℝ (_root_.gradient
      (quadraticLoss (eightU c i) (eightA c (etaFor B) i))) x = eightA c (etaFor B) i) ∧
    (∃ m > 0, ∀ i, StrongConvexOn univ m (quadraticLoss (eightU c i) (eightA c (etaFor B) i))) ∧
    (∀ i μ, Module.End.HasEigenvalue (eightA c (etaFor B) i : V ℝ →ₗ[ℝ] V ℝ) μ → 0 < μ) ∧
    (∀ i μ ν, Module.End.HasEigenvalue (eightA c (etaFor B) i : V ℝ →ₗ[ℝ] V ℝ) μ →
      Module.End.HasEigenvalue (eightA c (etaFor B) i : V ℝ →ₗ[ℝ] V ℝ) ν → μ < B * ν) ∧
    (∃ γ T, AttractingPeriodicOrbit
      (clippedFlow c fun i => quadraticLoss (eightU c i) (eightA c (etaFor B) i)) γ T) ∧
    ∃ x₀, (∀ x, x ≠ x₀ →
        (1 / 8 : ℝ) * ∑ i, quadraticLoss (eightU c i) (eightA c (etaFor B) i) x₀ <
        (1 / 8 : ℝ) * ∑ i, quadraticLoss (eightU c i) (eightA c (etaFor B) i) x) ∧
      clippedFlow c (fun i => quadraticLoss (eightU c i) (eightA c (etaFor B) i)) x₀ = 0
```

### `quadraticLoss_gradient`

**Auxiliary.** For self-adjoint A the loss v ↦ ⟨u, v⟩ + ½⟨v, Av⟩ has gradient u + Av, in any real Hilbert space.

```lean
theorem quadraticLoss_gradient [CompleteSpace E] {A : E →L[ℝ] E} (hA : IsSelfAdjoint A)
    (u : E) : _root_.gradient (quadraticLoss u A) = fun v => u + A v
```

### `quadraticLoss_hessian`

**Section 1.1, Hessian of a quadratic loss.** For self-adjoint A the derivative of the gradient of the quadratic loss is A at every point; this is the operator whose eigenvalues enter `periodic_clipped_const_eigenvalues`.

```lean
theorem quadraticLoss_hessian [CompleteSpace E] {A : E →L[ℝ] E} (hA : IsSelfAdjoint A)
    (u x : E) : fderiv ℝ (_root_.gradient (quadraticLoss u A)) x = A
```

### `quadraticLoss_contDiff`

**Auxiliary.** A quadratic loss is smooth.

```lean
theorem quadraticLoss_contDiff (u : E) (A : E →L[ℝ] E) {n : WithTop ℕ∞} :
    ContDiff ℝ n (quadraticLoss u A)
```

### `quadraticLoss_strongConvexOn`

**Section 1.1, strong convexity.** If A is self-adjoint and m‖v‖² ≤ ⟨v, Av⟩ for all v, the quadratic loss is m-strongly convex on the whole space (Mathlib's `StrongConvexOn`).

```lean
theorem quadraticLoss_strongConvexOn [CompleteSpace E] {A : E →L[ℝ] E} (hA : IsSelfAdjoint A)
    {m : ℝ} (hm : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v, A v⟫) (u : E) :
    StrongConvexOn univ m (quadraticLoss u A)
```

### `exists_eigenvalue_le_inner`

**Auxiliary, Rayleigh quotient.** On a nontrivial finite-dimensional space a self-adjoint A has an eigenvalue μ (the minimum of the Rayleigh quotient) with μ‖v‖² ≤ ⟨v, Av⟩ for every v.

```lean
theorem exists_eigenvalue_le_inner [CompleteSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {A : E →L[ℝ] E} (hA : IsSelfAdjoint A) :
    ∃ μ, Module.End.HasEigenvalue (A : E →ₗ[ℝ] E) μ ∧ ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪v, A v⟫
```

### `clippedFlow_equiv`

**Auxiliary.** Relabelling the losses by a bijection does not change the field of equation (1).

```lean
theorem clippedFlow_equiv [CompleteSpace E] {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (c : ℝ) (f : κ → E → ℝ) : clippedFlow c (fun i => f (e i)) = clippedFlow c f
```

### `quadratic_mean_min`

**Section 3.1, minimizer of the mean loss.** If the linear terms sum to zero and every Hessian satisfies m‖v‖² ≤ ⟨v, Aᵢv⟩ with m > 0, then 0 is the strict global minimizer of every positive multiple of the summed loss.

```lean
theorem quadratic_mean_min {ι : Type*} [Fintype ι] [Nonempty ι] {u : ι → E}
    {A : ι → E →L[ℝ] E} {m w : ℝ} (hm : 0 < m) (hA : ∀ i v, m * ‖v‖ ^ 2 ≤ ⟪v, A i v⟫)
    (hu : ∑ i, u i = 0) (hw : 0 < w) (x : E) (hx : x ≠ 0) :
    w * ∑ i, quadraticLoss (u i) (A i) 0 < w * ∑ i, quadraticLoss (u i) (A i) x
```

### `balanceOp_mean`

**Section 3.4, "the new mean Hessian is (8H̄ + 2B_bal)/10 = λI".** For any operator S (the sum of the eight Hessians) and B_bal = 5λI − 4(S/8), (1/10)(S + 2B_bal) = λI.

```lean
theorem balanceOp_mean (S : E →L[ℝ] E) (l : ℝ) :
    (1 / 10 : ℝ) • (S + (2 : ℝ) • balanceOp ((1 / 8 : ℝ) • S) l) =
      l • ContinuousLinearMap.id ℝ E
```

### `hermitian_eigen`

**Auxiliary.** If a symmetric real matrix M satisfies Mw = zw with w ≠ 0, then z is one of its ordered eigenvalues (through the characteristic polynomial).

```lean
theorem hermitian_eigen {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    (hM : M.IsHermitian) {w : n → ℝ} {z : ℝ} (hw : w ≠ 0) (h : M *ᵥ w = z • w) :
    ∃ j, z = hM.eigenvalues j
```

### `attracting_of_coord`

**Auxiliary, transfer to the Euclidean space.** A periodic solution γ of x′ = G(x) in coordinates with minimal period T, a tube of radius ρ around it inside a set N, and a rate C exp(−rt) at which every solution starting in N approaches the orbit give an attracting periodic orbit of every field F on the Euclidean space that equals G in coordinates.

```lean
theorem attracting_of_coord {F : V ℝ → V ℝ} {G : Coord → Coord}
    (hFG : ∀ x, F (toLp 2 x) = toLp 2 (G x)) {γ : ℝ → Coord} {T : ℝ} (hT : 0 < T)
    (hd : ∀ t, HasDerivAt γ (G (γ t)) t) (hp : Function.Periodic γ T)
    (hmin : ∀ t ∈ Ioo 0 T, γ t ≠ γ 0) {N : Set Coord} {ρ C r : ℝ} (hρ : 0 < ρ)
    (htube : ∀ x : Coord, (∃ s, length3 (x - γ s) ≤ ρ) → x ∈ N) (hr : 0 < r)
    (hatt : ∀ δ : ℝ → Coord, (∀ t, HasDerivAt δ (G (δ t)) t) → δ 0 ∈ N → ∀ t, 0 ≤ t →
      ∃ s, length3 (δ t - γ s) ≤ C * Real.exp (-(r * t))) :
    AttractingPeriodicOrbit F (fun t => toLp 2 (γ t)) T
```

### `quadLoss_eq_quadraticLoss`

**Auxiliary.** On the Euclidean space `quadLoss` is `quadraticLoss`.

```lean
theorem quadLoss_eq_quadraticLoss (u : V ℝ) (A : V ℝ →L[ℝ] V ℝ) :
    quadLoss u A = quadraticLoss u A
```

### `eightU_sum`

**Section 3.1, ∑_U Uu = 0.** The eight linear terms after cap scaling sum to zero (from `cancellation`).

```lean
theorem eightU_sum (c : ℝ) : ∑ i, eightU c i = 0
```

### `eightA_selfAdjoint`

**Section 3.1.** The eight Hessians 2cU_pHηU_pᵀ are self-adjoint.

```lean
theorem eightA_selfAdjoint (c η : ℝ) (i : Fin 8) : IsSelfAdjoint (eightA c η i)
```

### `seedB_eigenvalue`

**Section 3.1, individual condition numbers.** Every eigenvalue of the Hessian 2cU_pHηU_pᵀ of a seed loss after cap scaling is 2c times an eigenvalue of Hη.

```lean
theorem seedB_eigenvalue {c η μ : ℝ} (hc : 0 < c) (p : Frame)
    (h : Module.End.HasEigenvalue (seedB c η p : V ℝ →ₗ[ℝ] V ℝ) μ) :
    ∃ j, μ = 2 * c * eig η j
```

### `eight_flow`

**Section 3.4, cap.** The field of equation (1) for the eight losses, `clippedFlow`, is in coordinates the field `flowCapField c η` of Proposition 3 at cap c.

```lean
theorem eight_flow (c η : ℝ) (x : Coord) :
    clippedFlow c (fun i => quadraticLoss (eightU c i) (eightA c η i)) (toLp 2 x) =
      toLp 2 (flowCapField c η x)
```

### `eig_range`

**Section 3.1.** For 0 < η ≤ 10⁻¹⁰ every eigenvalue of Hη lies between the smallest and the largest, and the smallest is positive.

```lean
theorem eig_range {η : ℝ} (hη : 0 < η) (hcap : η ≤ cap) (j : Fin 3) :
    0 < botEig η ∧ botEig η ≤ eig η j ∧ eig η j ≤ topEig η
```

### `eight_inner_lower`

**Section 3.1, strong convexity of the eight losses.** Each of the eight Hessians satisfies 2cλ_min(Hη)‖v‖² ≤ ⟨v, Aᵢv⟩.

```lean
theorem eight_inner_lower {c η : ℝ} (hc : 0 < c) (hη : 0 < η) (hcap : η ≤ cap) (i : Fin 8)
    (v : V ℝ) : 2 * c * botEig η * ‖v‖ ^ 2 ≤ ⟪v, eightA c η i v⟫
```

### `eight_eigenvalues`

**Section 3.1, individual condition numbers below B.** If κ(Hη) < B, the eigenvalues of each of the eight Hessians are positive and any two of them satisfy μ < Bν.

```lean
theorem eight_eigenvalues {B c η : ℝ} (hc : 0 < c) (hη : 0 < η) (hcap : η ≤ cap)
    (hκ : kappa η < B) (i : Fin 8) :
    (∀ μ, Module.End.HasEigenvalue (eightA c η i : V ℝ →ₗ[ℝ] V ℝ) μ → 0 < μ) ∧
    ∀ μ ν, Module.End.HasEigenvalue (eightA c η i : V ℝ →ₗ[ℝ] V ℝ) μ →
      Module.End.HasEigenvalue (eightA c η i : V ℝ →ₗ[ℝ] V ℝ) ν → μ < B * ν
```

### `eight_orbit`

**Theorem 1(2), the orbit.** The field of equation (1) for the eight losses has an attracting periodic orbit: the orbit of `orbit_near` at cap c, with the tube of radius ρ around it inside N = {η/5 ≤ ‖x′‖, ‖x‖ ≤ η, |x₃| ≤ η³/1000} and the uniform bound (η log 5 + 2η³/1000) exp(−η²ct/600) on N.

```lean
theorem eight_orbit {c η : ℝ} (hc : 0 < c) (hη : 0 < η) (hcap : η ≤ cap) :
    ∃ γ T, AttractingPeriodicOrbit
      (clippedFlow c fun i => quadraticLoss (eightU c i) (eightA c η i)) γ T
```

### `eight_equilibrium`

**Section 3.1, "x = 0 is both the minimizer of the mean loss and an unbiased equilibrium".** The mean of the eight losses has the strict global minimizer 0, and the field of equation (1) vanishes there (`flow_cap_scale`, `field_zero`).

```lean
theorem eight_equilibrium {c η : ℝ} (hc : 0 < c) (hη : 0 < η) (hcap : η ≤ cap) :
    ∃ x₀, (∀ x, x ≠ x₀ → (1 / 8 : ℝ) * ∑ i, quadraticLoss (eightU c i) (eightA c η i) x₀ <
        (1 / 8 : ℝ) * ∑ i, quadraticLoss (eightU c i) (eightA c η i) x) ∧
      clippedFlow c (fun i => quadraticLoss (eightU c i) (eightA c η i)) x₀ = 0
```

### `tenBal_diagonal`

**Section 3.4.** B_bal after cap scaling is diagonal with entries 5λ − 4m₀, 5λ − 4m₀, 5λ − 4M₀, where m₀ = c(a² − η²) and M₀ = 2c(a² + 3).

```lean
theorem tenBal_diagonal (c η l : ℝ) :
    tenBal c η l = Matrix.diagonal ![5 * l - 4 * (c * (a ^ 2 - η ^ 2)),
      5 * l - 4 * (c * (a ^ 2 - η ^ 2)), 5 * l - 4 * (2 * c * (a ^ 2 + 3))]
```

### `tenB_eigenvalue`

**Section 3.4.** Every eigenvalue of B_bal after cap scaling is 5λ − 4m₀ or 5λ − 4M₀.

```lean
theorem tenB_eigenvalue {c η l μ : ℝ}
    (h : Module.End.HasEigenvalue (tenB c η l : V ℝ →ₗ[ℝ] V ℝ) μ) :
    μ = 5 * l - 4 * (c * (a ^ 2 - η ^ 2)) ∨ μ = 5 * l - 4 * (2 * c * (a ^ 2 + 3))
```

### `eightA_balance`

**Section 3.4, B_bal = 5λI − 4H̄.** `tenB c η l` is the balancing operator of the mean H̄ = (1/8)∑ᵢ Aᵢ of the eight Hessians.

```lean
theorem eightA_balance (c η l : ℝ) :
    balanceOp ((1 / 8 : ℝ) • ∑ i, eightA c η i) l = tenB c η l
```

### `ten_flow`

**Section 3.4.** The field of equation (1) for the ten losses, `clippedFlow`, is in coordinates the ten-loss field `tenFlow`.

```lean
theorem ten_flow (c η l M : ℝ) (x : Coord) :
    clippedFlow c (Sum.elim (fun i => quadraticLoss (eightU c i) (eightA c η i))
      (fun j => quadraticLoss (![M, -M] j • EuclideanSpace.single 2 1) (tenB c η l)))
      (toLp 2 x) = toLp 2 (tenFlow c η l M x)
```

### `tenB_selfAdjoint`

**Section 3.4.** B_bal is self-adjoint.

```lean
theorem tenB_selfAdjoint (c η l : ℝ) : IsSelfAdjoint (tenB c η l)
```

### `tenB_inner_lower`

**Section 3.4, strong convexity of the pair.** For c > 0, (5λ − 4M₀)‖v‖² ≤ ⟨v, B_bal v⟩.

```lean
theorem tenB_inner_lower {c η l : ℝ} (hc : 0 < c) (v : V ℝ) :
    (5 * l - 4 * (2 * c * (a ^ 2 + 3))) * ‖v‖ ^ 2 ≤ ⟪v, tenB c η l v⟫
```

### `tenB_eigenvalues`

**Section 3.4, condition (balance).** For B > 1 and λ > 4(BM₀ − m₀)/(5(B − 1)) the eigenvalues of B_bal are positive and any two of them satisfy μ < Bν.

```lean
theorem tenB_eigenvalues {B c η l : ℝ} (hc : 0 < c) (hB : 1 < B)
    (hl : 4 * (B * (2 * c * (a ^ 2 + 3)) - c * (a ^ 2 - η ^ 2)) / (5 * (B - 1)) < l) :
    (∀ μ, Module.End.HasEigenvalue (tenB c η l : V ℝ →ₗ[ℝ] V ℝ) μ → 0 < μ) ∧
    ∀ μ ν, Module.End.HasEigenvalue (tenB c η l : V ℝ →ₗ[ℝ] V ℝ) μ →
      Module.End.HasEigenvalue (tenB c η l : V ℝ →ₗ[ℝ] V ℝ) ν → μ < B * ν
```

### `ten_orbit`

**Theorem 1(3), the orbit.** For M ≥ `tenThreshold c η l` the field of equation (1) for the ten losses has an attracting periodic orbit: the orbit of `tenloss_orbit`, with the tube of radius ρ around it inside N and the uniform bound (η log 5 + 2η³/1000) exp(−η²(8/10)ct/600) on N.

```lean
theorem ten_orbit {c η l M : ℝ} (hc : 0 < c) (hη : 0 < η) (hcap : η ≤ cap)
    (hM : tenThreshold c η l ≤ M) :
    ∃ γ T, AttractingPeriodicOrbit (clippedFlow c
      (Sum.elim (fun i => quadraticLoss (eightU c i) (eightA c η i))
        (fun j => quadraticLoss (![M, -M] j • EuclideanSpace.single 2 1) (tenB c η l)))) γ T
```

### `ten_equilibrium`

**Section 3.4, "the two new linear terms cancel, as do their clipped gradients at zero".** If all ten Hessians satisfy m‖v‖² ≤ ⟨v, Hv⟩ with m > 0, the mean of the ten losses has the strict global minimizer 0, and the field of equation (1) vanishes there (`tenloss_mean`, `field_zero`, `pair_cancel`).

```lean
theorem ten_equilibrium {c η l M m : ℝ} (hc : 0 < c) (hm : 0 < m)
    (h8 : ∀ i v, m * ‖v‖ ^ 2 ≤ ⟪v, eightA c η i v⟫)
    (h2 : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v, tenB c η l v⟫) :
    ∃ x₀, (∀ x, x ≠ x₀ → (1 / 10 : ℝ) * ∑ k, Sum.elim
          (fun i => quadraticLoss (eightU c i) (eightA c η i))
          (fun j => quadraticLoss (![M, -M] j • EuclideanSpace.single 2 1) (tenB c η l)) k x₀ <
        (1 / 10 : ℝ) * ∑ k, Sum.elim (fun i => quadraticLoss (eightU c i) (eightA c η i))
          (fun j => quadraticLoss (![M, -M] j • EuclideanSpace.single 2 1) (tenB c η l)) k x) ∧
      clippedFlow c (Sum.elim (fun i => quadraticLoss (eightU c i) (eightA c η i))
        (fun j => quadraticLoss (![M, -M] j • EuclideanSpace.single 2 1) (tenB c η l))) x₀ = 0
```

## Dimensions above three

[Clipping.Block](Clipping/Block.lean), [Clipping.BlockLoss](Clipping/BlockLoss.lean), [Clipping.SharpnessDim](Clipping/SharpnessDim.lean)

Theorem 1(2) and Theorem 1(3) in every dimension at least three, with the definitions `quadraticLoss`, `clippedFlow`, `AttractingPeriodicOrbit` and `balanceOp` of the previous section and the same conjuncts as `sharpness_three` and `mean_isotropy_three`: `sharpness` and `mean_isotropy` for every finite-dimensional real inner product space E with 3 ≤ dim E (the form of `periodic_clipped_const_eigenvalues`), and `sharpness_euclidean` and `mean_isotropy_euclidean` on ℝ^d = `EuclideanSpace ℝ (Fin d)` for every d ≥ 3. The construction is the identity block of Section 3.4. On the model space ℝ³ × Z with the 2-norm (`WithLp 2 (V ℝ × Z)`) each loss of dimension three is extended to (x, z) ↦ ⟨uᵢ, x⟩ + ½⟨x, Aᵢx⟩ + ½κᵢ‖z‖², with Hessian Aᵢ ⊕ κᵢI (`blockOp`) and zero linear coefficient on Z. For the eight losses κᵢ = 2c (the identity block, multiplied by 2c like the rest of each loss under cap scaling). For Theorem 1(3), B_bal = 5λI − 4H̄ is formed in the whole space, where H̄ = H̄₃ ⊕ 2cI, so B_bal = (5λI − 4H̄₃) ⊕ (5λ − 8c)I (`blockOp_mean`, `blockOp_balance`, `eightA_balance`), and the linear terms of the added pair are (±Me₃, 0). The dynamics rest on a general theorem about a contracting block with no clipping-specific content, `block_attracting`: if G is globally Lipschitz on X with an attracting periodic orbit γ, and a field F on X × Z satisfies F(x, 0) = (G(x), 0), ‖F(w)₁ − G(w₁)‖ ≤ a‖w₂‖ and F(w)₂ = −σ(w)w₂ with σ ≥ 0 everywhere and σ bounded below by a positive constant on bounded sets, then t ↦ (γ(t), 0) is an attracting periodic orbit of F with the same period. The proof compares the first component on windows of fixed length t₁ with solutions of x′ = G(x) (Gronwall's inequality through `dist_le_of_approx_trajectories_ODE`, global solutions by `ode_exists`) while ‖z‖ decays exponentially (`snd_decay`), and restarts the attraction of γ at the window start ⌊θt/t₁⌋t₁ for a fixed θ ∈ (0, 1). For the clipped field of the extended losses the three properties are `model_flow_zero`, `model_flow_fst_sub` (a = ∑ᵢ|κᵢ|, from `clip_lipschitz`) and `model_flow_snd` with `model_rate_lower`; G is globally Lipschitz by `quadratic_flow_lipschitz` (constant ∑ᵢ‖Aᵢ‖); together they give `model_attracting`. Every eigenvalue of A ⊕ κI is an eigenvalue of A or equals κ (`blockOp_eigenvalue`). Since λ_min(Hη) ≤ 1 ≤ λ_max(Hη) (`eig_one`, from `extreme_inner`), the added eigenvalue 2c lies in [2cλ_min(Hη), 2cλ_max(Hη)] and the individual condition numbers stay below B (`eight_block_eig`). For the ten losses the smallest eigenvalue of H̄ on the whole space is 2c, below c(a² − η²) (`two_c_le`), so condition (balance) is used with m₀ = 2c and M₀ = 2c(a² + 3): λ₀ = 4(BM₀ − 2c)/(5(B − 1)), and every eigenvalue of B_bal lies in [5λ − 4M₀, 5λ − 8c] (`ten_block_eig`). The statements on E are transported from the model by a linear isometry L of E onto ℝ³ × ℝ^(dim E − 3) (`exists_model_isometry`, from orthonormal bases): the losses on E are v ↦ ⟨L⁻¹ũ, v⟩ + ½⟨v, L⁻¹ÃLv⟩ (`conjOp`), and gradients, clipping, eigenvalues, strong convexity, the orbit and the mean Hessian are carried over (`conj_pack`, `conjOp_eigenvalue`, `clippedFlow_conj`, `attracting_conj`, `conjOp_balance`). In the sections of Clipping.BlockLoss that use gradients or adjoints, and in Clipping.SharpnessDim, the spaces are also complete (`[CompleteSpace _]`, see the variable lines below); each header uses only the instances it needs. The statements differ from the paper's sentences as follows. (i) The paper's variational statement ż = −(∑_U ‖g_U‖⁻¹/8)z for the added coordinates along the orbit (doubled time convention) appears as the exact Z-component of the field at every point, F(w)₂ = −σ(w)z with σ(w) = ∑ᵢ (1/card ι) c/max{c, ‖gᵢ(w)‖} κᵢ, where gᵢ(w) is the gradient of the i-th extended loss (`model_flow_snd`), and it is used through `block_attracting`. The paper's "the mixed blocks vanish there" is replaced by the global bound ‖F(w)₁ − G(w₁)‖ ≤ (∑ᵢ|κᵢ|)‖z‖ (`model_flow_fst_sub`), and the invariance of the three-dimensional subspace is `model_flow_zero`. No variational equation, multiplier or Floquet exponent of the extended orbit is stated in this section; the spectrum of the derivative of the time-T map at the extended orbit is in section [Hyperbolicity in dimensions above three](#hyperbolicity-in-dimensions-above-three). (ii) On a general E the losses are the model losses conjugated by an isometry L that the statement does not specify, and in `mean_isotropy` the linear terms of the added pair are ±Me for a unit vector e (e = L⁻¹(e₃, 0)) in place of ±Mx₃. On ℝ^d, `mean_isotropy_euclidean` uses the isometry that keeps the first three coordinates (`exists_euclidean_isometry`), so the pair is ±Mx₃ + ½⟨x, B_bal x⟩ with x₃ the third coordinate, as in the paper; the eight linear terms and Hessians remain existential there. (iii) λ₀ comes from (balance) with m₀ = 2c, the smallest eigenvalue of H̄ in dimension above three. The theorems include dim E = 3 (Z = ℝ⁰), where this λ₀ is at least the λ₀ of `mean_isotropy_three`; for d = 3, `mean_isotropy_three` is the sharper statement. (iv) The constants C and r of `AttractingPeriodicOrbit` for the extended orbit come from the proof of `block_attracting` (the rate is min{r₃s₀/(2(s₀ + K′)), s₀/2}, with r₃ the rate in dimension three, K′ a Lipschitz constant of G plus one and s₀ a lower bound of σ on a ball) and are not stated. (v) Items (ii) to (vi) of the previous section apply unchanged: exponential attraction of a neighbourhood instead of hyperbolicity (which is added in `sharpness_hyperbolic` and `mean_isotropy_hyperbolic`), index types Fin 8 and Fin 8 ⊕ Fin 2, condition numbers in eigenvalue language, the minimizer of the mean loss as a strict global minimizer at which the field vanishes, and λ₀ and M existential (the proof takes M = `tenThreshold c η l`). No statement is conditional.

```lean
-- Clipping.Block
variable {X Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
-- Clipping.BlockLoss
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {X Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup M] [InnerProductSpace ℝ M]
-- Clipping.SharpnessDim
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def blockOp (A : X →L[ℝ] X) (κ : ℝ) : WithLp 2 (X × Z) →L[ℝ] WithLp 2 (X × Z) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ X Z).symm.toContinuousLinearMap ∘L
    (A.prodMap (κ • ContinuousLinearMap.id ℝ Z)) ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℝ X Z).toContinuousLinearMap
def conjOp (L : E ≃ₗᵢ[ℝ] M) (A : M →L[ℝ] M) : E →L[ℝ] E :=
  (L.symm.toContinuousLinearEquiv : M →L[ℝ] E) ∘L A ∘L (L.toContinuousLinearEquiv : E →L[ℝ] M)
def tenU (c M : ℝ) : Fin 8 ⊕ Fin 2 → V ℝ := Sum.elim (eightU c) (fun j => ![M, -M] j • tenAxis)
def tenA (c η l : ℝ) : Fin 8 ⊕ Fin 2 → V ℝ →L[ℝ] V ℝ :=
  Sum.elim (eightA c η) (fun _ => tenB c η l)
def tenKappa (c l : ℝ) : Fin 8 ⊕ Fin 2 → ℝ :=
  Sum.elim (fun _ => 2 * c) (fun _ => 5 * l - 4 * (2 * c))
def blockU (L : E ≃ₗᵢ[ℝ] WithLp 2 (V ℝ × Z)) (c : ℝ) (i : Fin 8) : E :=
  L.symm (toLp 2 (eightU c i, 0))
def blockA (L : E ≃ₗᵢ[ℝ] WithLp 2 (V ℝ × Z)) (c η : ℝ) (i : Fin 8) : E →L[ℝ] E :=
  conjOp L (blockOp (eightA c η i) (2 * c))
```

### `sharpness`

**Theorem 1(2) in every dimension at least three.** Main statement. For every finite-dimensional real inner product space E with dim E ≥ 3, every B > K = 5 + 4√2 and every cap c > 0 there are eight quadratic losses fᵢ(v) = ⟨uᵢ, v⟩ + ½⟨v, Aᵢv⟩ on E, i ∈ Fin 8, with the conjuncts of `sharpness_three`: each Aᵢ is self-adjoint and is the Hessian of fᵢ at every point; all fᵢ are m-strongly convex for one m > 0; every eigenvalue of each Aᵢ is positive and any two eigenvalues μ, ν of the same Aᵢ satisfy μ < Bν; the field of equation (1) with equal weights 1/8 and cap c has an attracting periodic orbit (`AttractingPeriodicOrbit`); and the mean loss (1/8)∑ᵢ fᵢ has a strict global minimizer x₀ at which the field of equation (1) vanishes. The witnesses are `blockU L c` and `blockA L c (etaFor B)` for an isometry L from `exists_model_isometry` (`sharpness_of_isometry`). Differences from the paper's sentence: items (i), (ii), (iv) and (v) of the section introduction.

```lean
theorem sharpness {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : 3 ≤ Module.finrank ℝ E) {B c : ℝ} (hB : K < B) (hc : 0 < c) :
    ∃ (u : Fin 8 → E) (A : Fin 8 → E →L[ℝ] E),
      (∀ i, IsSelfAdjoint (A i) ∧
        ∀ x, fderiv ℝ (_root_.gradient (quadraticLoss (u i) (A i))) x = A i) ∧
      (∃ m > 0, ∀ i, StrongConvexOn univ m (quadraticLoss (u i) (A i))) ∧
      (∀ i μ, Module.End.HasEigenvalue (A i : E →ₗ[ℝ] E) μ → 0 < μ) ∧
      (∀ i μ ν, Module.End.HasEigenvalue (A i : E →ₗ[ℝ] E) μ →
        Module.End.HasEigenvalue (A i : E →ₗ[ℝ] E) ν → μ < B * ν) ∧
      (∃ γ T, AttractingPeriodicOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T) ∧
      ∃ x₀, (∀ x, x ≠ x₀ → (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x₀ <
          (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x) ∧
        clippedFlow c (fun i => quadraticLoss (u i) (A i)) x₀ = 0
```

### `mean_isotropy`

**Theorem 1(3) in every dimension at least three, both sentences.** Main statement. For E, B and c as in `sharpness` there are eight losses (uᵢ, Aᵢ) with all the properties of `sharpness`, a unit vector e, and λ₀ such that for every λ > λ₀ (written `l`), with H̄ = (1/8)∑ᵢ Aᵢ and B_bal = 5λI − 4H̄ (`balanceOp`), there is M for which the ten losses f indexed by Fin 8 ⊕ Fin 2, namely the eight fᵢ and the two losses v ↦ ±M⟨e, v⟩ + ½⟨v, B_bal v⟩, satisfy the conjuncts of `mean_isotropy_three`: B_bal is self-adjoint; each of the ten losses has Hessian Aᵢ or B_bal at every point; all ten are m-strongly convex for one m > 0; every eigenvalue of B_bal is positive and any two satisfy μ < Bν; the mean Hessian (1/10)(∑ᵢ Aᵢ + 2B_bal) is λI; the field of equation (1) with equal weights 1/10 and cap c has an attracting periodic orbit; and the mean loss (1/10)∑ₖ fₖ has a strict global minimizer at which the field of equation (1) vanishes. The witnesses are `blockU L c`, `blockA L c (etaFor B)`, e = L⁻¹(e₃, 0), λ₀ = 4(BM₀ − 2c)/(5(B − 1)) and M = `tenThreshold c (etaFor B) l` (`mean_isotropy_of_isometry`). Differences from the paper's sentences: items (i) to (v) of the section introduction.

```lean
theorem mean_isotropy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : 3 ≤ Module.finrank ℝ E) {B c : ℝ} (hB : K < B) (hc : 0 < c) :
    ∃ (u : Fin 8 → E) (A : Fin 8 → E →L[ℝ] E) (e : E), ‖e‖ = 1 ∧
      (∀ i, IsSelfAdjoint (A i) ∧
        ∀ x, fderiv ℝ (_root_.gradient (quadraticLoss (u i) (A i))) x = A i) ∧
      (∃ m > 0, ∀ i, StrongConvexOn univ m (quadraticLoss (u i) (A i))) ∧
      (∀ i μ, Module.End.HasEigenvalue (A i : E →ₗ[ℝ] E) μ → 0 < μ) ∧
      (∀ i μ ν, Module.End.HasEigenvalue (A i : E →ₗ[ℝ] E) μ →
        Module.End.HasEigenvalue (A i : E →ₗ[ℝ] E) ν → μ < B * ν) ∧
      (∃ γ T, AttractingPeriodicOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T) ∧
      (∃ x₀, (∀ x, x ≠ x₀ → (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x₀ <
          (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x) ∧
        clippedFlow c (fun i => quadraticLoss (u i) (A i)) x₀ = 0) ∧
      ∃ l₀ : ℝ, ∀ l, l₀ < l → ∃ Bbal : E →L[ℝ] E,
        Bbal = balanceOp ((1 / 8 : ℝ) • ∑ i, A i) l ∧
        ∃ (M : ℝ) (f : Fin 8 ⊕ Fin 2 → E → ℝ),
          f = Sum.elim (fun i => quadraticLoss (u i) (A i))
            (fun j => quadraticLoss (![M, -M] j • e) Bbal) ∧
          IsSelfAdjoint Bbal ∧
          (∀ k x, fderiv ℝ (_root_.gradient (f k)) x = Sum.elim A (fun _ => Bbal) k) ∧
          (∃ m > 0, ∀ k, StrongConvexOn univ m (f k)) ∧
          (∀ μ, Module.End.HasEigenvalue (Bbal : E →ₗ[ℝ] E) μ → 0 < μ) ∧
          (∀ μ ν, Module.End.HasEigenvalue (Bbal : E →ₗ[ℝ] E) μ →
            Module.End.HasEigenvalue (Bbal : E →ₗ[ℝ] E) ν → μ < B * ν) ∧
          (1 / 10 : ℝ) • (∑ i, A i + (2 : ℝ) • Bbal) = l • ContinuousLinearMap.id ℝ E ∧
          (∃ γ T, AttractingPeriodicOrbit (clippedFlow c f) γ T) ∧
          ∃ x₀, (∀ x, x ≠ x₀ → (1 / 10 : ℝ) * ∑ k, f k x₀ < (1 / 10 : ℝ) * ∑ k, f k x) ∧
            clippedFlow c f x₀ = 0
```

### `sharpness_euclidean`

**Theorem 1(2) on ℝ^d for every d ≥ 3.** Main statement. `sharpness` for E = `EuclideanSpace ℝ (Fin d)` (dim E = d by `finrank_euclideanSpace_fin`). Differences from the paper's sentence: items (i), (ii), (iv) and (v) of the section introduction.

```lean
theorem sharpness_euclidean {d : ℕ} (hd : 3 ≤ d) {B c : ℝ} (hB : K < B) (hc : 0 < c) :
    ∃ (u : Fin 8 → EuclideanSpace ℝ (Fin d))
      (A : Fin 8 → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
      (∀ i, IsSelfAdjoint (A i) ∧
        ∀ x, fderiv ℝ (_root_.gradient (quadraticLoss (u i) (A i))) x = A i) ∧
      (∃ m > 0, ∀ i, StrongConvexOn univ m (quadraticLoss (u i) (A i))) ∧
      (∀ i μ, Module.End.HasEigenvalue
        (A i : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) μ → 0 < μ) ∧
      (∀ i μ ν, Module.End.HasEigenvalue
          (A i : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) μ →
        Module.End.HasEigenvalue
          (A i : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ν → μ < B * ν) ∧
      (∃ γ T, AttractingPeriodicOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T) ∧
      ∃ x₀, (∀ x, x ≠ x₀ → (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x₀ <
          (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x) ∧
        clippedFlow c (fun i => quadraticLoss (u i) (A i)) x₀ = 0
```

### `mean_isotropy_euclidean`

**Theorem 1(3) on ℝ^d for every d ≥ 3, both sentences.** Main statement. The conjuncts of `mean_isotropy` on E = `EuclideanSpace ℝ (Fin d)`, with the added pair v ↦ ±Mv₃ + ½⟨v, B_bal v⟩ of the paper: the linear terms are ±Me₃ with e₃ = `EuclideanSpace.single ⟨2, _⟩ 1`. The proof uses the isometry of `exists_euclidean_isometry`, which keeps the first three coordinates, in `sharpness_of_isometry` and `mean_isotropy_of_isometry`. Differences from the paper's sentences: items (i) to (v) of the section introduction, with (ii) reduced to the eight losses being existential.

```lean
theorem mean_isotropy_euclidean {d : ℕ} (hd : 3 ≤ d) {B c : ℝ} (hB : K < B) (hc : 0 < c) :
    ∃ (u : Fin 8 → EuclideanSpace ℝ (Fin d))
      (A : Fin 8 → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
      (∀ i, IsSelfAdjoint (A i) ∧
        ∀ x, fderiv ℝ (_root_.gradient (quadraticLoss (u i) (A i))) x = A i) ∧
      (∃ m > 0, ∀ i, StrongConvexOn univ m (quadraticLoss (u i) (A i))) ∧
      (∀ i μ, Module.End.HasEigenvalue
        (A i : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) μ → 0 < μ) ∧
      (∀ i μ ν, Module.End.HasEigenvalue
          (A i : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) μ →
        Module.End.HasEigenvalue
          (A i : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ν → μ < B * ν) ∧
      (∃ γ T, AttractingPeriodicOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T) ∧
      (∃ x₀, (∀ x, x ≠ x₀ → (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x₀ <
          (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x) ∧
        clippedFlow c (fun i => quadraticLoss (u i) (A i)) x₀ = 0) ∧
      ∃ l₀ : ℝ, ∀ l, l₀ < l →
        ∃ Bbal : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
        Bbal = balanceOp ((1 / 8 : ℝ) • ∑ i, A i) l ∧
        ∃ (M : ℝ) (f : Fin 8 ⊕ Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ),
          f = Sum.elim (fun i => quadraticLoss (u i) (A i))
            (fun j => quadraticLoss (![M, -M] j • EuclideanSpace.single ⟨2, by omega⟩ 1) Bbal) ∧
          IsSelfAdjoint Bbal ∧
          (∀ k x, fderiv ℝ (_root_.gradient (f k)) x = Sum.elim A (fun _ => Bbal) k) ∧
          (∃ m > 0, ∀ k, StrongConvexOn univ m (f k)) ∧
          (∀ μ, Module.End.HasEigenvalue
            (Bbal : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) μ → 0 < μ) ∧
          (∀ μ ν, Module.End.HasEigenvalue
              (Bbal : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) μ →
            Module.End.HasEigenvalue
              (Bbal : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ν →
            μ < B * ν) ∧
          (1 / 10 : ℝ) • (∑ i, A i + (2 : ℝ) • Bbal) =
            l • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) ∧
          (∃ γ T, AttractingPeriodicOrbit (clippedFlow c f) γ T) ∧
          ∃ x₀, (∀ x, x ≠ x₀ → (1 / 10 : ℝ) * ∑ k, f k x₀ < (1 / 10 : ℝ) * ∑ k, f k x) ∧
            clippedFlow c f x₀ = 0
```

### `block_attracting`

**Section 3.4, the identity block is attracting.** Let G be K-Lipschitz on the complete space X and let γ be an attracting periodic orbit of x′ = G(x) with period T. Let F be a field on X × Z with the 2-norm such that F(x, 0) = (G(x), 0), ‖F(w)₁ − G(w₁)‖ ≤ a‖w₂‖ (a ≥ 0), and F(w)₂ = −σ(w)w₂ with σ ≥ 0 everywhere and σ bounded below by a positive constant on every ball. Then t ↦ (γ(t), 0) is an attracting periodic orbit of w′ = F(w) with period T. The attraction radius is min{ρ, ζ} for the window constant ζ of `block_windows`.

```lean
theorem block_attracting [CompleteSpace X] {G : X → X} {K : ℝ≥0} (hG : LipschitzWith K G)
    {γ : ℝ → X} {T : ℝ} (horb : AttractingPeriodicOrbit G γ T)
    {F : WithLp 2 (X × Z) → WithLp 2 (X × Z)} {σ : WithLp 2 (X × Z) → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hF0 : ∀ x, F (toLp 2 (x, 0)) = toLp 2 (G x, 0))
    (hF1 : ∀ w, ‖(F w).fst - G w.fst‖ ≤ a * ‖w.snd‖) (hF2 : ∀ w, (F w).snd = -σ w • w.snd)
    (hσ0 : ∀ w, 0 ≤ σ w) (hσ : ∀ R, ∃ s₀ > 0, ∀ w, ‖w‖ ≤ R → s₀ ≤ σ w) :
    AttractingPeriodicOrbit F (fun t => toLp 2 (γ t, (0 : Z))) T
```

### `block_norm_le`

**Auxiliary.** On X × Z with the 2-norm, ‖w‖ ≤ ‖w₁‖ + ‖w₂‖.

```lean
theorem block_norm_le (w : WithLp 2 (X × Z)) : ‖w‖ ≤ ‖w.fst‖ + ‖w.snd‖
```

### `snd_decay`

**Section 3.4, decay of the added coordinates.** If F(w)₂ = −σ(w)w₂ and σ ≥ s₀ along a solution δ of w′ = F(w) on [t₀, t₁], then ‖δ(t₁)₂‖ ≤ ‖δ(t₀)₂‖ exp(−s₀(t₁ − t₀)).

```lean
theorem snd_decay {F : WithLp 2 (X × Z) → WithLp 2 (X × Z)} {σ : WithLp 2 (X × Z) → ℝ}
    (hF : ∀ w, (F w).snd = -σ w • w.snd) {δ : ℝ → WithLp 2 (X × Z)}
    (hδ : ∀ t, HasDerivAt δ (F (δ t)) t) {s₀ t₀ t₁ : ℝ} (h01 : t₀ ≤ t₁)
    (hs : ∀ t ∈ Icc t₀ t₁, s₀ ≤ σ (δ t)) :
    ‖(δ t₁).snd‖ ≤ ‖(δ t₀).snd‖ * Real.exp (-(s₀ * (t₁ - t₀)))
```

### `block_restart`

**Auxiliary, restart estimate.** Let G be K′-Lipschitz (K′ > 0), ‖F(w)₁ − G(w₁)‖ ≤ a‖w₂‖, F(w)₂ = −σ(w)w₂ with σ ≥ 0, and let every solution of x′ = G(x) starting within ρ of a point of γ stay within C₀ exp(−rt) of the orbit. If the first component of a solution δ of w′ = F(w) is within ρ of the orbit at time t₀, then at every t ≥ t₀ it is within C₀ exp(−r(t − t₀)) + a‖δ(t₀)₂‖/K′ · exp(K′(t − t₀)) of the orbit (comparison with the solution of x′ = G(x) through δ(t₀)₁ by Gronwall's inequality).

```lean
theorem block_restart [CompleteSpace X] {G : X → X} {K' : ℝ} (hK' : 0 < K')
    (hG : LipschitzWith (Real.toNNReal K') G)
    {F : WithLp 2 (X × Z) → WithLp 2 (X × Z)} {σ : WithLp 2 (X × Z) → ℝ} {a : ℝ}
    (hF1 : ∀ w, ‖(F w).fst - G w.fst‖ ≤ a * ‖w.snd‖) (hF2 : ∀ w, (F w).snd = -σ w • w.snd)
    (hσ0 : ∀ w, 0 ≤ σ w) (ha : 0 ≤ a) {γ : ℝ → X} {ρ C₀ r : ℝ}
    (hatt : ∀ δ : ℝ → X, (∀ t, HasDerivAt δ (G (δ t)) t) → (∃ s, ‖δ 0 - γ s‖ ≤ ρ) →
      ∀ t, 0 ≤ t → ∃ s, ‖δ t - γ s‖ ≤ C₀ * Real.exp (-(r * t)))
    {δ : ℝ → WithLp 2 (X × Z)} (hδ : ∀ t, HasDerivAt δ (F (δ t)) t) {t₀ t : ℝ}
    (h0 : ∃ s, ‖(δ t₀).fst - γ s‖ ≤ ρ) (ht : t₀ ≤ t) :
    ∃ s, ‖(δ t).fst - γ s‖ ≤ C₀ * Real.exp (-(r * (t - t₀))) +
      a * ‖(δ t₀).snd‖ / K' * Real.exp (K' * (t - t₀))
```

### `block_windows`

**Auxiliary, windows.** Under the hypotheses of `block_restart`, if C₀ exp(−rt₁) + aζ/K′ · exp(K′t₁) ≤ ρ, ‖δ(0)₂‖ ≤ ζ and δ(0)₁ is within ρ of the orbit, then δ(kt₁)₁ is within ρ of the orbit for every k ∈ ℕ.

```lean
theorem block_windows [CompleteSpace X] {G : X → X} {K' : ℝ} (hK' : 0 < K')
    (hG : LipschitzWith (Real.toNNReal K') G)
    {F : WithLp 2 (X × Z) → WithLp 2 (X × Z)} {σ : WithLp 2 (X × Z) → ℝ} {a : ℝ}
    (hF1 : ∀ w, ‖(F w).fst - G w.fst‖ ≤ a * ‖w.snd‖) (hF2 : ∀ w, (F w).snd = -σ w • w.snd)
    (hσ0 : ∀ w, 0 ≤ σ w) (ha : 0 ≤ a) {γ : ℝ → X} {ρ C₀ r : ℝ}
    (hatt : ∀ δ : ℝ → X, (∀ t, HasDerivAt δ (G (δ t)) t) → (∃ s, ‖δ 0 - γ s‖ ≤ ρ) →
      ∀ t, 0 ≤ t → ∃ s, ‖δ t - γ s‖ ≤ C₀ * Real.exp (-(r * t)))
    {δ : ℝ → WithLp 2 (X × Z)} (hδ : ∀ t, HasDerivAt δ (F (δ t)) t) {t₁ ζ : ℝ} (ht₁ : 0 ≤ t₁)
    (hwin : C₀ * Real.exp (-(r * t₁)) + a * ζ / K' * Real.exp (K' * t₁) ≤ ρ)
    (hz0 : ‖(δ 0).snd‖ ≤ ζ) (hx0 : ∃ s, ‖(δ 0).fst - γ s‖ ≤ ρ) (k : ℕ) :
    ∃ s, ‖(δ (k * t₁)).fst - γ s‖ ≤ ρ
```

### `clippedFlow_norm_sub`

**Auxiliary.** The field of equation (1) is 1-Lipschitz in the gradients: ‖G(w) − G(w′)‖ ≤ ∑ᵢ (1/card ι)‖∇fᵢ(w) − ∇fᵢ(w′)‖ (`clip_lipschitz`).

```lean
theorem clippedFlow_norm_sub {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c) (f : ι → E → ℝ)
    (w w' : E) :
    ‖clippedFlow c f w - clippedFlow c f w'‖ ≤ ∑ i, 1 / (Fintype.card ι : ℝ) *
      ‖_root_.gradient (f i) w - _root_.gradient (f i) w'‖
```

### `quadratic_flow_lipschitz`

**Auxiliary, global Lipschitz bound.** For self-adjoint Hessians the field of equation (1) of the quadratic losses ⟨uᵢ, v⟩ + ½⟨v, Aᵢv⟩ is globally Lipschitz with constant ∑ᵢ‖Aᵢ‖.

```lean
theorem quadratic_flow_lipschitz {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c) {u : ι → E}
    {A : ι → E →L[ℝ] E} (hA : ∀ i, IsSelfAdjoint (A i)) :
    LipschitzWith (Real.toNNReal (∑ i, ‖A i‖))
      (clippedFlow c fun i => quadraticLoss (u i) (A i))
```

### `blockOp_apply`

**Section 3.4, the identity block.** A ⊕ κI acts as (x, z) ↦ (Ax, κz).

```lean
theorem blockOp_apply (A : X →L[ℝ] X) (κ : ℝ) (w : WithLp 2 (X × Z)) :
    blockOp A κ w = toLp 2 (A w.fst, κ • w.snd)
```

### `withLp_prod_ext`

**Auxiliary.** Two points of X × Z with equal components are equal.

```lean
theorem withLp_prod_ext {v w : WithLp 2 (X × Z)} (h1 : v.fst = w.fst) (h2 : v.snd = w.snd) :
    v = w
```

### `blockOp_selfAdjoint`

**Section 3.4.** A ⊕ κI is self-adjoint when A is.

```lean
theorem blockOp_selfAdjoint {A : X →L[ℝ] X} (hA : IsSelfAdjoint A) (κ : ℝ) :
    IsSelfAdjoint (blockOp (Z := Z) A κ)
```

### `blockOp_inner_lower`

**Section 3.4, strong convexity of the extended losses.** If m‖x‖² ≤ ⟨x, Ax⟩ for all x and m ≤ κ, then m‖w‖² ≤ ⟨w, (A ⊕ κI)w⟩ for all w.

```lean
theorem blockOp_inner_lower {A : X →L[ℝ] X} {m κ : ℝ} (hA : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪x, A x⟫)
    (hκ : m ≤ κ) (w : WithLp 2 (X × Z)) : m * ‖w‖ ^ 2 ≤ ⟪w, blockOp A κ w⟫
```

### `blockOp_eigenvalue`

**Section 3.4, the added eigenvalue.** Every eigenvalue of A ⊕ κI is an eigenvalue of A or equals κ.

```lean
theorem blockOp_eigenvalue {A : X →L[ℝ] X} {κ μ : ℝ}
    (h : Module.End.HasEigenvalue (blockOp (Z := Z) A κ :
      WithLp 2 (X × Z) →ₗ[ℝ] WithLp 2 (X × Z)) μ) :
    Module.End.HasEigenvalue (A : X →ₗ[ℝ] X) μ ∨ μ = κ
```

### `blockLoss_gradient`

**Section 3.4, zero linear coefficients.** The extended loss `quadraticLoss (u, 0) (A ⊕ κI)`, that is (x, z) ↦ ⟨u, x⟩ + ½⟨x, Ax⟩ + ½κ‖z‖², has gradient (u + Ax, κz).

```lean
theorem blockLoss_gradient {A : X →L[ℝ] X} (hA : IsSelfAdjoint A) (u : X) (κ : ℝ)
    (w : WithLp 2 (X × Z)) :
    _root_.gradient (quadraticLoss (toLp 2 (u, (0 : Z))) (blockOp A κ)) w =
      toLp 2 (u + A w.fst, κ • w.snd)
```

### `clip_block`

**Auxiliary.** C_c(g, 0) = (C_c(g), 0).

```lean
theorem clip_block (c : ℝ) (g : X) : clip c (toLp 2 (g, (0 : Z))) = toLp 2 (clip c g, 0)
```

### `model_flow_apply`

**Section 3.4.** The field of equation (1) for the extended losses is −∑ᵢ (1/card ι) tᵢgᵢ with gᵢ = (uᵢ + Aᵢx, κᵢz) and tᵢ = c/max{c, ‖gᵢ‖}.

```lean
theorem model_flow_apply {ι : Type*} [Fintype ι] (c : ℝ) {u : ι → X} {A : ι → X →L[ℝ] X}
    (hA : ∀ i, IsSelfAdjoint (A i)) (κ : ι → ℝ) (w : WithLp 2 (X × Z)) :
    clippedFlow c (fun i => quadraticLoss (toLp 2 (u i, (0 : Z))) (blockOp (A i) (κ i))) w =
      -∑ i, (1 / (Fintype.card ι : ℝ)) •
        ((c / max c ‖toLp 2 (u i + A i w.fst, κ i • w.snd)‖) •
          toLp 2 (u i + A i w.fst, κ i • w.snd))
```

### `model_flow_fst`

**Section 3.4.** First component of the extended field: −∑ᵢ (1/card ι) tᵢ(uᵢ + Aᵢx).

```lean
theorem model_flow_fst {ι : Type*} [Fintype ι] (c : ℝ) {u : ι → X} {A : ι → X →L[ℝ] X}
    (hA : ∀ i, IsSelfAdjoint (A i)) (κ : ι → ℝ) (w : WithLp 2 (X × Z)) :
    (clippedFlow c (fun i => quadraticLoss (toLp 2 (u i, (0 : Z))) (blockOp (A i) (κ i))) w).fst =
      -∑ i, (1 / (Fintype.card ι : ℝ)) •
        ((c / max c ‖toLp 2 (u i + A i w.fst, κ i • w.snd)‖) • (u i + A i w.fst))
```

### `model_flow_snd`

**Section 3.4, the equation of the added coordinates.** Second component of the extended field: −σ(w)z with σ(w) = ∑ᵢ (1/card ι)(c/max{c, ‖gᵢ‖})κᵢ, at every point. This is the form in which the paper's variational equation ż = −(∑_U ‖g_U‖⁻¹/8)z enters (item (i) of the section introduction).

```lean
theorem model_flow_snd {ι : Type*} [Fintype ι] (c : ℝ) {u : ι → X} {A : ι → X →L[ℝ] X}
    (hA : ∀ i, IsSelfAdjoint (A i)) (κ : ι → ℝ) (w : WithLp 2 (X × Z)) :
    (clippedFlow c (fun i => quadraticLoss (toLp 2 (u i, (0 : Z))) (blockOp (A i) (κ i))) w).snd =
      -(∑ i, 1 / (Fintype.card ι : ℝ) *
        (c / max c ‖toLp 2 (u i + A i w.fst, κ i • w.snd)‖ * κ i)) • w.snd
```

### `model_flow_zero`

**Section 3.4, "the original three-dimensional subspace is invariant".** On X × {0} the extended field is the original field: G̃(x, 0) = (G(x), 0).

```lean
theorem model_flow_zero {ι : Type*} [Fintype ι] (c : ℝ) {u : ι → X} {A : ι → X →L[ℝ] X}
    (hA : ∀ i, IsSelfAdjoint (A i)) (κ : ι → ℝ) (x : X) :
    clippedFlow c (fun i => quadraticLoss (toLp 2 (u i, (0 : Z))) (blockOp (A i) (κ i)))
      (toLp 2 (x, 0)) = toLp 2 (clippedFlow c (fun i => quadraticLoss (u i) (A i)) x, 0)
```

### `model_flow_fst_sub`

**Section 3.4, in place of "the mixed blocks vanish there".** Everywhere, the first component of the extended field differs from the original field at w₁ by at most (∑ᵢ|κᵢ|)‖z‖.

```lean
theorem model_flow_fst_sub {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c) {u : ι → X}
    {A : ι → X →L[ℝ] X} (hA : ∀ i, IsSelfAdjoint (A i)) (κ : ι → ℝ) (w : WithLp 2 (X × Z)) :
    ‖(clippedFlow c (fun i => quadraticLoss (toLp 2 (u i, (0 : Z))) (blockOp (A i) (κ i))) w).fst -
      clippedFlow c (fun i => quadraticLoss (u i) (A i)) w.fst‖ ≤ (∑ i, |κ i|) * ‖w.snd‖
```

### `model_rate_lower`

**Section 3.4.** If all κᵢ > 0, the rate σ of `model_flow_snd` is bounded below by a positive constant on every ball (the gradients are bounded there).

```lean
theorem model_rate_lower {ι : Type*} [Fintype ι] [Nonempty ι] {c : ℝ} (hc : 0 < c)
    (u : ι → X) (A : ι → X →L[ℝ] X) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) (R : ℝ) :
    ∃ s₀ > 0, ∀ w : WithLp 2 (X × Z), ‖w‖ ≤ R → s₀ ≤ ∑ i, 1 / (Fintype.card ι : ℝ) *
      (c / max c ‖toLp 2 (u i + A i w.fst, κ i • w.snd)‖ * κ i)
```

### `model_attracting`

**Section 3.4, the extended orbit.** If the field of equation (1) for the quadratic losses ⟨uᵢ, x⟩ + ½⟨x, Aᵢx⟩ on X (self-adjoint Aᵢ) has an attracting periodic orbit γ with period T, then for any κᵢ > 0 the field of equation (1) for the extended losses on X × Z has the attracting periodic orbit t ↦ (γ(t), 0) with the same period (`block_attracting`).

```lean
theorem model_attracting {ι : Type*} [Fintype ι] [Nonempty ι] {c : ℝ} (hc : 0 < c)
    {u : ι → X} {A : ι → X →L[ℝ] X} (hA : ∀ i, IsSelfAdjoint (A i)) {κ : ι → ℝ}
    (hκ : ∀ i, 0 < κ i) {γ : ℝ → X} {T : ℝ}
    (horb : AttractingPeriodicOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T) :
    AttractingPeriodicOrbit
      (clippedFlow c fun i => quadraticLoss (toLp 2 (u i, (0 : Z))) (blockOp (A i) (κ i)))
      (fun t => toLp 2 (γ t, (0 : Z))) T
```

### `blockOp_mean`

**Section 3.4.** (1/8)∑ᵢ (Aᵢ ⊕ κI) = ((1/8)∑ᵢ Aᵢ) ⊕ κI.

```lean
theorem blockOp_mean (A : Fin 8 → X →L[ℝ] X) (κ : ℝ) :
    (1 / 8 : ℝ) • ∑ i, blockOp (Z := Z) (A i) κ = blockOp ((1 / 8 : ℝ) • ∑ i, A i) κ
```

### `blockOp_balance`

**Section 3.4, B_bal in the desired dimension.** 5λI − 4(H ⊕ κI) = (5λI − 4H) ⊕ (5λ − 4κ)I.

```lean
theorem blockOp_balance (H : X →L[ℝ] X) (κ l : ℝ) :
    balanceOp (blockOp (Z := Z) H κ) l = blockOp (balanceOp H l) (5 * l - 4 * κ)
```

### `conjOp_apply`

**Auxiliary.** L⁻¹AL acts as v ↦ L⁻¹(A(Lv)).

```lean
theorem conjOp_apply (L : E ≃ₗᵢ[ℝ] M) (A : M →L[ℝ] M) (v : E) :
    conjOp L A v = L.symm (A (L v))
```

### `quadraticLoss_conj`

**Auxiliary.** The loss with linear term L⁻¹u and Hessian L⁻¹AL at v is the loss with (u, A) at Lv.

```lean
theorem quadraticLoss_conj (L : E ≃ₗᵢ[ℝ] M) (u : M) (A : M →L[ℝ] M) (v : E) :
    quadraticLoss (L.symm u) (conjOp L A) v = quadraticLoss u A (L v)
```

### `conjOp_inner`

**Auxiliary.** ⟨v, L⁻¹ALv⟩ = ⟨Lv, A(Lv)⟩.

```lean
theorem conjOp_inner (L : E ≃ₗᵢ[ℝ] M) (A : M →L[ℝ] M) (v : E) :
    ⟪v, conjOp L A v⟫ = ⟪L v, A (L v)⟫
```

### `conjOp_selfAdjoint`

**Auxiliary.** L⁻¹AL is self-adjoint when A is.

```lean
theorem conjOp_selfAdjoint [CompleteSpace E] [CompleteSpace M] (L : E ≃ₗᵢ[ℝ] M)
    {A : M →L[ℝ] M} (hA : IsSelfAdjoint A) : IsSelfAdjoint (conjOp L A)
```

### `conjOp_eigenvalue`

**Auxiliary.** Every eigenvalue of L⁻¹AL is an eigenvalue of A.

```lean
theorem conjOp_eigenvalue (L : E ≃ₗᵢ[ℝ] M) {A : M →L[ℝ] M} {μ : ℝ}
    (h : Module.End.HasEigenvalue (conjOp L A : E →ₗ[ℝ] E) μ) :
    Module.End.HasEigenvalue (A : M →ₗ[ℝ] M) μ
```

### `clip_isometry`

**Auxiliary.** Clipping commutes with linear isometries.

```lean
theorem clip_isometry (L : M ≃ₗᵢ[ℝ] E) (c : ℝ) (g : M) : clip c (L g) = L (clip c g)
```

### `clippedFlow_conj`

**Auxiliary.** The field of equation (1) for the pulled-back quadratic losses is L⁻¹ ∘ G ∘ L.

```lean
theorem clippedFlow_conj [CompleteSpace E] [CompleteSpace M] (L : E ≃ₗᵢ[ℝ] M) {ι : Type*}
    [Fintype ι] (c : ℝ) {u : ι → M} {A : ι → M →L[ℝ] M} (hA : ∀ i, IsSelfAdjoint (A i))
    (v : E) :
    clippedFlow c (fun i => quadraticLoss (L.symm (u i)) (conjOp L (A i))) v =
      L.symm (clippedFlow c (fun i => quadraticLoss (u i) (A i)) (L v))
```

### `attracting_conj`

**Auxiliary.** An attracting periodic orbit γ of F gives the attracting periodic orbit L⁻¹ ∘ γ of L⁻¹ ∘ F ∘ L, with the same period and constants.

```lean
theorem attracting_conj (L : E ≃ₗᵢ[ℝ] M) {F : M → M} {γ : ℝ → M} {T : ℝ}
    (h : AttractingPeriodicOrbit F γ T) :
    AttractingPeriodicOrbit (fun v => L.symm (F (L v))) (fun t => L.symm (γ t)) T
```

### `conjOp_balance`

**Auxiliary.** Balancing commutes with conjugation: 5λI − 4(1/8)∑ᵢ L⁻¹AᵢL = L⁻¹(5λI − 4(1/8)∑ᵢ Aᵢ)L.

```lean
theorem conjOp_balance (L : E ≃ₗᵢ[ℝ] M) {ι : Type*} [Fintype ι] (A : ι → M →L[ℝ] M) (l : ℝ) :
    balanceOp ((1 / 8 : ℝ) • ∑ i, conjOp L (A i)) l =
      conjOp L (balanceOp ((1 / 8 : ℝ) • ∑ i, A i) l)
```

### `exists_model_isometry`

**Auxiliary.** A finite-dimensional real inner product space of dimension at least three is isometric to ℝ³ × ℝ^(dim − 3) with the 2-norm (orthonormal bases and `OrthonormalBasis.prod`).

```lean
theorem exists_model_isometry [FiniteDimensional ℝ E] (h : 3 ≤ Module.finrank ℝ E) :
    Nonempty (E ≃ₗᵢ[ℝ] WithLp 2 (V ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 3))))
```

### `conj_pack`

**Auxiliary, transport of the conjuncts.** Let L : E → M be a linear isometry onto. If the Hessians Ãᵢ on M are self-adjoint with m‖w‖² ≤ ⟨w, Ãᵢw⟩ for one m > 0, the linear terms ũᵢ sum to zero, 0 is an equilibrium of the field of equation (1) and this field has an attracting periodic orbit, then the losses v ↦ ⟨L⁻¹ũᵢ, v⟩ + ½⟨v, L⁻¹ÃᵢLv⟩ on E have the self-adjoint Hessians L⁻¹ÃᵢL, are m-strongly convex, have an attracting periodic orbit for the field of equation (1), and for every weight w > 0 the mean w∑ᵢ fᵢ has the strict global minimizer 0, an equilibrium.

```lean
theorem conj_pack (L : E ≃ₗᵢ[ℝ] M) {ι : Type*} [Fintype ι] [Nonempty ι] {c m w : ℝ}
    {u : ι → M} {A : ι → M →L[ℝ] M} (hA : ∀ i, IsSelfAdjoint (A i)) (hm : 0 < m)
    (hlow : ∀ i v, m * ‖v‖ ^ 2 ≤ ⟪v, A i v⟫) (hu : ∑ i, u i = 0) (hw : 0 < w)
    (h0 : clippedFlow c (fun i => quadraticLoss (u i) (A i)) 0 = 0)
    (horb : ∃ γ T, AttractingPeriodicOrbit
      (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T) :
    (∀ i, IsSelfAdjoint (conjOp L (A i)) ∧ ∀ x, fderiv ℝ (_root_.gradient
      (quadraticLoss (L.symm (u i)) (conjOp L (A i)))) x = conjOp L (A i)) ∧
    (∃ m > 0, ∀ i, StrongConvexOn univ m (quadraticLoss (L.symm (u i)) (conjOp L (A i)))) ∧
    (∃ γ T, AttractingPeriodicOrbit
      (clippedFlow c fun i => quadraticLoss (L.symm (u i)) (conjOp L (A i))) γ T) ∧
    ∃ x₀, (∀ x, x ≠ x₀ → w * ∑ i, quadraticLoss (L.symm (u i)) (conjOp L (A i)) x₀ <
        w * ∑ i, quadraticLoss (L.symm (u i)) (conjOp L (A i)) x) ∧
      clippedFlow c (fun i => quadraticLoss (L.symm (u i)) (conjOp L (A i))) x₀ = 0
```

### `ratio_of_range`

**Auxiliary.** If two eigenvalues μ, ν lie in [lo, hi] with 0 < lo and hi < B·lo, then μ > 0 and μ < Bν.

```lean
theorem ratio_of_range {lo hi B μ ν : ℝ} (hlo : 0 < lo) (hr : hi < B * lo)
    (hμ : lo ≤ μ ∧ μ ≤ hi) (hν : lo ≤ ν ∧ ν ≤ hi) : 0 < μ ∧ μ < B * ν
```

### `eig_one`

**Section 3.4, "the added eigenvalue 1 lies between the extreme eigenvalues of Hη".** λ_min(Hη) ≤ 1 ≤ λ_max(Hη) for η > 0.

```lean
theorem eig_one {η : ℝ} (hη : 0 < η) : botEig η ≤ 1 ∧ 1 ≤ topEig η
```

### `sum_block`

**Auxiliary.** ∑ₖ (uₖ, 0) = (∑ₖ uₖ, 0).

```lean
theorem sum_block {ι : Type*} [Fintype ι] (u : ι → V ℝ) :
    ∑ k, toLp 2 (u k, (0 : Z)) = toLp 2 (∑ k, u k, (0 : Z))
```

### `eight_block_eig`

**Section 3.4, "the individual condition numbers are unchanged".** Every eigenvalue μ of the extended Hessian Aᵢ ⊕ 2cI of the eight losses satisfies 2cλ_min(Hη) ≤ μ ≤ 2cλ_max(Hη).

```lean
theorem eight_block_eig {c η μ : ℝ} (hc : 0 < c) (hη : 0 < η) (hcap : η ≤ cap) (i : Fin 8)
    (h : Module.End.HasEigenvalue (blockOp (Z := Z) (eightA c η i) (2 * c) :
      WithLp 2 (V ℝ × Z) →ₗ[ℝ] WithLp 2 (V ℝ × Z)) μ) :
    2 * c * botEig η ≤ μ ∧ μ ≤ 2 * c * topEig η
```

### `eight_block`

**Theorem 1(2), the model in dimension above three.** The eight extended losses (x, z) ↦ ⟨uᵢ, x⟩ + ½⟨x, Aᵢx⟩ + c‖z‖² on ℝ³ × Z (Hessian Aᵢ ⊕ 2cI, linear term (uᵢ, 0)): the Hessians are self-adjoint with lower bound 2cλ_min(Hη), the linear terms sum to zero, 0 is an equilibrium of equation (1), and the orbit of `eight_orbit` times {0} is an attracting periodic orbit.

```lean
theorem eight_block {c η : ℝ} (hc : 0 < c) (hη : 0 < η) (hcap : η ≤ cap) :
    (∀ i, IsSelfAdjoint (blockOp (Z := Z) (eightA c η i) (2 * c))) ∧
    (∀ i w, 2 * c * botEig η * ‖w‖ ^ 2 ≤ ⟪w, blockOp (Z := Z) (eightA c η i) (2 * c) w⟫) ∧
    ∑ i, toLp 2 (eightU c i, (0 : Z)) = 0 ∧
    clippedFlow c (fun i => quadraticLoss (toLp 2 (eightU c i, (0 : Z)))
      (blockOp (eightA c η i) (2 * c))) 0 = 0 ∧
    ∃ γ T, AttractingPeriodicOrbit (clippedFlow c fun i =>
      quadraticLoss (toLp 2 (eightU c i, (0 : Z))) (blockOp (eightA c η i) (2 * c))) γ T
```

### `tenU_tenA`

**Auxiliary.** The ten losses on ℝ³ written with `tenU` and `tenA` are the ten losses of `mean_isotropy_three`.

```lean
theorem tenU_tenA (c η l M : ℝ) :
    (fun k => quadraticLoss (tenU c M k) (tenA c η l k)) =
      Sum.elim (fun i => quadraticLoss (eightU c i) (eightA c η i))
        (fun j => quadraticLoss (![M, -M] j • EuclideanSpace.single 2 1) (tenB c η l))
```

### `two_c_le`

**Section 3.4, the smallest eigenvalue of H̄ above dimension three.** For c > 0 and 0 < η ≤ 10⁻¹⁰, 2c ≤ c(a² − η²) ≤ 2c(a² + 3): the identity coefficient 2c lies below the eigenvalues m₀ = c(a² − η²) and M₀ = 2c(a² + 3) of the mean Hessian on ℝ³.

```lean
theorem two_c_le {c η : ℝ} (hc : 0 < c) (hη : 0 < η) (hcap : η ≤ cap) :
    2 * c ≤ c * (a ^ 2 - η ^ 2) ∧ c * (a ^ 2 - η ^ 2) ≤ 2 * c * (a ^ 2 + 3)
```

### `ten_block_eig`

**Section 3.4, condition (balance) above dimension three.** Every eigenvalue μ of B_bal ⊕ (5λ − 8c)I satisfies 5λ − 4M₀ ≤ μ ≤ 5λ − 4(2c), where M₀ = 2c(a² + 3).

```lean
theorem ten_block_eig {c η l μ : ℝ} (hc : 0 < c) (hη : 0 < η) (hcap : η ≤ cap)
    (h : Module.End.HasEigenvalue (blockOp (Z := Z) (tenB c η l) (5 * l - 4 * (2 * c)) :
      WithLp 2 (V ℝ × Z) →ₗ[ℝ] WithLp 2 (V ℝ × Z)) μ) :
    5 * l - 4 * (2 * c * (a ^ 2 + 3)) ≤ μ ∧ μ ≤ 5 * l - 4 * (2 * c)
```

### `ten_block`

**Theorem 1(3), the model in dimension above three.** The ten extended losses on ℝ³ × Z with Hessians Aᵢ ⊕ 2cI and B_bal ⊕ (5λ − 8c)I and linear terms (uᵢ, 0) and (±Me₃, 0). For B > 1, λ > 4(BM₀ − 2c)/(5(B − 1)) and M ≥ `tenThreshold c η l`: the Hessians are self-adjoint with the common positive lower bound min{2cλ_min(Hη), 5λ − 4M₀}, the linear terms sum to zero, 0 is an equilibrium of equation (1), and the orbit of `ten_orbit` times {0} is an attracting periodic orbit.

```lean
theorem ten_block {B c η l M : ℝ} (hc : 0 < c) (hη : 0 < η) (hcap : η ≤ cap) (hB : 1 < B)
    (hl : 4 * (B * (2 * c * (a ^ 2 + 3)) - 2 * c) / (5 * (B - 1)) < l)
    (hM : tenThreshold c η l ≤ M) :
    (∀ k, IsSelfAdjoint (blockOp (Z := Z) (tenA c η l k) (tenKappa c l k))) ∧
    0 < min (2 * c * botEig η) (5 * l - 4 * (2 * c * (a ^ 2 + 3))) ∧
    (∀ k w, min (2 * c * botEig η) (5 * l - 4 * (2 * c * (a ^ 2 + 3))) * ‖w‖ ^ 2 ≤
      ⟪w, blockOp (Z := Z) (tenA c η l k) (tenKappa c l k) w⟫) ∧
    ∑ k, toLp 2 (tenU c M k, (0 : Z)) = 0 ∧
    clippedFlow c (fun k => quadraticLoss (toLp 2 (tenU c M k, (0 : Z)))
      (blockOp (tenA c η l k) (tenKappa c l k))) 0 = 0 ∧
    ∃ γ T, AttractingPeriodicOrbit (clippedFlow c fun k =>
      quadraticLoss (toLp 2 (tenU c M k, (0 : Z))) (blockOp (tenA c η l k) (tenKappa c l k)))
      γ T
```

### `sharpness_of_isometry`

**Theorem 1(2) on E, with the witnesses.** The conjuncts of `sharpness` for uᵢ = `blockU L c i` and Aᵢ = `blockA L c (etaFor B) i`, for any linear isometry L of E onto ℝ³ × Z. Strong convexity holds with m = 2cλ_min(Hη).

```lean
theorem sharpness_of_isometry (L : E ≃ₗᵢ[ℝ] WithLp 2 (V ℝ × Z)) {B c : ℝ} (hB : K < B)
    (hc : 0 < c) :
    (∀ i, IsSelfAdjoint (blockA L c (etaFor B) i) ∧ ∀ x, fderiv ℝ (_root_.gradient
      (quadraticLoss (blockU L c i) (blockA L c (etaFor B) i))) x = blockA L c (etaFor B) i) ∧
    (∃ m > 0, ∀ i, StrongConvexOn univ m
      (quadraticLoss (blockU L c i) (blockA L c (etaFor B) i))) ∧
    (∀ i μ, Module.End.HasEigenvalue (blockA L c (etaFor B) i : E →ₗ[ℝ] E) μ → 0 < μ) ∧
    (∀ i μ ν, Module.End.HasEigenvalue (blockA L c (etaFor B) i : E →ₗ[ℝ] E) μ →
      Module.End.HasEigenvalue (blockA L c (etaFor B) i : E →ₗ[ℝ] E) ν → μ < B * ν) ∧
    (∃ γ T, AttractingPeriodicOrbit
      (clippedFlow c fun i => quadraticLoss (blockU L c i) (blockA L c (etaFor B) i)) γ T) ∧
    ∃ x₀, (∀ x, x ≠ x₀ →
        (1 / 8 : ℝ) * ∑ i, quadraticLoss (blockU L c i) (blockA L c (etaFor B) i) x₀ <
        (1 / 8 : ℝ) * ∑ i, quadraticLoss (blockU L c i) (blockA L c (etaFor B) i) x) ∧
      clippedFlow c (fun i => quadraticLoss (blockU L c i) (blockA L c (etaFor B) i)) x₀ = 0
```

### `mean_isotropy_of_isometry`

**Theorem 1(3) on E, with the witnesses.** The ten-loss conjuncts of `mean_isotropy` for the losses of `sharpness_of_isometry` and the unit vector e = L⁻¹(e₃, 0), with λ₀ = 4(BM₀ − 2c)/(5(B − 1)), M₀ = 2c(a² + 3), and M = `tenThreshold c (etaFor B) l`. Strong convexity of the ten losses holds with m = min{2cλ_min(Hη), 5λ − 4M₀}.

```lean
theorem mean_isotropy_of_isometry (L : E ≃ₗᵢ[ℝ] WithLp 2 (V ℝ × Z)) {B c : ℝ} (hB : K < B)
    (hc : 0 < c) :
    ∃ l₀ : ℝ, ∀ l, l₀ < l → ∃ Bbal : E →L[ℝ] E,
      Bbal = balanceOp ((1 / 8 : ℝ) • ∑ i, blockA L c (etaFor B) i) l ∧
      ∃ (M : ℝ) (f : Fin 8 ⊕ Fin 2 → E → ℝ),
        f = Sum.elim (fun i => quadraticLoss (blockU L c i) (blockA L c (etaFor B) i))
          (fun j => quadraticLoss (![M, -M] j • L.symm (toLp 2 (tenAxis, 0))) Bbal) ∧
        IsSelfAdjoint Bbal ∧
        (∀ k x, fderiv ℝ (_root_.gradient (f k)) x =
          Sum.elim (blockA L c (etaFor B)) (fun _ => Bbal) k) ∧
        (∃ m > 0, ∀ k, StrongConvexOn univ m (f k)) ∧
        (∀ μ, Module.End.HasEigenvalue (Bbal : E →ₗ[ℝ] E) μ → 0 < μ) ∧
        (∀ μ ν, Module.End.HasEigenvalue (Bbal : E →ₗ[ℝ] E) μ →
          Module.End.HasEigenvalue (Bbal : E →ₗ[ℝ] E) ν → μ < B * ν) ∧
        (1 / 10 : ℝ) • (∑ i, blockA L c (etaFor B) i + (2 : ℝ) • Bbal) =
          l • ContinuousLinearMap.id ℝ E ∧
        (∃ γ T, AttractingPeriodicOrbit (clippedFlow c f) γ T) ∧
        ∃ x₀, (∀ x, x ≠ x₀ → (1 / 10 : ℝ) * ∑ k, f k x₀ < (1 / 10 : ℝ) * ∑ k, f k x) ∧
          clippedFlow c f x₀ = 0
```

### `exists_euclidean_isometry`

**Auxiliary.** For d ≥ 3, ℝ^d is isometric to ℝ³ × ℝ^(d − 3) by the isometry that keeps the first three coordinates; it sends the third unit vector of ℝ^d to (e₃, 0).

```lean
theorem exists_euclidean_isometry {d : ℕ} (hd : 3 ≤ d) :
    ∃ L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] WithLp 2 (V ℝ × EuclideanSpace ℝ (Fin (d - 3))),
      L.symm (toLp 2 (tenAxis, 0)) = EuclideanSpace.single ⟨2, by omega⟩ 1
```

## Derivative of the time-T map near an orbit

[Clipping.ODELocal](Clipping/ODELocal.lean)

This module contains no clipping. It treats a globally Lipschitz vector field F on a finite-dimensional real normed space that is C¹ only near an orbit segment Φ t x₀, 0 ≤ t ≤ T, of its global flow Φ. A global flow of F is a map Φ : ℝ → X → X with Φ 0 x = x such that t ↦ Φ t x solves x′ = F(x) on all of ℝ for every x. The module proves that Φ is Fréchet differentiable at (T, x₀) jointly in time and initial point, with derivative (s, w) ↦ s·F(Φ T x₀) + D w, that D is the derivative of the time-T map Φ T at x₀, and that D is computed by the variational equation y′ = DF(Φ t x₀) y along the segment: D(y(0)) = y(T) for every solution y. It also proves D(F(x₀)) = F(Φ T x₀). The field is first assumed to agree, on an open set containing the segment, with a field G that is C¹ and Lipschitz on the whole space; the flows of F and G then agree near the segment and the theorems on flows of C¹ fields apply to G. A field that is C¹ on a ball containing the segment has such a G, obtained with a smooth cutoff. The binders below belong to the three consecutive sections of the module (group law, fields that agree with a C¹ field, fields that are C¹ on a ball); each header uses only the binders of its own section. No statement is conditional.

```lean
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
```

### `lipschitz_flow_add`

**Auxiliary, Section 3.3 (hyperbolic attraction, flows and return maps).** Group law of the flow of a globally Lipschitz field: Φ(s + t, x) = Φ(s, Φ(t, x)) for all real s and t. Both sides solve the same equation in s with the same value at s = 0, so uniqueness applies. Holds in any real normed space.

```lean
theorem lipschitz_flow_add {F : E → E} {K : ℝ≥0} (hF : LipschitzWith K F) {Φ : ℝ → E → E}
    (hΦ : ∀ t x, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t) (h0 : ∀ x, Φ 0 x = x) (s t : ℝ)
    (x : E) : Φ (s + t) x = Φ s (Φ t x)
```

### `flow_fderiv_field`

**Auxiliary, Section 3.3 (hyperbolic attraction, multipliers of the return map).** The derivative of the time-T map sends the field to the field: if Φ T has Fréchet derivative D at x₀, then D(F(x₀)) = F(Φ T x₀). Only the Lipschitz bound and the differentiability of Φ T at x₀ are used, so the statement applies to the map D produced by `local_flow_hasFDerivAt` and `ball_flow_hasFDerivAt`, by their second conjunct. Holds in any real normed space.

```lean
theorem flow_fderiv_field {F : E → E} {K : ℝ≥0} (hF : LipschitzWith K F) {Φ : ℝ → E → E}
    (hΦ : ∀ t x, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t) (h0 : ∀ x, Φ 0 x = x) {x₀ : E}
    {T : ℝ} {D : E →L[ℝ] E} (hD : HasFDerivAt (Φ T) D x₀) : D (F x₀) = F (Φ T x₀)
```

### `local_flow_eq`

**Auxiliary, Section 3.3 (hyperbolic attraction, flows and return maps).** Flows of two fields that agree near an orbit segment agree near it. Let F and G be globally Lipschitz with global flows Φ and Ψ, G of class C¹, and F = G on an open set Ω containing Φ t x₀ for 0 ≤ t ≤ T. Then Φ t x₀ = Ψ t x₀ for 0 ≤ t ≤ T, and Φ t x = Ψ t x for all (t, x) in a neighbourhood of (T, x₀).

```lean
theorem local_flow_eq {F G : X → X} {K KG : ℝ≥0} (hF : LipschitzWith K F) {Φ Ψ : ℝ → X → X}
    (hΦ : ∀ t x, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t) (h0 : ∀ x, Φ 0 x = x)
    (hG : ContDiff ℝ 1 G) (hGL : LipschitzWith KG G)
    (hΨ : ∀ t x, HasDerivAt (fun s => Ψ s x) (G (Ψ t x)) t) (hΨ0 : ∀ x, Ψ 0 x = x) {Ω : Set X}
    (hΩ : IsOpen Ω) (hFG : ∀ x ∈ Ω, F x = G x) {x₀ : X} {T : ℝ} (hT : 0 ≤ T)
    (hseg : ∀ t ∈ Icc 0 T, Φ t x₀ ∈ Ω) :
    (∀ t ∈ Icc 0 T, Φ t x₀ = Ψ t x₀) ∧ ∀ᶠ q : ℝ × X in 𝓝 (T, x₀), Φ q.1 q.2 = Ψ q.1 q.2
```

### `local_flow_fderiv_onesided`

**Auxiliary, Section 3.3 (hyperbolic attraction, the variational equation gives the multipliers).** Same hypotheses and first two conclusions as `local_flow_hasFDerivAt`, with a stronger third conclusion: D(y(0)) = y(T) for every y that is continuous on [0, T] and has right derivative DF(Φ t x₀) y(t) at every t in [0, T). So y needs to be given on [0, T] only.

```lean
theorem local_flow_fderiv_onesided {F G : X → X} {K KG : ℝ≥0} (hF : LipschitzWith K F)
    {Φ : ℝ → X → X} (hΦ : ∀ t x, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t) (h0 : ∀ x, Φ 0 x = x)
    (hG : ContDiff ℝ 1 G) (hGL : LipschitzWith KG G) {Ω : Set X} (hΩ : IsOpen Ω)
    (hFG : ∀ x ∈ Ω, F x = G x) {x₀ : X} {T : ℝ} (hT : 0 ≤ T)
    (hseg : ∀ t ∈ Icc 0 T, Φ t x₀ ∈ Ω) :
    ∃ D : X →L[ℝ] X,
      HasFDerivAt (fun q : ℝ × X => Φ q.1 q.2)
        ((ContinuousLinearMap.fst ℝ ℝ X).smulRight (F (Φ T x₀)) +
          D ∘L ContinuousLinearMap.snd ℝ ℝ X) (T, x₀) ∧
      HasFDerivAt (Φ T) D x₀ ∧
      ∀ y : ℝ → X, ContinuousOn y (Icc 0 T) →
        (∀ t ∈ Ico 0 T, HasDerivWithinAt y (fderiv ℝ F (Φ t x₀) (y t)) (Ici t) t) →
        D (y 0) = y T
```

### `local_flow_hasFDerivAt`

**Auxiliary, Section 3.3 (hyperbolic attraction, the variational equation gives the multipliers).** Let F be globally Lipschitz with global flow Φ, and let F = G on an open set Ω containing Φ t x₀ for 0 ≤ t ≤ T, where G is C¹ and globally Lipschitz. Then there is a continuous linear map D such that Φ has Fréchet derivative (s, w) ↦ s·F(Φ T x₀) + D w at (T, x₀), the time-T map Φ T has derivative D at x₀, and D(y(0)) = y(T) for every solution y of the variational equation y′ = DF(Φ t x₀) y on [0, T].

```lean
theorem local_flow_hasFDerivAt {F G : X → X} {K KG : ℝ≥0} (hF : LipschitzWith K F)
    {Φ : ℝ → X → X} (hΦ : ∀ t x, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t) (h0 : ∀ x, Φ 0 x = x)
    (hG : ContDiff ℝ 1 G) (hGL : LipschitzWith KG G) {Ω : Set X} (hΩ : IsOpen Ω)
    (hFG : ∀ x ∈ Ω, F x = G x) {x₀ : X} {T : ℝ} (hT : 0 ≤ T)
    (hseg : ∀ t ∈ Icc 0 T, Φ t x₀ ∈ Ω) :
    ∃ D : X →L[ℝ] X,
      HasFDerivAt (fun q : ℝ × X => Φ q.1 q.2)
        ((ContinuousLinearMap.fst ℝ ℝ X).smulRight (F (Φ T x₀)) +
          D ∘L ContinuousLinearMap.snd ℝ ℝ X) (T, x₀) ∧
      HasFDerivAt (Φ T) D x₀ ∧
      ∀ y : ℝ → X, (∀ t ∈ Icc 0 T, HasDerivAt y (fderiv ℝ F (Φ t x₀) (y t)) t) → D (y 0) = y T
```

### `contDiffOn_ball_cutoff`

**Auxiliary, Section 3.3 (hyperbolic attraction, flows and return maps).** A map that is C¹ on the ball of radius R around z agrees, on the ball of some radius ρ > r for any given 0 ≤ r < R, with a map that is C¹ and Lipschitz on the whole space. The modification is the product with a smooth cutoff that equals 1 on the ball of radius ρ and vanishes outside a smaller ball than the one of radius R. The domain is finite-dimensional; the target is any real normed space.

```lean
theorem contDiffOn_ball_cutoff {F : X → Y} {z : X} {r R : ℝ}
    (hsm : ContDiffOn ℝ 1 F (ball z R)) (hr0 : 0 ≤ r) (hr : r < R) :
    ∃ (G : X → Y) (KG : ℝ≥0) (ρ : ℝ), r < ρ ∧ ContDiff ℝ 1 G ∧ LipschitzWith KG G ∧
      ∀ x ∈ ball z ρ, F x = G x
```

### `ball_flow_fderiv_onesided`

**Auxiliary, Section 3.3 (hyperbolic attraction, the variational equation gives the multipliers).** Same hypotheses and first two conclusions as `ball_flow_hasFDerivAt`, with a stronger third conclusion: D(y(0)) = y(T) for every y that is continuous on [0, T] and has right derivative DF(Φ t x₀) y(t) at every t in [0, T).

```lean
theorem ball_flow_fderiv_onesided {F : X → X} {K : ℝ≥0} (hF : LipschitzWith K F)
    {Φ : ℝ → X → X} (hΦ : ∀ t x, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t) (h0 : ∀ x, Φ 0 x = x)
    {z : X} {r R : ℝ} (hsm : ContDiffOn ℝ 1 F (Metric.ball z R)) (hr : r < R) {x₀ : X} {T : ℝ}
    (hT : 0 ≤ T) (hseg : ∀ t ∈ Icc 0 T, Φ t x₀ ∈ Metric.closedBall z r) :
    ∃ D : X →L[ℝ] X,
      HasFDerivAt (fun q : ℝ × X => Φ q.1 q.2)
        ((ContinuousLinearMap.fst ℝ ℝ X).smulRight (F (Φ T x₀)) +
          D ∘L ContinuousLinearMap.snd ℝ ℝ X) (T, x₀) ∧
      HasFDerivAt (Φ T) D x₀ ∧
      ∀ y : ℝ → X, ContinuousOn y (Icc 0 T) →
        (∀ t ∈ Ico 0 T, HasDerivWithinAt y (fderiv ℝ F (Φ t x₀) (y t)) (Ici t) t) →
        D (y 0) = y T
```

### `ball_flow_hasFDerivAt`

**Auxiliary, Section 3.3 (hyperbolic attraction, the variational equation gives the multipliers).** Let F be globally Lipschitz with global flow Φ and C¹ on the ball of radius R around z, and let Φ t x₀ lie in the closed ball of radius r < R around z for 0 ≤ t ≤ T. Then there is a continuous linear map D such that Φ has Fréchet derivative (s, w) ↦ s·F(Φ T x₀) + D w at (T, x₀), the time-T map Φ T has derivative D at x₀, and D(y(0)) = y(T) for every solution y of the variational equation y′ = DF(Φ t x₀) y on [0, T]. No globally smooth field is assumed.

```lean
theorem ball_flow_hasFDerivAt {F : X → X} {K : ℝ≥0} (hF : LipschitzWith K F)
    {Φ : ℝ → X → X} (hΦ : ∀ t x, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t) (h0 : ∀ x, Φ 0 x = x)
    {z : X} {r R : ℝ} (hsm : ContDiffOn ℝ 1 F (Metric.ball z R)) (hr : r < R) {x₀ : X} {T : ℝ}
    (hT : 0 ≤ T) (hseg : ∀ t ∈ Icc 0 T, Φ t x₀ ∈ Metric.closedBall z r) :
    ∃ D : X →L[ℝ] X,
      HasFDerivAt (fun q : ℝ × X => Φ q.1 q.2)
        ((ContinuousLinearMap.fst ℝ ℝ X).smulRight (F (Φ T x₀)) +
          D ∘L ContinuousLinearMap.snd ℝ ℝ X) (T, x₀) ∧
      HasFDerivAt (Φ T) D x₀ ∧
      ∀ y : ℝ → X, (∀ t ∈ Icc 0 T, HasDerivAt y (fderiv ℝ F (Φ t x₀) (y t)) t) → D (y 0) = y T
```

## Hyperbolicity in the spectrum form

[Clipping.Hyperbolic](Clipping/Hyperbolic.lean), [Clipping.HyperbolicTurn](Clipping/HyperbolicTurn.lean), [Clipping.HyperbolicEight](Clipping/HyperbolicEight.lean), [Clipping.HyperbolicTen](Clipping/HyperbolicTen.lean)

Hyperbolicity of the periodic orbits of Theorem 1(2) and Theorem 1(3) in dimension three, as a statement about the spectrum of the derivative of the time-T map. The definition `HyperbolicAttractingOrbit F γ T`, on any finite-dimensional real normed space, means: T > 0; γ solves x′ = F(x) on ℝ, is T-periodic and satisfies γ(t) ≠ γ(0) for 0 < t < T (γ is nonconstant with minimal period T); there are a flow Φ of F (Φ 0 = id and every t ↦ Φ t x a solution on ℝ) and a continuous linear map D that is the Fréchet derivative of Φ T at γ(0); and the characteristic polynomial of D is (X − 1)q for a real polynomial q all of whose complex roots lie in the open unit disc. Thus 1 is an eigenvalue of D, it is algebraically simple, and every other complex eigenvalue, counted with algebraic multiplicity, has modulus below one. The paper calls the orbit hyperbolic through the return map of a section transverse to the orbit, with multipliers in (0, 1); `poincare_charpoly` proves the general characteristic polynomial identity. In the concrete theorems the two are connected by explicit identifications. The section is the positive first axis {(r, 0, 0) : r > 0} in the plane x₃ = 0, parametrized by ℓ ↦ η e^ℓ p(0) (`polarPoint`). The solution started at η e^ℓ p(0) is at η e^{ℓ′} p(0) at the explicit time `returnTime k η κ ℓ` = (1/k)∫₀^{2π} dθ/(ηQ(θ, e^{ℓ(θ)})), where ℓ′ is the value at ℓ of the one-turn map of the scalar equation, and does not pass through η e^ℓ p(0) in between (`polar_return`); in the proof this is the time at which the clockwise angle reaches 2π. The derivative D of the time-T map at γ(0) = η e^{ℓ₀} p(0), with ℓ₀ the fixed point of the one-turn map and T its return time, fixes the field vector F(γ(0)), maps γ(0), which spans the tangent line of the section, to μγ(0) plus a multiple of F(γ(0)), and multiplies the third coordinate by ν. So D is upper triangular in the basis (F(γ(0)), γ(0), e₃) and its characteristic polynomial is (X − 1)(X − μ)(X − ν), where μ is the derivative of the one-turn map at ℓ₀ (the multiplier of `hyperbolic_multiplier`) and ν = exp(−c∫₀ᵀ λ(γ(t)) dt) is the vertical multiplier of `orbit_vertical`; both lie in (0, 1). The derivative of the time-T map comes from Clipping.ODELocal (`ball_flow_hasFDerivAt`, applied in the Euclidean space through `coord_flow_hasFDerivAt`, since smoothness of the field is used only on the Euclidean ball ‖x‖ < 2η, `flowCap_contDiffAt`), together with the joint derivative (s, w) ↦ sF(Φ T x₀) + Dw of the flow at (T, x₀) and the variational identity D(y(0)) = y(T). The eigenvalue 1 is `flow_fderiv_field`. The third row (0, 0, ν) of D in coordinates comes from the variational identity and the decoupled vertical equation of `orbit_vertical`. The planar eigenvalue comes from differentiating the return identity Φ(τ(ℓ), η e^ℓ p(0)) = η e^{ℓ′} p(0) at ℓ₀ under a linear functional that vanishes on F(γ(0)) (`hasDerivAt_lipschitz_fst`, `shift_spectrum`). This uses only the Lipschitz bound |τ(a) − τ(b)| ≤ 625π err₃(η)/(ηk)·|a − b| for the return time τ (`returnTime_lipschitz`, from the bound on ∂ₛQ in `drift_angular` and the contraction of the scalar equation), not its differentiability. The return-map lemmas are proved once for fields equal to k(Fη − η²κx) on the annulus, the shifted field of the ten-loss sections; κ = 0 is the eight-loss case (`shiftUnit_zero`, `shiftTurn_zero`). The orbit is γ(t) = Φ t (η e^{ℓ₀} p(0)) with period T = `returnTime c η (fun _ => 0) ℓ₀`. Its attraction is transferred from the orbit of `orbit_near`, which has the same range (`attract_closed` and uniqueness of solutions), so the same γ and T form an `AttractingPeriodicOrbit` and a `HyperbolicAttractingOrbit`. For the ten losses with M ≥ `tenThreshold c η l` the same holds with k = (8/10)c and κ = `tenShift c η l M`: γ(0) = η e^{ℓ₀} p(0) with ℓ₀ the fixed point of the shifted one-turn map, T = `returnTime (8 / 10 * c) η κ ℓ₀`, μ the derivative of the shifted one-turn map at ℓ₀ (the multiplier of `shift_multiplier`) and ν = exp(∫₀ᵀ (DG(γ(t))e₃)₃ dt) (`tenloss_vertical`). There smoothness of the field is used only where ‖x‖ < η (`tenloss_contDiffAt`), the orbit lies in ‖x‖ ≤ M′ for some M′ < η (`shift_interior`), and DG(γ(t))e₃ need not be a multiple of e₃, so the last column of D in the basis above may have entries above the diagonal. The attraction is transferred from the orbit of `tenloss_orbit`. The statements differ from the paper as follows. (i) They are in dimension three. Dimensions above three (the identity block of section [Dimensions above three](#dimensions-above-three)) are covered, for the eight losses of Theorem 1(2) and the ten losses of Theorem 1(3), in section [Hyperbolicity in dimensions above three](#hyperbolicity-in-dimensions-above-three). (ii) The return map is identified with the one-turn map only on the section inside the invariant plane x₃ = 0, through the explicit return time; the full transverse section and asymptotic phase are proved below in `factored_return` and `paper_orbit_phase`. (iii) The factorization of the characteristic polynomial is stated for every flow Φ of the field and every derivative D of Φ T at γ(0), not only for the flow and the derivative provided by the definition. (iv) The theorems of this section import Clipping.ODELocal. (v) For the ten losses the orbit is still the one of the direct route of section [Persistence of the ten-loss orbit](#persistence-of-the-ten-loss-orbit), not the paper's perturbation of the eight-loss return map in M. No statement is conditional.

```lean
-- Clipping.Hyperbolic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def HyperbolicAttractingOrbit (F : E → E) (γ : ℝ → E) (T : ℝ) : Prop :=
  0 < T ∧ (∀ t, HasDerivAt γ (F (γ t)) t) ∧ Function.Periodic γ T ∧
    (∀ t ∈ Ioo 0 T, γ t ≠ γ 0) ∧
    ∃ Φ : ℝ → E → E, (∀ x, Φ 0 x = x) ∧ (∀ t x, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t) ∧
      ∃ D : E →L[ℝ] E, HasFDerivAt (Φ T) D (γ 0) ∧
        ∃ q : ℝ[X], LinearMap.charpoly (D : E →ₗ[ℝ] E) = (X - C 1) * q ∧
          ∀ z : ℂ, (q.map (algebraMap ℝ ℂ)).IsRoot z → ‖z‖ < 1
-- Clipping.HyperbolicTurn
def shiftSpeed (η : ℝ) (κ : ℝ → ℝ) (ℓ₀ θ : ℝ) : ℝ :=
  η * driftQ (Real.cos θ) (-Real.sin θ) η
    (Real.exp (max (-Real.log 5) (min (shiftCurve η κ 0 ℓ₀ θ) 0)))
def returnTime (k η : ℝ) (κ : ℝ → ℝ) (ℓ₀ : ℝ) : ℝ :=
  (∫ θ in (0)..(2 * Real.pi), (shiftSpeed η κ ℓ₀ θ)⁻¹) / k
def polarPoint (η ℓ : ℝ) : Coord := (η * Real.exp ℓ) • polarDir 0
```

### `charpoly_upper`

**Auxiliary.** The upper triangular 3 × 3 matrix with diagonal 1, μ, ν has characteristic polynomial (X − 1)(X − μ)(X − ν).

```lean
theorem charpoly_upper {μ ν β α₀ α₁ : ℝ} :
    (!![1, β, α₀; 0, μ, α₁; 0, 0, ν] : Matrix (Fin 3) (Fin 3) ℝ).charpoly =
      (X - C 1) * ((X - C μ) * (X - C ν))
```

### `charpoly_triangular`

**Auxiliary.** An endomorphism D of a three-dimensional real vector space with D b₀ = b₀, D b₁ = μb₁ + βb₀ and D b₂ = νb₂ + α₁b₁ + α₀b₀ for a basis (b₀, b₁, b₂) has characteristic polynomial (X − 1)(X − μ)(X − ν).

```lean
theorem charpoly_triangular {M : Type*} [AddCommGroup M] [Module ℝ M] [Module.Free ℝ M]
    [Module.Finite ℝ M] (b : Module.Basis (Fin 3) ℝ M) (D : M →ₗ[ℝ] M) {μ ν β α₀ α₁ : ℝ}
    (h0 : D (b 0) = b 0) (h1 : D (b 1) = μ • b 1 + β • b 0)
    (h2 : D (b 2) = ν • b 2 + α₁ • b 1 + α₀ • b 0) :
    D.charpoly = (X - C 1) * ((X - C μ) * (X - C ν))
```

### `roots_in_disc`

**Auxiliary.** For real μ, ν with |μ| < 1 and |ν| < 1, every complex root of (X − μ)(X − ν) has modulus below one.

```lean
theorem roots_in_disc {μ ν : ℝ} (hμ : |μ| < 1) (hν : |ν| < 1) (z : ℂ)
    (hz : (((X - C μ) * (X - C ν) : ℝ[X]).map (algebraMap ℝ ℂ)).IsRoot z) : ‖z‖ < 1
```

### `hyperbolic_map`

**Transport by a linear equivalence.** If F(Lx) = L(G(x)) for a continuous linear equivalence L, then for every hyperbolic attracting periodic orbit γ of G with period T, the curve L ∘ γ is a hyperbolic attracting periodic orbit of F with period T. The flow and the derivative of the time-T map are conjugated by L, and the characteristic polynomial is unchanged.

```lean
theorem hyperbolic_map {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    (L : E ≃L[ℝ] E') {F : E' → E'} {G : E → E} (hFG : ∀ x, F (L x) = L (G x)) {γ : ℝ → E}
    {T : ℝ} (h : HyperbolicAttractingOrbit G γ T) :
    HyperbolicAttractingOrbit F (fun t => L (γ t)) T
```

### `hasDerivAt_lipschitz_fst`

**Auxiliary: derivative along a curve with Lipschitz time.** Let Ψ : ℝ × X → ℝ have Fréchet derivative J at (T, x₀) with J(a, 0) = 0 for every a, let p have derivative v at ℓ₀ with p(ℓ₀) = x₀, and let τ(ℓ₀) = T and |τ(ℓ) − T| ≤ K|ℓ − ℓ₀| near ℓ₀. Then ℓ ↦ Ψ(τ(ℓ), p(ℓ)) has derivative J(0, v) at ℓ₀, although τ need not be differentiable.

```lean
theorem hasDerivAt_lipschitz_fst {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Ψ : ℝ × X → ℝ} {J : ℝ × X →L[ℝ] ℝ} {T : ℝ} {x₀ : X} (hΨ : HasFDerivAt Ψ J (T, x₀))
    (hJ : ∀ a : ℝ, J (a, 0) = 0) {τ : ℝ → ℝ} {p : ℝ → X} {ℓ₀ K : ℝ} {v : X}
    (hτ0 : τ ℓ₀ = T) (hp0 : p ℓ₀ = x₀) (hp : HasDerivAt p v ℓ₀)
    (hτ : ∀ᶠ ℓ in 𝓝 ℓ₀, |τ ℓ - T| ≤ K * |ℓ - ℓ₀|) :
    HasDerivAt (fun ℓ => Ψ (τ ℓ, p ℓ)) (J (0, v)) ℓ₀
```

### `coord_flow_hasFDerivAt`

**Derivative of the time-T map in coordinates.** Let F on ℝ³ (coordinates) be globally Lipschitz with flow Φ, C¹ at every x with Euclidean length below R, and let the orbit segment Φ t x₀, 0 ≤ t ≤ T, have Euclidean length at most r < R. Then there is D such that Φ has the Fréchet derivative (s, w) ↦ sF(Φ T x₀) + Dw at (T, x₀), the time-T map has derivative D at x₀, and D(y(0)) = y(T) for every solution y of the variational equation y′ = DF(Φ t x₀)y on [0, T]. The proof conjugates to the Euclidean space and applies `ball_flow_hasFDerivAt` of Clipping.ODELocal, whose balls there are Euclidean.

```lean
theorem coord_flow_hasFDerivAt {F : Coord → Coord} {K : ℝ≥0} (hF : LipschitzWith K F)
    {Φ : ℝ → Coord → Coord} (hΦ : ∀ t x, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t)
    (h0 : ∀ x, Φ 0 x = x) {r R : ℝ} (hsm : ∀ x, length3 x < R → ContDiffAt ℝ 1 F x)
    (hr : r < R) {x₀ : Coord} {T : ℝ} (hT : 0 ≤ T)
    (hseg : ∀ t ∈ Icc 0 T, length3 (Φ t x₀) ≤ r) :
    ∃ D : Coord →L[ℝ] Coord,
      HasFDerivAt (fun q : ℝ × Coord => Φ q.1 q.2)
        ((ContinuousLinearMap.fst ℝ ℝ Coord).smulRight (F (Φ T x₀)) +
          D ∘L ContinuousLinearMap.snd ℝ ℝ Coord) (T, x₀) ∧
      HasFDerivAt (Φ T) D x₀ ∧
      ∀ y : ℝ → Coord, (∀ t ∈ Icc 0 T, HasDerivAt y (fderiv ℝ F (Φ t x₀) (y t)) t) →
        D (y 0) = y T
```

### `charpoly_of_coord`

**Auxiliary: transfer to the Euclidean space.** If F(x) = G(x) in coordinates and every derivative at x₀ of the time-T map of every flow of G has characteristic polynomial P, then every derivative at x₀ of the time-T map of every flow of F has characteristic polynomial P.

```lean
theorem charpoly_of_coord {F : V ℝ → V ℝ} {G : Coord → Coord}
    (hFG : ∀ x, F (toLp 2 x) = toLp 2 (G x)) {x₀ : Coord} {T : ℝ} {P : ℝ[X]}
    (h : ∀ Φ : ℝ → Coord → Coord, (∀ x, Φ 0 x = x) →
      (∀ t x, HasDerivAt (fun s => Φ s x) (G (Φ t x)) t) →
      ∀ D : Coord →L[ℝ] Coord, HasFDerivAt (Φ T) D x₀ →
        LinearMap.charpoly (D : Coord →ₗ[ℝ] Coord) = P) :
    ∀ Φ : ℝ → V ℝ → V ℝ, (∀ x, Φ 0 x = x) →
      (∀ t x, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t) →
      ∀ D : V ℝ →L[ℝ] V ℝ, HasFDerivAt (Φ T) D (toLp 2 x₀) →
        LinearMap.charpoly (D : V ℝ →ₗ[ℝ] V ℝ) = P
```

### `smallShift_zero`

**Auxiliary.** The zero shift satisfies the smallness condition `smallShift`.

```lean
theorem smallShift_zero : smallShift fun _ => 0
```

### `shiftUnit_zero`

**Auxiliary.** With the zero shift, the shifted field is Fη.

```lean
theorem shiftUnit_zero (η : ℝ) (x : Coord) : shiftUnit η (fun _ => 0) x = unitField η x
```

### `shiftTurn_zero`

**Auxiliary.** With the zero shift, the one-turn map of the shifted scalar equation is the one-turn map of dℓ/dθ = ηP/Q.

```lean
theorem shiftTurn_zero (η : ℝ) : shiftTurn η (fun _ => 0) = oneTurn η
```

### `shift_angle`

**Time change with explicit return time.** For ℓ₀ in the strip, the angle ϑ of the time change dϑ/du = ηQ along the solution ℓ of the shifted scalar equation with ℓ(0) = ℓ₀ satisfies ϑ(0) = 0, is increasing, and reaches 2π exactly at u = ∫₀^{2π} dθ/(ηQ(θ, e^{ℓ(θ)})); the curve u ↦ η e^{ℓ(ϑ(u))} p(ϑ(u)) solves ẋ = Fη(x) − η²κx for u ≥ 0.

```lean
theorem shift_angle {η : ℝ} {κ : ℝ → ℝ} (hη : 0 < η) (hc : η ≤ cap) (hκ : smallShift κ)
    {ℓ₀ : ℝ} (h0 : ℓ₀ ∈ Icc (-Real.log 5) 0) :
    ∃ ϑ : ℝ → ℝ, ϑ 0 = 0 ∧ StrictMono ϑ ∧
      ϑ (∫ θ in (0)..(2 * Real.pi), (shiftSpeed η κ ℓ₀ θ)⁻¹) = 2 * Real.pi ∧
      ∀ u, 0 ≤ u →
        HasDerivAt (fun u => (η * Real.exp (shiftCurve η κ 0 ℓ₀ (ϑ u))) • polarDir (ϑ u))
          (shiftUnit η κ ((η * Real.exp (shiftCurve η κ 0 ℓ₀ (ϑ u))) • polarDir (ϑ u))) u
```

### `polar_return`

**Return to the section.** Let G be globally Lipschitz with G = k(Fη − η²κx) on the annulus (k > 0) and let δ solve ẋ = G(x) with δ(0) = η e^ℓ p(0), ℓ in the strip. Then the return time is positive, δ at the return time is η e^{ℓ′} p(0) with ℓ′ the shifted one-turn map at ℓ, and δ(t) ≠ δ(0) for t strictly between 0 and the return time. For κ = 0 and k = c this identifies the return map of the eight-loss flow on the section with the one-turn map.

```lean
theorem polar_return {η k : ℝ} {κ : ℝ → ℝ} {K : ℝ≥0} {G : Coord → Coord} (hη : 0 < η)
    (hc : η ≤ cap) (hκ : smallShift κ) (hk : 0 < k) (hGl : LipschitzWith K G)
    (hG : ∀ x ∈ planarAnnulus η, G x = k • shiftUnit η κ x) {ℓ : ℝ}
    (hℓ : ℓ ∈ Icc (-Real.log 5) 0) {δ : ℝ → Coord} (hδ : ∀ t, HasDerivAt δ (G (δ t)) t)
    (hδ0 : δ 0 = polarPoint η ℓ) :
    0 < returnTime k η κ ℓ ∧ δ (returnTime k η κ ℓ) = polarPoint η (shiftTurn η κ ℓ) ∧
      ∀ t ∈ Ioo 0 (returnTime k η κ ℓ), δ t ≠ δ 0
```

### `driftQ_lipschitz`

**Auxiliary.** On 1/5 ≤ s ≤ 1 the angular drift Q is Lipschitz in s with constant 50 err₃(η), from the bound |s ∂ₛQ| ≤ 10 err₃(η) of `drift_angular`.

```lean
theorem driftQ_lipschitz {x y η a b : ℝ} (hη : 0 < η) (hc : η ≤ cap) (hu : x ^ 2 + y ^ 2 = 1)
    (ha : a ∈ Icc (1 / 5 : ℝ) 1) (hb : b ∈ Icc (1 / 5 : ℝ) 1) :
    |driftQ x y η a - driftQ x y η b| ≤ 50 * err 3 η * |a - b|
```

### `exp_lipschitz_nonpos`

**Auxiliary.** The exponential is 1-Lipschitz on (−∞, 0].

```lean
theorem exp_lipschitz_nonpos {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    |Real.exp a - Real.exp b| ≤ |a - b|
```

### `returnTime_lipschitz`

**Lipschitz bound for the return time.** For a, b in the strip, |τ(a) − τ(b)| ≤ 625π err₃(η)/(ηk)·|a − b|, where τ = `returnTime k η κ`.

```lean
theorem returnTime_lipschitz {η k : ℝ} {κ : ℝ → ℝ} (hη : 0 < η) (hc : η ≤ cap)
    (hκ : smallShift κ) (hk : 0 < k) {a b : ℝ} (ha : a ∈ Icc (-Real.log 5) 0)
    (hb : b ∈ Icc (-Real.log 5) 0) :
    |returnTime k η κ a - returnTime k η κ b| ≤
      625 * Real.pi * err 3 η / (η * k) * |a - b|
```

### `polarPoint_deriv`

**Auxiliary.** The map ℓ ↦ η e^ℓ p(0) is its own derivative.

```lean
theorem polarPoint_deriv (η ℓ : ℝ) : HasDerivAt (polarPoint η) (polarPoint η ℓ) ℓ
```

### `shift_spectrum`

**Spectrum of the time-T map at a fixed point of the one-turn map.** Let G be globally Lipschitz with G = k(Fη − η²κx) on the annulus (k > 0) and flow Φ, let ℓ₀ be a fixed point of the shifted one-turn map strictly inside the strip with derivative μ there, let T be its return time and x₀ = η e^{ℓ₀} p(0), and let D be the derivative of Φ T at x₀, given together with the joint derivative (s, w) ↦ sG(Φ T x₀) + Dw of Φ at (T, x₀), with (Dv)₃ = νv₃ for every v. Then D G(x₀) = G(x₀), D x₀ = μx₀ + βG(x₀) for some β, and the characteristic polynomial of D is (X − 1)(X − μ)(X − ν).

```lean
theorem shift_spectrum {η k : ℝ} {κ : ℝ → ℝ} {K : ℝ≥0} {G : Coord → Coord} (hη : 0 < η)
    (hc : η ≤ cap) (hκ : smallShift κ) (hk : 0 < k) (hGl : LipschitzWith K G)
    (hG : ∀ x ∈ planarAnnulus η, G x = k • shiftUnit η κ x) {Φ : ℝ → Coord → Coord}
    (hΦ : ∀ t x, HasDerivAt (fun s => Φ s x) (G (Φ t x)) t) (hΦ0 : ∀ x, Φ 0 x = x)
    {ℓ₀ μ ν : ℝ} (hℓ₀ : ℓ₀ ∈ Ioo (-Real.log 5) 0) (hfix : shiftTurn η κ ℓ₀ = ℓ₀)
    (hμ : HasDerivAt (shiftTurn η κ) μ ℓ₀) {D : Coord →L[ℝ] Coord}
    (hJ : HasFDerivAt (fun q : ℝ × Coord => Φ q.1 q.2)
      ((ContinuousLinearMap.fst ℝ ℝ Coord).smulRight
          (G (Φ (returnTime k η κ ℓ₀) (polarPoint η ℓ₀))) +
        D ∘L ContinuousLinearMap.snd ℝ ℝ Coord) (returnTime k η κ ℓ₀, polarPoint η ℓ₀))
    (hD : HasFDerivAt (Φ (returnTime k η κ ℓ₀)) D (polarPoint η ℓ₀))
    (hν : ∀ v, D v 2 = v 2 * ν) :
    D (G (polarPoint η ℓ₀)) = G (polarPoint η ℓ₀) ∧
    (∃ β : ℝ, D (polarPoint η ℓ₀) = μ • polarPoint η ℓ₀ + β • G (polarPoint η ℓ₀)) ∧
    LinearMap.charpoly (D : Coord →ₗ[ℝ] Coord) = (X - C 1) * ((X - C μ) * (X - C ν))
```

### `flowCap_lipschitz`

**Auxiliary.** The field of the eight losses multiplied by 2c is globally Lipschitz.

```lean
theorem flowCap_lipschitz {c : ℝ} (hc0 : 0 < c) (η : ℝ) :
    ∃ K, LipschitzWith K (flowCapField c η)
```

### `flowCap_flow`

**Auxiliary.** The field of the eight losses multiplied by 2c has a flow: Φ 0 = id and every t ↦ Φ t x is a solution on ℝ.

```lean
theorem flowCap_flow {c : ℝ} (hc0 : 0 < c) (η : ℝ) :
    ∃ Φ : ℝ → Coord → Coord, (∀ x, Φ 0 x = x) ∧
      ∀ t x, HasDerivAt (fun s => Φ s x) (flowCapField c η (Φ t x)) t
```

### `flowCap_contDiffAt`

**Auxiliary.** The field of the eight losses multiplied by 2c is C¹ at every x with ‖x‖ < 2η, where all gradients are saturated and the field is cFη.

```lean
theorem flowCap_contDiffAt {c η : ℝ} (hc0 : 0 < c) (hη : 0 ≤ η) (hc : η ≤ cap) {x : Coord}
    (hx : length3 x < 2 * η) : ContDiffAt ℝ 1 (flowCapField c η) x
```

### `flowCap_annulus`

**Auxiliary.** On the annulus the field of the eight losses multiplied by 2c is c times the shifted field with κ = 0.

```lean
theorem flowCap_annulus {c η : ℝ} (hc0 : 0 < c) (hη : 0 ≤ η) (hc : η ≤ cap) :
    ∀ x ∈ planarAnnulus η, flowCapField c η x = c • shiftUnit η (fun _ => 0) x
```

### `eight_time_map`

**Time-T map of the eight-loss flow.** Let ℓ₀ be a fixed point of the one-turn map strictly inside the strip, with derivative μ there, and let T be its return time. For every flow Φ of the field of the eight losses multiplied by 2c, the time-T map is differentiable at η e^{ℓ₀} p(0), and every derivative D there fixes the field vector, maps η e^{ℓ₀} p(0) to μ times itself plus a multiple of the field vector, multiplies the third coordinate by ν = exp(−c∫₀ᵀ λ(Φ t x₀) dt), and has characteristic polynomial (X − 1)(X − μ)(X − ν).

```lean
theorem eight_time_map {η c : ℝ} (hη : 0 < η) (hc : η ≤ cap) (hc0 : 0 < c) {ℓ₀ μ : ℝ}
    (hℓ₀ : ℓ₀ ∈ Ioo (-Real.log 5) 0) (hfix : oneTurn η ℓ₀ = ℓ₀)
    (hμ : HasDerivAt (oneTurn η) μ ℓ₀) {Φ : ℝ → Coord → Coord} (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦ : ∀ t x, HasDerivAt (fun s => Φ s x) (flowCapField c η (Φ t x)) t) :
    (∃ D : Coord →L[ℝ] Coord,
      HasFDerivAt (Φ (returnTime c η (fun _ => 0) ℓ₀)) D (polarPoint η ℓ₀)) ∧
    ∀ D : Coord →L[ℝ] Coord,
      HasFDerivAt (Φ (returnTime c η (fun _ => 0) ℓ₀)) D (polarPoint η ℓ₀) →
      D (flowCapField c η (polarPoint η ℓ₀)) = flowCapField c η (polarPoint η ℓ₀) ∧
      (∃ β : ℝ, D (polarPoint η ℓ₀) =
        μ • polarPoint η ℓ₀ + β • flowCapField c η (polarPoint η ℓ₀)) ∧
      (∀ v, D v 2 = v 2 * Real.exp (-(c * ∫ t in (0)..(returnTime c η (fun _ => 0) ℓ₀),
        verticalRate η (Φ t (polarPoint η ℓ₀))))) ∧
      LinearMap.charpoly (D : Coord →ₗ[ℝ] Coord) = (X - C 1) * ((X - C μ) *
        (X - C (Real.exp (-(c * ∫ t in (0)..(returnTime c η (fun _ => 0) ℓ₀),
          verticalRate η (Φ t (polarPoint η ℓ₀)))))))
```

### `eight_hyperbolic`

**Proposition 3 with hyperbolicity in the spectrum form.** Main statement. For 0 < η ≤ 10⁻¹⁰ and every cap c > 0, the flow of the eight losses multiplied by 2c has a periodic solution γ in the annulus with minimal period T that is a `HyperbolicAttractingOrbit`, with γ(0) = η e^{ℓ₀} p(0) for the fixed point ℓ₀ of the one-turn map, strictly inside the strip, and T = `returnTime c η (fun _ => 0) ℓ₀`. The neighbourhood N = {η/5 ≤ ‖x′‖, ‖x‖ ≤ η, |x₃| ≤ η³/1000} contains a tube of positive radius around the orbit, and every solution starting in N comes within (η log 5 + 2|x₃(0)|) exp(−η²ct/600) of the orbit. For every flow Φ of the field, every derivative D of the time-T map at γ(0) fixes the field vector, maps γ(0) to μγ(0) plus a multiple of the field vector, multiplies the third coordinate by ν = exp(−c∫₀ᵀ λ(γ(t)) dt), and has characteristic polynomial (X − 1)(X − μ)(X − ν), where μ is the derivative of the one-turn map at ℓ₀; both μ and ν lie in (0, 1). Differences from the paper: items (ii) and (iii) of the section introduction.

```lean
theorem eight_hyperbolic {η c : ℝ} (hη : 0 < η) (hc : η ≤ cap) (hc0 : 0 < c) :
    ∃ γ : ℝ → Coord, ∃ T > 0, HyperbolicAttractingOrbit (flowCapField c η) γ T ∧
      (∀ t, γ t ∈ planarAnnulus η) ∧
      (∃ ρ > 0, ∀ x : Coord, (∃ s, length3 (x - γ s) ≤ ρ) → x ∈ nearAnnulus η) ∧
      (∀ δ : ℝ → Coord, (∀ t, HasDerivAt δ (flowCapField c η (δ t)) t) →
        δ 0 ∈ nearAnnulus η → ∀ t, 0 ≤ t → ∃ s, length3 (δ t - γ s) ≤
          (η * Real.log 5 + 2 * |δ 0 2|) * Real.exp (-(η ^ 2 * c * t / 600))) ∧
      ∃ ℓ₀ ∈ Ioo (-Real.log 5) 0, oneTurn η ℓ₀ = ℓ₀ ∧ γ 0 = polarPoint η ℓ₀ ∧
        T = returnTime c η (fun _ => 0) ℓ₀ ∧ ∃ μ : ℝ, HasDerivAt (oneTurn η) μ ℓ₀ ∧
        0 < μ ∧ μ < 1 ∧ 0 < Real.exp (-(c * ∫ t in (0)..T, verticalRate η (γ t))) ∧
        Real.exp (-(c * ∫ t in (0)..T, verticalRate η (γ t))) < 1 ∧
        ∀ Φ : ℝ → Coord → Coord, (∀ x, Φ 0 x = x) →
          (∀ t x, HasDerivAt (fun s => Φ s x) (flowCapField c η (Φ t x)) t) →
          ∀ D : Coord →L[ℝ] Coord, HasFDerivAt (Φ T) D (γ 0) →
            D (flowCapField c η (γ 0)) = flowCapField c η (γ 0) ∧
            (∃ β : ℝ, D (γ 0) = μ • γ 0 + β • flowCapField c η (γ 0)) ∧
            (∀ v, D v 2 = v 2 * Real.exp (-(c * ∫ t in (0)..T, verticalRate η (γ t)))) ∧
            LinearMap.charpoly (D : Coord →ₗ[ℝ] Coord) = (X - C 1) * ((X - C μ) *
              (X - C (Real.exp (-(c * ∫ t in (0)..T, verticalRate η (γ t))))))
```

### `eight_orbit_hyperbolic`

**Hyperbolic orbit for the eight losses on ℝ³.** For the eight losses `eightU`, `eightA` (cap c > 0, 0 < η ≤ 10⁻¹⁰), the field of equation (1) with equal weights 1/8 has a periodic orbit γ with minimal period T that is both an `AttractingPeriodicOrbit` and a `HyperbolicAttractingOrbit`, with γ(0) = η e^{ℓ₀} p(0) for the fixed point ℓ₀ of the one-turn map. For every flow Φ of the field every derivative D of the time-T map at γ(0) has characteristic polynomial (X − 1)(X − μ)(X − ν), where μ ∈ (0, 1) is the derivative of the one-turn map at ℓ₀ and ν = exp(−c∫₀ᵀ λ(γ(t)) dt) ∈ (0, 1).

```lean
theorem eight_orbit_hyperbolic {c η : ℝ} (hc : 0 < c) (hη : 0 < η) (hcap : η ≤ cap) :
    ∃ γ T, AttractingPeriodicOrbit
        (clippedFlow c fun i => quadraticLoss (eightU c i) (eightA c η i)) γ T ∧
      HyperbolicAttractingOrbit
        (clippedFlow c fun i => quadraticLoss (eightU c i) (eightA c η i)) γ T ∧
      ∃ ℓ₀ μ ν : ℝ, oneTurn η ℓ₀ = ℓ₀ ∧ γ 0 = toLp 2 (polarPoint η ℓ₀) ∧
        HasDerivAt (oneTurn η) μ ℓ₀ ∧ 0 < μ ∧ μ < 1 ∧
        ν = Real.exp (-(c * ∫ t in (0)..T, verticalRate η (ofLp (γ t)))) ∧ 0 < ν ∧ ν < 1 ∧
        ∀ Φ : ℝ → V ℝ → V ℝ, (∀ x, Φ 0 x = x) →
          (∀ t x, HasDerivAt (fun s => Φ s x)
            (clippedFlow c (fun i => quadraticLoss (eightU c i) (eightA c η i)) (Φ t x)) t) →
          ∀ D : V ℝ →L[ℝ] V ℝ, HasFDerivAt (Φ T) D (γ 0) →
            LinearMap.charpoly (D : V ℝ →ₗ[ℝ] V ℝ) = (X - C 1) * ((X - C μ) * (X - C ν))
```

### `sharpness_three_hyperbolic`

**Theorem 1(2) in dimension three with hyperbolicity in the spectrum form.** Main statement. For every B > K = 5 + 4√2 and every cap c > 0 there are eight quadratic losses fᵢ(v) = ⟨uᵢ, v⟩ + ½⟨v, Aᵢv⟩ on ℝ³ with all the conjuncts of `sharpness_three` except that the orbit conjunct is strengthened: the field of equation (1) with equal weights 1/8 has a periodic orbit γ with minimal period T that is both an `AttractingPeriodicOrbit` and a `HyperbolicAttractingOrbit`. With η = `etaFor B`, γ(0) = η e^{ℓ₀} p(0) for the fixed point ℓ₀ of the one-turn map, and for every flow Φ of the field every derivative D of the time-T map at γ(0) has characteristic polynomial (X − 1)(X − μ)(X − ν), where μ ∈ (0, 1) is the derivative of the one-turn map at ℓ₀ and ν = exp(−c∫₀ᵀ λ(γ(t)) dt) ∈ (0, 1) is the vertical multiplier. The witnesses are `eightU c` and `eightA c (etaFor B)`. Differences from the paper: items (ii) and (iii) of the section introduction, and items (iii) to (v) of the section [Theorem 1(2) and 1(3) as single statements](#theorem-12-and-13-as-single-statements).

```lean
theorem sharpness_three_hyperbolic {B c : ℝ} (hB : K < B) (hc : 0 < c) :
    ∃ (u : Fin 8 → V ℝ) (A : Fin 8 → V ℝ →L[ℝ] V ℝ),
      (∀ i, IsSelfAdjoint (A i) ∧
        ∀ x, fderiv ℝ (_root_.gradient (quadraticLoss (u i) (A i))) x = A i) ∧
      (∃ m > 0, ∀ i, StrongConvexOn univ m (quadraticLoss (u i) (A i))) ∧
      (∀ i μ, Module.End.HasEigenvalue (A i : V ℝ →ₗ[ℝ] V ℝ) μ → 0 < μ) ∧
      (∀ i μ ν, Module.End.HasEigenvalue (A i : V ℝ →ₗ[ℝ] V ℝ) μ →
        Module.End.HasEigenvalue (A i : V ℝ →ₗ[ℝ] V ℝ) ν → μ < B * ν) ∧
      (∃ γ T, AttractingPeriodicOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T ∧
        HyperbolicAttractingOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T ∧
        ∃ ℓ₀ μ ν : ℝ, oneTurn (etaFor B) ℓ₀ = ℓ₀ ∧ γ 0 = toLp 2 (polarPoint (etaFor B) ℓ₀) ∧
          HasDerivAt (oneTurn (etaFor B)) μ ℓ₀ ∧ 0 < μ ∧ μ < 1 ∧
          ν = Real.exp (-(c * ∫ t in (0)..T, verticalRate (etaFor B) (ofLp (γ t)))) ∧
          0 < ν ∧ ν < 1 ∧
          ∀ Φ : ℝ → V ℝ → V ℝ, (∀ x, Φ 0 x = x) →
            (∀ t x, HasDerivAt (fun s => Φ s x)
              (clippedFlow c (fun i => quadraticLoss (u i) (A i)) (Φ t x)) t) →
            ∀ D : V ℝ →L[ℝ] V ℝ, HasFDerivAt (Φ T) D (γ 0) →
              LinearMap.charpoly (D : V ℝ →ₗ[ℝ] V ℝ) = (X - C 1) * ((X - C μ) * (X - C ν))) ∧
      ∃ x₀, (∀ x, x ≠ x₀ → (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x₀ <
          (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x) ∧
        clippedFlow c (fun i => quadraticLoss (u i) (A i)) x₀ = 0
```

### `ten_time_map`

**Time-T map of the ten-loss flow.** Let M ≥ `tenThreshold c η l`, let ℓ₀ be a fixed point of the shifted one-turn map (κ = `tenShift c η l M`) strictly inside the strip, with derivative μ there, and let T be its return time for k = (8/10)c. For every flow Φ of the ten-loss field G, the time-T map is differentiable at η e^{ℓ₀} p(0), and every derivative D there fixes the field vector, maps η e^{ℓ₀} p(0) to μ times itself plus a multiple of the field vector, multiplies the third coordinate by ν = exp(∫₀ᵀ (DG(Φ t x₀)e₃)₃ dt), and has characteristic polynomial (X − 1)(X − μ)(X − ν).

```lean
theorem ten_time_map {c η l M : ℝ} (hc0 : 0 < c) (hη : 0 < η) (hc : η ≤ cap)
    (hM : tenThreshold c η l ≤ M) {ℓ₀ μ : ℝ} (hℓ₀ : ℓ₀ ∈ Ioo (-Real.log 5) 0)
    (hfix : shiftTurn η (tenShift c η l M) ℓ₀ = ℓ₀)
    (hμ : HasDerivAt (shiftTurn η (tenShift c η l M)) μ ℓ₀) {Φ : ℝ → Coord → Coord}
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦ : ∀ t x, HasDerivAt (fun s => Φ s x) (tenFlow c η l M (Φ t x)) t) :
    (∃ D : Coord →L[ℝ] Coord, HasFDerivAt
      (Φ (returnTime (8 / 10 * c) η (tenShift c η l M) ℓ₀)) D (polarPoint η ℓ₀)) ∧
    ∀ D : Coord →L[ℝ] Coord,
      HasFDerivAt (Φ (returnTime (8 / 10 * c) η (tenShift c η l M) ℓ₀)) D (polarPoint η ℓ₀) →
      D (tenFlow c η l M (polarPoint η ℓ₀)) = tenFlow c η l M (polarPoint η ℓ₀) ∧
      (∃ β : ℝ, D (polarPoint η ℓ₀) =
        μ • polarPoint η ℓ₀ + β • tenFlow c η l M (polarPoint η ℓ₀)) ∧
      (∀ v, D v 2 = v 2 * Real.exp
        (∫ t in (0)..(returnTime (8 / 10 * c) η (tenShift c η l M) ℓ₀),
          fderiv ℝ (tenFlow c η l M) (Φ t (polarPoint η ℓ₀)) verticalDir 2)) ∧
      LinearMap.charpoly (D : Coord →ₗ[ℝ] Coord) = (X - C 1) * ((X - C μ) *
        (X - C (Real.exp (∫ t in (0)..(returnTime (8 / 10 * c) η (tenShift c η l M) ℓ₀),
          fderiv ℝ (tenFlow c η l M) (Φ t (polarPoint η ℓ₀)) verticalDir 2))))
```

### `tenloss_hyperbolic`

**Theorem 1(3), the ten-loss orbit with hyperbolicity in the spectrum form.** Main statement. For every cap c > 0, 0 < η ≤ 10⁻¹⁰, every λ and every M ≥ `tenThreshold c η l`, the ten-loss flow has a periodic solution γ in the annulus with minimal period T that is a `HyperbolicAttractingOrbit`, with γ(0) = η e^{ℓ₀} p(0) for the fixed point ℓ₀ of the shifted one-turn map, strictly inside the strip, and T = `returnTime (8 / 10 * c) η (tenShift c η l M) ℓ₀`. The neighbourhood N = {η/5 ≤ ‖x′‖, ‖x‖ ≤ η, |x₃| ≤ η³/1000} contains a tube of positive radius around the orbit, and every solution starting in N comes within (η log 5 + 2|x₃(0)|) exp(−η²(8/10)ct/600) of the orbit. For every flow Φ of the field G, every derivative D of the time-T map at γ(0) fixes the field vector, maps γ(0) to μγ(0) plus a multiple of the field vector, multiplies the third coordinate by ν = exp(∫₀ᵀ (DG(γ(t))e₃)₃ dt), and has characteristic polynomial (X − 1)(X − μ)(X − ν), where μ is the derivative of the shifted one-turn map at ℓ₀; both μ and ν lie in (0, 1). Differences from the paper: items (ii), (iii) and (v) of the section introduction.

```lean
theorem tenloss_hyperbolic {c η l M : ℝ} (hc0 : 0 < c) (hη : 0 < η) (hc : η ≤ cap)
    (hM : tenThreshold c η l ≤ M) :
    ∃ γ : ℝ → Coord, ∃ T > 0, HyperbolicAttractingOrbit (tenFlow c η l M) γ T ∧
      (∀ t, γ t ∈ planarAnnulus η) ∧
      (∃ ρ > 0, ∀ x : Coord, (∃ s, length3 (x - γ s) ≤ ρ) → x ∈ nearAnnulus η) ∧
      (∀ δ : ℝ → Coord, (∀ t, HasDerivAt δ (tenFlow c η l M (δ t)) t) →
        δ 0 ∈ nearAnnulus η → ∀ t, 0 ≤ t → ∃ s, length3 (δ t - γ s) ≤
          (η * Real.log 5 + 2 * |δ 0 2|) * Real.exp (-(η ^ 2 * (8 / 10 * c) * t / 600))) ∧
      ∃ ℓ₀ ∈ Ioo (-Real.log 5) 0, shiftTurn η (tenShift c η l M) ℓ₀ = ℓ₀ ∧
        γ 0 = polarPoint η ℓ₀ ∧ T = returnTime (8 / 10 * c) η (tenShift c η l M) ℓ₀ ∧
        ∃ μ : ℝ, HasDerivAt (shiftTurn η (tenShift c η l M)) μ ℓ₀ ∧ 0 < μ ∧ μ < 1 ∧
        0 < Real.exp (∫ t in (0)..T, fderiv ℝ (tenFlow c η l M) (γ t) verticalDir 2) ∧
        Real.exp (∫ t in (0)..T, fderiv ℝ (tenFlow c η l M) (γ t) verticalDir 2) < 1 ∧
        ∀ Φ : ℝ → Coord → Coord, (∀ x, Φ 0 x = x) →
          (∀ t x, HasDerivAt (fun s => Φ s x) (tenFlow c η l M (Φ t x)) t) →
          ∀ D : Coord →L[ℝ] Coord, HasFDerivAt (Φ T) D (γ 0) →
            D (tenFlow c η l M (γ 0)) = tenFlow c η l M (γ 0) ∧
            (∃ β : ℝ, D (γ 0) = μ • γ 0 + β • tenFlow c η l M (γ 0)) ∧
            (∀ v, D v 2 = v 2 *
              Real.exp (∫ t in (0)..T, fderiv ℝ (tenFlow c η l M) (γ t) verticalDir 2)) ∧
            LinearMap.charpoly (D : Coord →ₗ[ℝ] Coord) = (X - C 1) * ((X - C μ) * (X - C
              (Real.exp (∫ t in (0)..T, fderiv ℝ (tenFlow c η l M) (γ t) verticalDir 2))))
```

### `ten_orbit_hyperbolic`

**Hyperbolic orbit for the ten losses on ℝ³.** For the ten losses (the eight losses `eightU`, `eightA` and the pair ½vᵀB_bal v ± Mv₃ with B_bal = `tenB c η l`) and M ≥ `tenThreshold c η l`, the field of equation (1) with equal weights 1/10 has a periodic orbit γ with minimal period T that is both an `AttractingPeriodicOrbit` and a `HyperbolicAttractingOrbit`, with γ(0) = η e^{ℓ₀} p(0) for the fixed point ℓ₀ of the shifted one-turn map. For every flow Φ of the field every derivative D of the time-T map at γ(0) has characteristic polynomial (X − 1)(X − μ)(X − ν), where μ ∈ (0, 1) is the derivative of the shifted one-turn map at ℓ₀ and ν = exp(∫₀ᵀ (DG(γ(t))e₃)₃ dt) ∈ (0, 1), G the ten-loss field in coordinates.

```lean
theorem ten_orbit_hyperbolic {c η l M : ℝ} (hc : 0 < c) (hη : 0 < η) (hcap : η ≤ cap)
    (hM : tenThreshold c η l ≤ M) :
    ∃ γ T, AttractingPeriodicOrbit (clippedFlow c
        (Sum.elim (fun i => quadraticLoss (eightU c i) (eightA c η i))
          (fun j => quadraticLoss (![M, -M] j • EuclideanSpace.single 2 1) (tenB c η l)))) γ T ∧
      HyperbolicAttractingOrbit (clippedFlow c
        (Sum.elim (fun i => quadraticLoss (eightU c i) (eightA c η i))
          (fun j => quadraticLoss (![M, -M] j • EuclideanSpace.single 2 1) (tenB c η l)))) γ T ∧
      ∃ ℓ₀ μ ν : ℝ, shiftTurn η (tenShift c η l M) ℓ₀ = ℓ₀ ∧ γ 0 = toLp 2 (polarPoint η ℓ₀) ∧
        HasDerivAt (shiftTurn η (tenShift c η l M)) μ ℓ₀ ∧ 0 < μ ∧ μ < 1 ∧
        ν = Real.exp (∫ t in (0)..T, fderiv ℝ (tenFlow c η l M) (ofLp (γ t)) verticalDir 2) ∧
        0 < ν ∧ ν < 1 ∧
        ∀ Φ : ℝ → V ℝ → V ℝ, (∀ x, Φ 0 x = x) →
          (∀ t x, HasDerivAt (fun s => Φ s x) (clippedFlow c
            (Sum.elim (fun i => quadraticLoss (eightU c i) (eightA c η i))
              (fun j => quadraticLoss (![M, -M] j • EuclideanSpace.single 2 1) (tenB c η l)))
                (Φ t x)) t) →
          ∀ D : V ℝ →L[ℝ] V ℝ, HasFDerivAt (Φ T) D (γ 0) →
            LinearMap.charpoly (D : V ℝ →ₗ[ℝ] V ℝ) = (X - C 1) * ((X - C μ) * (X - C ν))
```

### `mean_isotropy_three_hyperbolic`

**Theorem 1(3) in dimension three with hyperbolicity in the spectrum form.** Main statement. For every B > K = 5 + 4√2 and every cap c > 0 there are eight losses (uᵢ, Aᵢ) with the conjuncts of `sharpness_three_hyperbolic` and λ₀ such that for every λ > λ₀ (written `l`), with H̄ = (1/8)∑ᵢ Aᵢ and B_bal = 5λI − 4H̄ (`balanceOp`), there is M for which the ten losses f indexed by Fin 8 ⊕ Fin 2 (the eight fᵢ and v ↦ ±Mv₃ + ½⟨v, B_bal v⟩) have all the conjuncts of `mean_isotropy_three`, and the orbit conjunct is strengthened: the field of equation (1) with equal weights 1/10 has a periodic orbit γ with minimal period T that is both an `AttractingPeriodicOrbit` and a `HyperbolicAttractingOrbit`. With η = `etaFor B`, γ(0) = η e^{ℓ₀} p(0) for the fixed point ℓ₀ of the shifted one-turn map (κ = `tenShift c η l M`), and for every flow Φ of the field every derivative D of the time-T map at γ(0) has characteristic polynomial (X − 1)(X − μ)(X − ν), where μ ∈ (0, 1) is the derivative of the shifted one-turn map at ℓ₀ and ν = exp(∫₀ᵀ (DG(γ(t))e₃)₃ dt) ∈ (0, 1), with G = `tenFlow c η l M`. The witnesses are as in `mean_isotropy_three` (λ₀ from condition (balance), M = `tenThreshold c (etaFor B) l`). Differences from the paper: items (ii), (iii) and (v) of the section introduction, and items (iii) to (vi) of the section [Theorem 1(2) and 1(3) as single statements](#theorem-12-and-13-as-single-statements).

```lean
theorem mean_isotropy_three_hyperbolic {B c : ℝ} (hB : K < B) (hc : 0 < c) :
    ∃ (u : Fin 8 → V ℝ) (A : Fin 8 → V ℝ →L[ℝ] V ℝ),
      (∀ i, IsSelfAdjoint (A i) ∧
        ∀ x, fderiv ℝ (_root_.gradient (quadraticLoss (u i) (A i))) x = A i) ∧
      (∃ m > 0, ∀ i, StrongConvexOn univ m (quadraticLoss (u i) (A i))) ∧
      (∀ i μ, Module.End.HasEigenvalue (A i : V ℝ →ₗ[ℝ] V ℝ) μ → 0 < μ) ∧
      (∀ i μ ν, Module.End.HasEigenvalue (A i : V ℝ →ₗ[ℝ] V ℝ) μ →
        Module.End.HasEigenvalue (A i : V ℝ →ₗ[ℝ] V ℝ) ν → μ < B * ν) ∧
      (∃ γ T, AttractingPeriodicOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T ∧
        HyperbolicAttractingOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T ∧
        ∃ ℓ₀ μ ν : ℝ, oneTurn (etaFor B) ℓ₀ = ℓ₀ ∧ γ 0 = toLp 2 (polarPoint (etaFor B) ℓ₀) ∧
          HasDerivAt (oneTurn (etaFor B)) μ ℓ₀ ∧ 0 < μ ∧ μ < 1 ∧
          ν = Real.exp (-(c * ∫ t in (0)..T, verticalRate (etaFor B) (ofLp (γ t)))) ∧
          0 < ν ∧ ν < 1 ∧
          ∀ Φ : ℝ → V ℝ → V ℝ, (∀ x, Φ 0 x = x) →
            (∀ t x, HasDerivAt (fun s => Φ s x)
              (clippedFlow c (fun i => quadraticLoss (u i) (A i)) (Φ t x)) t) →
            ∀ D : V ℝ →L[ℝ] V ℝ, HasFDerivAt (Φ T) D (γ 0) →
              LinearMap.charpoly (D : V ℝ →ₗ[ℝ] V ℝ) = (X - C 1) * ((X - C μ) * (X - C ν))) ∧
      (∃ x₀, (∀ x, x ≠ x₀ → (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x₀ <
          (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x) ∧
        clippedFlow c (fun i => quadraticLoss (u i) (A i)) x₀ = 0) ∧
      ∃ l₀ : ℝ, ∀ l, l₀ < l → ∃ Bbal : V ℝ →L[ℝ] V ℝ,
        Bbal = balanceOp ((1 / 8 : ℝ) • ∑ i, A i) l ∧
        ∃ (M : ℝ) (f : Fin 8 ⊕ Fin 2 → V ℝ → ℝ),
          f = Sum.elim (fun i => quadraticLoss (u i) (A i))
            (fun j => quadraticLoss (![M, -M] j • EuclideanSpace.single 2 1) Bbal) ∧
          IsSelfAdjoint Bbal ∧
          (∀ k x, fderiv ℝ (_root_.gradient (f k)) x = Sum.elim A (fun _ => Bbal) k) ∧
          (∃ m > 0, ∀ k, StrongConvexOn univ m (f k)) ∧
          (∀ μ, Module.End.HasEigenvalue (Bbal : V ℝ →ₗ[ℝ] V ℝ) μ → 0 < μ) ∧
          (∀ μ ν, Module.End.HasEigenvalue (Bbal : V ℝ →ₗ[ℝ] V ℝ) μ →
            Module.End.HasEigenvalue (Bbal : V ℝ →ₗ[ℝ] V ℝ) ν → μ < B * ν) ∧
          (1 / 10 : ℝ) • (∑ i, A i + (2 : ℝ) • Bbal) = l • ContinuousLinearMap.id ℝ (V ℝ) ∧
          (∃ γ T, AttractingPeriodicOrbit (clippedFlow c f) γ T ∧
            HyperbolicAttractingOrbit (clippedFlow c f) γ T ∧
            ∃ ℓ₀ μ ν : ℝ, shiftTurn (etaFor B) (tenShift c (etaFor B) l M) ℓ₀ = ℓ₀ ∧
              γ 0 = toLp 2 (polarPoint (etaFor B) ℓ₀) ∧
              HasDerivAt (shiftTurn (etaFor B) (tenShift c (etaFor B) l M)) μ ℓ₀ ∧
              0 < μ ∧ μ < 1 ∧
              ν = Real.exp (∫ t in (0)..T,
                fderiv ℝ (tenFlow c (etaFor B) l M) (ofLp (γ t)) verticalDir 2) ∧
              0 < ν ∧ ν < 1 ∧
              ∀ Φ : ℝ → V ℝ → V ℝ, (∀ x, Φ 0 x = x) →
                (∀ t x, HasDerivAt (fun s => Φ s x) (clippedFlow c f (Φ t x)) t) →
                ∀ D : V ℝ →L[ℝ] V ℝ, HasFDerivAt (Φ T) D (γ 0) →
                  LinearMap.charpoly (D : V ℝ →ₗ[ℝ] V ℝ) =
                    (X - C 1) * ((X - C μ) * (X - C ν))) ∧
          ∃ x₀, (∀ x, x ≠ x₀ → (1 / 10 : ℝ) * ∑ k, f k x₀ < (1 / 10 : ℝ) * ∑ k, f k x) ∧
            clippedFlow c f x₀ = 0
```

## The spectrum with an added symmetric block

[Clipping.BlockSpectrum](Clipping/BlockSpectrum.lean)

This module contains no clipping. It treats a globally Lipschitz field F on the product X × Z with the 2-norm (`WithLp 2 (X × Z)`), with global flow Φ, under two structural hypotheses: F(x, 0) = (G(x), 0) for a field G on X, and F commutes with id × R for every linear isometry R of Z, that is F(w₁, R w₂) = (F(w)₁, R F(w)₂). It computes the Fréchet derivative Dt of the time-T map Φ T at a point (x₀, 0): Dt(v, 0) = (D v, 0), where D is the derivative at x₀ of the time-T map of a flow of G, and Dt(0, ζ) = (0, lam·ζ) for one real number lam. So Dt is the block diagonal map `blockMap D (lam • id)`, where the definition `blockMap D A` is the continuous linear map (x, z) ↦ (D x, A z) on X × Z. Hence the characteristic polynomial of Dt is the one of D times (X − lam)^(dim Z). A bound ‖(Φ T w)₂‖ ≤ θ‖w₂‖ for w near (x₀, 0) gives |lam| ≤ θ, and with θ < 1 a hyperbolic attracting periodic orbit of G in the sense of `HyperbolicAttractingOrbit` gives one of F. The mixed blocks vanish because Dt commutes with id × (−1), and the block on Z is a scalar because it commutes with every reflection of Z. The case Z = 0 is included. X and Z are real inner product spaces; finite dimension is assumed only where a characteristic polynomial appears. In the Lean headers `X` is the space and the polynomial variable is written `Polynomial.X`. The binders below belong to the two consecutive sections of the module (scalar maps on Z, block maps and flows on X × Z); each header uses only the binders of its own section. No statement is conditional.

```lean
-- Clipping.BlockSpectrum
variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
variable {X Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

def blockMap (D : X →L[ℝ] X) (A : Z →L[ℝ] Z) : WithLp 2 (X × Z) →L[ℝ] WithLp 2 (X × Z) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ X Z).symm : X × Z →L[ℝ] WithLp 2 (X × Z)) ∘L
    D.prodMap A ∘L
      ((WithLp.prodContinuousLinearEquiv 2 ℝ X Z : WithLp 2 (X × Z) ≃L[ℝ] X × Z) :
        WithLp 2 (X × Z) →L[ℝ] X × Z)
```

### `commute_isometry_scalar`

**Auxiliary, Section 3.4 (the added block along the orbit).** A continuous linear map B of a real inner product space Z that commutes with every linear isometry of Z is a scalar multiple of the identity. The reflection in the line of a unit vector u fixes B u, so B u = lam·u, and a reflection that maps u to any other unit vector carries this to that vector. No dimension hypothesis; for Z = 0 the scalar is 0.

```lean
theorem commute_isometry_scalar (B : Z →L[ℝ] Z)
    (hB : ∀ (R : Z ≃ₗᵢ[ℝ] Z) (ζ : Z), B (R ζ) = R (B ζ)) : ∃ lam : ℝ, ∀ ζ, B ζ = lam • ζ
```

### `scalar_charpoly`

**Auxiliary, Section 3.4 (the added block along the orbit).** The characteristic polynomial of multiplication by lam on a finite-dimensional real space Z is (X − lam)^(dim Z).

```lean
theorem scalar_charpoly [FiniteDimensional ℝ Z] (lam : ℝ) :
    LinearMap.charpoly ((lam • ContinuousLinearMap.id ℝ Z : Z →L[ℝ] Z) : Z →ₗ[ℝ] Z) =
      (Polynomial.X - C lam) ^ Module.finrank ℝ Z
```

### `blockMap_apply`

**Auxiliary, Section 3.4 (the mixed blocks vanish).** The block diagonal map sends w to (D w₁, A w₂).

```lean
theorem blockMap_apply (D : X →L[ℝ] X) (A : Z →L[ℝ] Z) (w : WithLp 2 (X × Z)) :
    blockMap D A w = toLp 2 (D w.fst, A w.snd)
```

### `blockMap_charpoly`

**Auxiliary, Section 3.4 (the mixed blocks vanish).** The characteristic polynomial of a block diagonal map on X × Z is the product of the characteristic polynomials of its two blocks. X and Z are finite-dimensional.

```lean
theorem blockMap_charpoly [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z] (D : X →L[ℝ] X)
    (A : Z →L[ℝ] Z) :
    LinearMap.charpoly (blockMap D A : WithLp 2 (X × Z) →ₗ[ℝ] WithLp 2 (X × Z)) =
      LinearMap.charpoly (D : X →ₗ[ℝ] X) * LinearMap.charpoly (A : Z →ₗ[ℝ] Z)
```

### `block_flow_fst`

**Auxiliary, Section 3.4 (the original subspace is invariant).** If F is globally Lipschitz on X × Z and F(x, 0) = (G(x), 0) for all x, then Φ t (x, 0) = (Ψ t x, 0) for every flow Φ of F, every flow Ψ of G and all real t. No Lipschitz bound on G is assumed.

```lean
theorem block_flow_fst {F : WithLp 2 (X × Z) → WithLp 2 (X × Z)} {K : ℝ≥0}
    (hF : LipschitzWith K F) {Φ : ℝ → WithLp 2 (X × Z) → WithLp 2 (X × Z)}
    (hΦ : ∀ t w, HasDerivAt (fun s => Φ s w) (F (Φ t w)) t) (hΦ0 : ∀ w, Φ 0 w = w)
    {G : X → X} {Ψ : ℝ → X → X} (hΨ : ∀ t x, HasDerivAt (fun s => Ψ s x) (G (Ψ t x)) t)
    (hΨ0 : ∀ x, Ψ 0 x = x) (hF0 : ∀ x, F (toLp 2 (x, 0)) = toLp 2 (G x, 0)) (t : ℝ) (x : X) :
    Φ t (toLp 2 (x, 0)) = toLp 2 (Ψ t x, 0)
```

### `block_flow_isometry`

**Auxiliary, Section 3.4 (the added block along the orbit).** If the globally Lipschitz field F commutes with id × R for a linear isometry R of Z, then so does its flow: Φ t (w₁, R w₂) = ((Φ t w)₁, R (Φ t w)₂) for all real t. Both sides solve the same equation with the same initial value.

```lean
theorem block_flow_isometry {F : WithLp 2 (X × Z) → WithLp 2 (X × Z)} {K : ℝ≥0}
    (hF : LipschitzWith K F) {Φ : ℝ → WithLp 2 (X × Z) → WithLp 2 (X × Z)}
    (hΦ : ∀ t w, HasDerivAt (fun s => Φ s w) (F (Φ t w)) t) (hΦ0 : ∀ w, Φ 0 w = w)
    (R : Z ≃ₗᵢ[ℝ] Z)
    (hsym : ∀ w : WithLp 2 (X × Z),
      F (toLp 2 (w.fst, R w.snd)) = toLp 2 ((F w).fst, R (F w).snd))
    (t : ℝ) (w : WithLp 2 (X × Z)) :
    Φ t (toLp 2 (w.fst, R w.snd)) = toLp 2 ((Φ t w).fst, R (Φ t w).snd)
```

### `block_fderiv_isometry`

**Auxiliary, Section 3.4 (the mixed blocks vanish).** If F commutes with id × R for a linear isometry R of Z and the time-T map Φ T has Fréchet derivative Dt at (x₀, 0), a fixed point of id × R, then Dt commutes with id × R: Dt(u₁, R u₂) = ((Dt u)₁, R (Dt u)₂).

```lean
theorem block_fderiv_isometry {F : WithLp 2 (X × Z) → WithLp 2 (X × Z)} {K : ℝ≥0}
    (hF : LipschitzWith K F) {Φ : ℝ → WithLp 2 (X × Z) → WithLp 2 (X × Z)}
    (hΦ : ∀ t w, HasDerivAt (fun s => Φ s w) (F (Φ t w)) t) (hΦ0 : ∀ w, Φ 0 w = w)
    (R : Z ≃ₗᵢ[ℝ] Z)
    (hsym : ∀ w : WithLp 2 (X × Z),
      F (toLp 2 (w.fst, R w.snd)) = toLp 2 ((F w).fst, R (F w).snd))
    {x₀ : X} {T : ℝ} {Dt : WithLp 2 (X × Z) →L[ℝ] WithLp 2 (X × Z)}
    (hDt : HasFDerivAt (Φ T) Dt (toLp 2 (x₀, 0))) (u : WithLp 2 (X × Z)) :
    Dt (toLp 2 (u.fst, R u.snd)) = toLp 2 ((Dt u).fst, R (Dt u).snd)
```

### `block_fderiv_fst`

**Auxiliary, Section 3.4 (the original subspace is invariant).** If F(x, 0) = (G(x), 0) for all x and the time-T maps of flows Φ of F and Ψ of G have Fréchet derivatives Dt at (x₀, 0) and D at x₀, then Dt(v, 0) = (D v, 0) for every v in X.

```lean
theorem block_fderiv_fst {F : WithLp 2 (X × Z) → WithLp 2 (X × Z)} {K : ℝ≥0}
    (hF : LipschitzWith K F) {Φ : ℝ → WithLp 2 (X × Z) → WithLp 2 (X × Z)}
    (hΦ : ∀ t w, HasDerivAt (fun s => Φ s w) (F (Φ t w)) t) (hΦ0 : ∀ w, Φ 0 w = w)
    {G : X → X} {Ψ : ℝ → X → X} (hΨ : ∀ t x, HasDerivAt (fun s => Ψ s x) (G (Ψ t x)) t)
    (hΨ0 : ∀ x, Ψ 0 x = x) (hF0 : ∀ x, F (toLp 2 (x, 0)) = toLp 2 (G x, 0))
    {x₀ : X} {T : ℝ} {D : X →L[ℝ] X} (hD : HasFDerivAt (Ψ T) D x₀)
    {Dt : WithLp 2 (X × Z) →L[ℝ] WithLp 2 (X × Z)}
    (hDt : HasFDerivAt (Φ T) Dt (toLp 2 (x₀, 0))) (v : X) :
    Dt (toLp 2 (v, 0)) = toLp 2 (D v, 0)
```

### `block_spectrum`

**Section 3.4, the spectrum of the time-T map with the added block.** Let F be globally Lipschitz on X × Z with flow Φ, with F(x, 0) = (G(x), 0) and F commuting with id × R for every linear isometry R of Z. Let Ψ be a flow of G, let the time-T maps Ψ T and Φ T have Fréchet derivatives D at x₀ and Dt at (x₀, 0), and let ‖(Φ T w)₂‖ ≤ θ‖w₂‖ for all w near (x₀, 0), with θ ≥ 0. Then there is a real lam with |lam| ≤ θ such that Dt(v, 0) = (D v, 0), Dt(0, ζ) = (0, lam·ζ), and the characteristic polynomial of Dt equals the one of D times (X − lam)^(dim Z). X and Z are finite-dimensional; Z = 0 is allowed.

```lean
theorem block_spectrum [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z]
    {F : WithLp 2 (X × Z) → WithLp 2 (X × Z)} {K : ℝ≥0}
    (hF : LipschitzWith K F) {Φ : ℝ → WithLp 2 (X × Z) → WithLp 2 (X × Z)}
    (hΦ : ∀ t w, HasDerivAt (fun s => Φ s w) (F (Φ t w)) t) (hΦ0 : ∀ w, Φ 0 w = w)
    {G : X → X} {Ψ : ℝ → X → X} (hΨ : ∀ t x, HasDerivAt (fun s => Ψ s x) (G (Ψ t x)) t)
    (hΨ0 : ∀ x, Ψ 0 x = x) (hF0 : ∀ x, F (toLp 2 (x, 0)) = toLp 2 (G x, 0))
    (hsym : ∀ (R : Z ≃ₗᵢ[ℝ] Z) (w : WithLp 2 (X × Z)),
      F (toLp 2 (w.fst, R w.snd)) = toLp 2 ((F w).fst, R (F w).snd))
    {x₀ : X} {T : ℝ} {D : X →L[ℝ] X} (hD : HasFDerivAt (Ψ T) D x₀)
    {Dt : WithLp 2 (X × Z) →L[ℝ] WithLp 2 (X × Z)}
    (hDt : HasFDerivAt (Φ T) Dt (toLp 2 (x₀, 0))) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hdec : ∀ᶠ w in 𝓝 (toLp 2 (x₀, (0 : Z))), ‖(Φ T w).snd‖ ≤ θ * ‖w.snd‖) :
    ∃ lam : ℝ, |lam| ≤ θ ∧ (∀ v, Dt (toLp 2 (v, 0)) = toLp 2 (D v, 0)) ∧
      (∀ ζ, Dt (toLp 2 (0, ζ)) = toLp 2 (0, lam • ζ)) ∧
      LinearMap.charpoly (Dt : WithLp 2 (X × Z) →ₗ[ℝ] WithLp 2 (X × Z)) =
        LinearMap.charpoly (D : X →ₗ[ℝ] X) * (Polynomial.X - C lam) ^ Module.finrank ℝ Z
```

### `block_hyperbolic`

**Section 3.4, hyperbolicity with the added block.** Let F be globally Lipschitz on X × Z with flow Φ, with F(x, 0) = (G(x), 0) and F commuting with id × R for every linear isometry R of Z. Let γ be a hyperbolic attracting periodic orbit of G with period T in the sense of `HyperbolicAttractingOrbit`, let Φ T be differentiable at (γ(0), 0), and let ‖(Φ T w)₂‖ ≤ θ‖w₂‖ for all w near (γ(0), 0), with 0 ≤ θ < 1. Then t ↦ (γ(t), 0) is a hyperbolic attracting periodic orbit of F with period T: the derivative of Φ T at (γ(0), 0) has characteristic polynomial (X − 1)·q·(X − lam)^(dim Z) with |lam| ≤ θ, where (X − 1)·q is the polynomial of the orbit of G. The flow of G and its derivative are the ones contained in the hypothesis on γ; no Lipschitz bound on G is assumed.

```lean
theorem block_hyperbolic [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z]
    {F : WithLp 2 (X × Z) → WithLp 2 (X × Z)} {K : ℝ≥0}
    (hF : LipschitzWith K F) {Φ : ℝ → WithLp 2 (X × Z) → WithLp 2 (X × Z)}
    (hΦ : ∀ t w, HasDerivAt (fun s => Φ s w) (F (Φ t w)) t) (hΦ0 : ∀ w, Φ 0 w = w)
    {G : X → X} (hF0 : ∀ x, F (toLp 2 (x, 0)) = toLp 2 (G x, 0))
    (hsym : ∀ (R : Z ≃ₗᵢ[ℝ] Z) (w : WithLp 2 (X × Z)),
      F (toLp 2 (w.fst, R w.snd)) = toLp 2 ((F w).fst, R (F w).snd))
    {γ : ℝ → X} {T : ℝ} (horb : HyperbolicAttractingOrbit G γ T)
    (hdiff : DifferentiableAt ℝ (Φ T) (toLp 2 (γ 0, 0))) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1)
    (hdec : ∀ᶠ w in 𝓝 (toLp 2 (γ 0, (0 : Z))), ‖(Φ T w).snd‖ ≤ θ * ‖w.snd‖) :
    HyperbolicAttractingOrbit F (fun t => toLp 2 (γ t, (0 : Z))) T
```

## Hyperbolicity in dimensions above three

[Clipping.HyperbolicDim](Clipping/HyperbolicDim.lean), [Clipping.HyperbolicDimTen](Clipping/HyperbolicDimTen.lean)

Theorem 1(2) and Theorem 1(3) in every dimension at least three with hyperbolicity in the spectrum form of section [Hyperbolicity in the spectrum form](#hyperbolicity-in-the-spectrum-form). `sharpness_hyperbolic`, for every finite-dimensional real inner product space E with 3 ≤ dim E, and `sharpness_euclidean_hyperbolic`, on ℝ^d for every d ≥ 3, have the conjuncts of `sharpness` and `sharpness_euclidean` with the orbit conjunct strengthened: one periodic orbit γ with period T is both an `AttractingPeriodicOrbit` and a `HyperbolicAttractingOrbit` of the field of equation (1). `mean_isotropy_hyperbolic` and `mean_isotropy_euclidean_hyperbolic` have the conjuncts of `mean_isotropy` and `mean_isotropy_euclidean` with both orbit conjuncts, for the eight losses and for the ten losses, strengthened in the same way. The losses are those of `sharpness` and `mean_isotropy`: the losses of dimension three with the identity block appended on Z (κ = 2c for the eight losses and κ = 5λ − 8c for the added pair), written on E by a linear isometry. The proof applies `block_hyperbolic` of Clipping.BlockSpectrum, a general theorem with no clipping-specific content: if F on X × Z (2-norm, X and Z finite-dimensional) is globally Lipschitz with flow Φ, F(x, 0) = (G(x), 0), F commutes with id × R for every linear isometry R of Z onto Z, γ is a hyperbolic attracting periodic orbit of G with period T, Φ T is differentiable at (γ(0), 0), and ‖(Φ T w)₂‖ ≤ θ‖w₂‖ for w near (γ(0), 0) with 0 ≤ θ < 1, then t ↦ (γ(t), 0) is a hyperbolic attracting periodic orbit of F with period T. This section checks these hypotheses for the field of equation (1) of the extended quadratic losses (x, z) ↦ ⟨uᵢ, x⟩ + ½⟨x, Aᵢx⟩ + ½κᵢ‖z‖² with κᵢ > 0 (`model_hyperbolic`). The identity F(x, 0) = (G(x), 0) is `model_flow_zero`. The symmetry is `model_flow_isometry`: the extended gradient at (x, Rz) is (uᵢ + Aᵢx, κᵢRz), which has the same norm as (uᵢ + Aᵢx, κᵢz), so the clipping factors agree. Differentiability of the time-T map at (γ(0), 0) is `model_time_map`, through `ball_flow_hasFDerivAt` on the ball ‖w‖ < R of X × Z: the solution through (γ(0), 0) is (γ(t), 0) by uniqueness of solutions, and the extended field is smooth at every point (x, z) at which all gradients uᵢ + Aᵢx are strictly clipped, ‖uᵢ + Aᵢx‖ > c (`model_flow_contDiffAt`, from `quadratic_flow_contDiffAt` and `clip_contDiffAt`), since the extended gradient has norm at least ‖uᵢ + Aᵢx‖. The decay is `model_decay`: θ = exp(−s₀T), where s₀ > 0 is the lower bound of `model_rate_lower` for the rate σ of `model_flow_snd` on the ball of radius ‖w₀‖ + 1 + cT; this ball contains Φ t w for 0 ≤ t ≤ T and ‖w − w₀‖ < 1 because the field is bounded by c (`clippedFlow_norm_le`, `flow_norm_sub_le`), and `snd_decay` gives the bound. The attraction of the extended orbit is `model_attracting`. For the eight losses every gradient is strictly clipped on ‖x‖ ≤ 2η (`eight_saturated`, from `wide_saturated`), and the three-dimensional orbit lies in ‖x‖ ≤ η (`eight_orbit_ball`: the orbit of `eight_hyperbolic`, which lies in the annulus, written in V ℝ as in `eight_orbit_hyperbolic`), so `model_hyperbolic` applies with r = η and R = 2η (`eight_model_hyperbolic`). For the ten losses with M ≥ `tenThreshold c η l` every gradient is strictly clipped on ‖x‖ ≤ 2η as well (`ten_saturated`: the eight gradients by `eight_saturated`, the pair B_bal x ± Me₃ by `pair_saturated`, since M ≥ c + ‖B_bal‖(η + 1) + 1 and 2η ≤ η + 1), the orbit of `tenloss_hyperbolic` lies in ‖x‖ ≤ η (`ten_orbit_ball`), and all coefficients `tenKappa c l` are positive for λ above the threshold λ₀ of `mean_isotropy`, so `model_hyperbolic` applies again (`ten_model_hyperbolic`). The orbit on E is the pull-back by the isometry L (`attracting_conj`, and `hyperbolic_conj` from `hyperbolic_map`). The statements differ from the paper as follows. (i) The conclusion is the definition: the characteristic polynomial of the derivative of the time-T map at γ(0) is (X − 1)q with all complex roots of q in the open unit disc. The factorization (X − 1)(X − μ)(X − ν)(X − λ)^(d − 3) and the identification of λ with the paper's multiplier exp(−∫₀ᵀ σ(γ(t), 0) dt) of the added coordinates are proved below in `added_cycle`, `eight_factored` and `ten_factored`. Inside `block_hyperbolic` the polynomial is q₃(X − λ)^(d − 3), with (X − 1)q₃ the polynomial of the three-dimensional orbit and some real λ with |λ| ≤ θ (`block_spectrum`). (ii) For Theorem 1(3), λ₀ = 4(BM₀ − 2c)/(5(B − 1)) with M₀ = 2c(a² + 3) and M = `tenThreshold c η l` are those of `mean_isotropy` (item (iii) of section [Dimensions above three](#dimensions-above-three)), and the three-dimensional orbit is the one of the direct route (item (v) of section [Hyperbolicity in the spectrum form](#hyperbolicity-in-the-spectrum-form)). (iii) As in section [Dimensions above three](#dimensions-above-three), the losses on E are the model losses conjugated by an isometry L that the statement does not specify, the linear terms of the added pair are ±Me for the unit vector e = L⁻¹(e₃, 0) (±Mx₃ on ℝ^d), the eight linear terms and Hessians on ℝ^d are existential, and the theorems include dim E = 3. (iv) The theorems of this section import Clipping.BlockSpectrum and, through Clipping.HyperbolicTen, Clipping.ODELocal. No statement is conditional.

```lean
-- Clipping.HyperbolicDim
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {X Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
-- Clipping.HyperbolicDimTen
variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
```

### `clip_contDiffAt`

**Auxiliary.** The clipping rule is smooth at every g with ‖g‖ > c > 0, where C_c(g) = cg/‖g‖ on a neighbourhood of g.

```lean
theorem clip_contDiffAt {n : WithTop ℕ∞} {c : ℝ} (hc : 0 < c) {g : E} (h : c < ‖g‖) :
    ContDiffAt ℝ n (clip c) g
```

### `quadratic_flow_contDiffAt`

**Auxiliary.** The field of equation (1) for quadratic losses with self-adjoint Hessians is smooth at every point w at which all gradients uᵢ + Aᵢw are strictly clipped, ‖uᵢ + Aᵢw‖ > c.

```lean
theorem quadratic_flow_contDiffAt [CompleteSpace E] {n : WithTop ℕ∞} {ι : Type*} [Fintype ι]
    {c : ℝ} (hc : 0 < c) {u : ι → E} {A : ι → E →L[ℝ] E} (hA : ∀ i, IsSelfAdjoint (A i))
    {w : E} (hw : ∀ i, c < ‖u i + A i w‖) :
    ContDiffAt ℝ n (clippedFlow c fun i => quadraticLoss (u i) (A i)) w
```

### `clippedFlow_norm_le`

**Auxiliary.** The field of equation (1) is bounded by the cap: ‖G(w)‖ ≤ c.

```lean
theorem clippedFlow_norm_le [CompleteSpace E] {ι : Type*} [Fintype ι] [Nonempty ι] {c : ℝ}
    (hc : 0 < c) (f : ι → E → ℝ) (w : E) : ‖clippedFlow c f w‖ ≤ c
```

### `flow_norm_sub_le`

**Auxiliary.** Along a flow of a field bounded by c, ‖Φ t w − w‖ ≤ ct for t ≥ 0.

```lean
theorem flow_norm_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → E}
    {c : ℝ} (hF : ∀ w, ‖F w‖ ≤ c) {Φ : ℝ → E → E}
    (hΦ : ∀ t w, HasDerivAt (fun s => Φ s w) (F (Φ t w)) t) (h0 : ∀ w, Φ 0 w = w) (w : E)
    {t : ℝ} (ht : 0 ≤ t) : ‖Φ t w - w‖ ≤ c * t
```

### `norm_toLp_isometry`

**Auxiliary.** A linear isometry R of Z onto Z does not change the 2-norm on X × Z: ‖(x, Rz)‖ = ‖(x, z)‖.

```lean
theorem norm_toLp_isometry (R : Z ≃ₗᵢ[ℝ] Z) (x : X) (z : Z) :
    ‖toLp 2 (x, R z)‖ = ‖toLp 2 (x, z)‖
```

### `model_flow_isometry`

**Section 3.4, symmetry of the identity block.** For every linear isometry R of Z onto Z the field of equation (1) for the extended losses `quadraticLoss (uᵢ, 0) (Aᵢ ⊕ κᵢI)` commutes with id × R: F(x, Rz) = (F(x, z)₁, RF(x, z)₂).

```lean
theorem model_flow_isometry {ι : Type*} [Fintype ι] (c : ℝ) {u : ι → X} {A : ι → X →L[ℝ] X}
    (hA : ∀ i, IsSelfAdjoint (A i)) (κ : ι → ℝ) (R : Z ≃ₗᵢ[ℝ] Z) (w : WithLp 2 (X × Z)) :
    clippedFlow c (fun i => quadraticLoss (toLp 2 (u i, (0 : Z))) (blockOp (A i) (κ i)))
        (toLp 2 (w.fst, R w.snd)) =
      toLp 2 ((clippedFlow c (fun i => quadraticLoss (toLp 2 (u i, (0 : Z)))
          (blockOp (A i) (κ i))) w).fst,
        R (clippedFlow c (fun i => quadraticLoss (toLp 2 (u i, (0 : Z)))
          (blockOp (A i) (κ i))) w).snd)
```

### `model_flow_contDiffAt`

**Section 3.4, smoothness near the orbit.** The extended field is smooth at every point (x, z) at which all gradients uᵢ + Aᵢx of the original losses are strictly clipped; then so are the extended gradients (uᵢ + Aᵢx, κᵢz).

```lean
theorem model_flow_contDiffAt {n : WithTop ℕ∞} {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c)
    {u : ι → X} {A : ι → X →L[ℝ] X} (hA : ∀ i, IsSelfAdjoint (A i)) (κ : ι → ℝ)
    {w : WithLp 2 (X × Z)} (hw : ∀ i, c < ‖u i + A i w.fst‖) :
    ContDiffAt ℝ n (clippedFlow c fun i => quadraticLoss (toLp 2 (u i, (0 : Z)))
      (blockOp (A i) (κ i))) w
```

### `model_decay`

**Section 3.4, decay of the added coordinates.** For κᵢ > 0, every flow Φ of the extended field, every point w₀ and every T > 0 there is θ ∈ [0, 1) with ‖(Φ T w)₂‖ ≤ θ‖w₂‖ for all w near w₀. In the proof θ = exp(−s₀T), with s₀ > 0 the lower bound of `model_rate_lower` on the ball of radius ‖w₀‖ + 1 + cT.

```lean
theorem model_decay {ι : Type*} [Fintype ι] [Nonempty ι] {c : ℝ} (hc : 0 < c) {u : ι → X}
    {A : ι → X →L[ℝ] X} (hA : ∀ i, IsSelfAdjoint (A i)) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i)
    {Φ : ℝ → WithLp 2 (X × Z) → WithLp 2 (X × Z)}
    (hΦ : ∀ t w, HasDerivAt (fun s => Φ s w) (clippedFlow c (fun i =>
      quadraticLoss (toLp 2 (u i, (0 : Z))) (blockOp (A i) (κ i))) (Φ t w)) t)
    (hΦ0 : ∀ w, Φ 0 w = w) (w₀ : WithLp 2 (X × Z)) {T : ℝ} (hT : 0 < T) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ᶠ w in 𝓝 w₀, ‖(Φ T w).snd‖ ≤ θ * ‖w.snd‖
```

### `model_time_map`

**Section 3.4, hypotheses of the block theorem.** Let X and Z be finite-dimensional, let γ solve the original equation x′ = G(x), let all gradients uᵢ + Aᵢx be strictly clipped on the ball ‖x‖ < R, and let ‖γ(t)‖ ≤ r < R for 0 ≤ t ≤ T, T > 0. Then for every flow Φ of the extended field (all κᵢ > 0) the time-T map is differentiable at (γ(0), 0), and there is θ ∈ [0, 1) with ‖(Φ T w)₂‖ ≤ θ‖w₂‖ for all w near (γ(0), 0).

```lean
theorem model_time_map [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z] {ι : Type*} [Fintype ι]
    [Nonempty ι] {c : ℝ} (hc : 0 < c) {u : ι → X} {A : ι → X →L[ℝ] X}
    (hA : ∀ i, IsSelfAdjoint (A i)) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i)
    {Φ : ℝ → WithLp 2 (X × Z) → WithLp 2 (X × Z)}
    (hΦ : ∀ t w, HasDerivAt (fun s => Φ s w) (clippedFlow c (fun i =>
      quadraticLoss (toLp 2 (u i, (0 : Z))) (blockOp (A i) (κ i))) (Φ t w)) t)
    (hΦ0 : ∀ w, Φ 0 w = w) {γ : ℝ → X}
    (hγ : ∀ t, HasDerivAt γ (clippedFlow c (fun i => quadraticLoss (u i) (A i)) (γ t)) t)
    {r R T : ℝ} (hr : r < R) (hT : 0 < T) (hsat : ∀ x : X, ‖x‖ < R → ∀ i, c < ‖u i + A i x‖)
    (hball : ∀ t ∈ Icc 0 T, ‖γ t‖ ≤ r) :
    DifferentiableAt ℝ (Φ T) (toLp 2 (γ 0, (0 : Z))) ∧ ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧
      ∀ᶠ w in 𝓝 (toLp 2 (γ 0, (0 : Z))), ‖(Φ T w).snd‖ ≤ θ * ‖w.snd‖
```

### `model_hyperbolic`

**Section 3.4, the extended orbit is hyperbolic.** Let X and Z be finite-dimensional and let γ be both an attracting periodic orbit and a hyperbolic attracting periodic orbit, with period T, of the field of equation (1) for the quadratic losses ⟨uᵢ, x⟩ + ½⟨x, Aᵢx⟩ on X (self-adjoint Aᵢ). Let all gradients uᵢ + Aᵢx be strictly clipped on the ball ‖x‖ < R and let ‖γ(t)‖ ≤ r < R for all t. Then for all κᵢ > 0 the curve t ↦ (γ(t), 0) is both an attracting periodic orbit and a hyperbolic attracting periodic orbit of the field of equation (1) for the extended losses on X × Z (`model_attracting`, `block_hyperbolic`).

```lean
theorem model_hyperbolic [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z] {ι : Type*}
    [Fintype ι] [Nonempty ι] {c : ℝ} (hc : 0 < c) {u : ι → X} {A : ι → X →L[ℝ] X}
    (hA : ∀ i, IsSelfAdjoint (A i)) {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) {γ : ℝ → X} {T : ℝ}
    (hatt : AttractingPeriodicOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T)
    (hhyp : HyperbolicAttractingOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T)
    {r R : ℝ} (hr : r < R) (hsat : ∀ x : X, ‖x‖ < R → ∀ i, c < ‖u i + A i x‖)
    (hball : ∀ t, ‖γ t‖ ≤ r) :
    AttractingPeriodicOrbit (clippedFlow c fun i => quadraticLoss (toLp 2 (u i, (0 : Z)))
        (blockOp (A i) (κ i))) (fun t => toLp 2 (γ t, (0 : Z))) T ∧
      HyperbolicAttractingOrbit (clippedFlow c fun i => quadraticLoss (toLp 2 (u i, (0 : Z)))
        (blockOp (A i) (κ i))) (fun t => toLp 2 (γ t, (0 : Z))) T
```

### `hyperbolic_conj`

**Transport by a linear isometry.** For a linear isometry L of E onto M, a hyperbolic attracting periodic orbit γ of F on M gives the hyperbolic attracting periodic orbit L⁻¹ ∘ γ of the pulled-back field v ↦ L⁻¹F(Lv) (`hyperbolic_map`).

```lean
theorem hyperbolic_conj {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [FiniteDimensional ℝ M] (L : E ≃ₗᵢ[ℝ] M) {F : M → M} {γ : ℝ → M} {T : ℝ}
    (h : HyperbolicAttractingOrbit F γ T) :
    HyperbolicAttractingOrbit (fun v => L.symm (F (L v))) (fun t => L.symm (γ t)) T
```

### `eight_saturated`

**Auxiliary.** On the Euclidean ball ‖v‖ ≤ 2η every gradient uᵢ + Aᵢv of the eight losses (cap c > 0, 0 ≤ η ≤ 10⁻¹⁰) has norm above c (`wide_saturated`).

```lean
theorem eight_saturated {c η : ℝ} (hc : 0 < c) (hη : 0 ≤ η) (hcap : η ≤ cap) (i : Fin 8)
    {v : V ℝ} (hv : ‖v‖ ≤ 2 * η) : c < ‖eightU c i + eightA c η i v‖
```

### `eight_orbit_ball`

**Auxiliary.** The field of equation (1) for the eight losses on ℝ³ has a periodic orbit γ with period T that is both an attracting periodic orbit and a hyperbolic attracting periodic orbit, with ‖γ(t)‖ ≤ η for all t (the orbit of `eight_hyperbolic`, as in `eight_orbit_hyperbolic`).

```lean
theorem eight_orbit_ball {c η : ℝ} (hc : 0 < c) (hη : 0 < η) (hcap : η ≤ cap) :
    ∃ γ T, AttractingPeriodicOrbit
        (clippedFlow c fun i => quadraticLoss (eightU c i) (eightA c η i)) γ T ∧
      HyperbolicAttractingOrbit
        (clippedFlow c fun i => quadraticLoss (eightU c i) (eightA c η i)) γ T ∧
      ∀ t, ‖γ t‖ ≤ η
```

### `eight_model_hyperbolic`

**Hyperbolic orbit for the eight extended losses.** On ℝ³ × Z with Z finite-dimensional, the field of equation (1) for the eight losses (x, z) ↦ ⟨uᵢ, x⟩ + ½⟨x, Aᵢx⟩ + c‖z‖² (Hessian Aᵢ ⊕ 2cI) has a periodic orbit with period T that is both an attracting periodic orbit and a hyperbolic attracting periodic orbit in the spectrum form: the orbit of `eight_orbit_ball` times {0}.

```lean
theorem eight_model_hyperbolic {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] {c η : ℝ} (hc : 0 < c) (hη : 0 < η) (hcap : η ≤ cap) :
    ∃ γ T, AttractingPeriodicOrbit (clippedFlow c fun i =>
        quadraticLoss (toLp 2 (eightU c i, (0 : Z))) (blockOp (eightA c η i) (2 * c))) γ T ∧
      HyperbolicAttractingOrbit (clippedFlow c fun i =>
        quadraticLoss (toLp 2 (eightU c i, (0 : Z))) (blockOp (eightA c η i) (2 * c))) γ T
```

### `sharpness_hyperbolic_of_isometry`

**Theorem 1(2) on E for a given isometry, with hyperbolicity.** For the eight losses `blockU`, `blockA` with η = `etaFor B` and any linear isometry L : E → ℝ³ × Z onto (Z finite-dimensional), the conclusions of `sharpness_of_isometry` hold with the orbit conjunct strengthened: one periodic orbit is both an attracting periodic orbit and a hyperbolic attracting periodic orbit in the spectrum form.

```lean
theorem sharpness_hyperbolic_of_isometry (L : E ≃ₗᵢ[ℝ] WithLp 2 (V ℝ × Z)) {B c : ℝ}
    (hB : K < B) (hc : 0 < c) :
    (∀ i, IsSelfAdjoint (blockA L c (etaFor B) i) ∧ ∀ x, fderiv ℝ (_root_.gradient
      (quadraticLoss (blockU L c i) (blockA L c (etaFor B) i))) x = blockA L c (etaFor B) i) ∧
    (∃ m > 0, ∀ i, StrongConvexOn univ m
      (quadraticLoss (blockU L c i) (blockA L c (etaFor B) i))) ∧
    (∀ i μ, Module.End.HasEigenvalue (blockA L c (etaFor B) i : E →ₗ[ℝ] E) μ → 0 < μ) ∧
    (∀ i μ ν, Module.End.HasEigenvalue (blockA L c (etaFor B) i : E →ₗ[ℝ] E) μ →
      Module.End.HasEigenvalue (blockA L c (etaFor B) i : E →ₗ[ℝ] E) ν → μ < B * ν) ∧
    (∃ γ T, AttractingPeriodicOrbit
        (clippedFlow c fun i => quadraticLoss (blockU L c i) (blockA L c (etaFor B) i)) γ T ∧
      HyperbolicAttractingOrbit
        (clippedFlow c fun i => quadraticLoss (blockU L c i) (blockA L c (etaFor B) i)) γ T) ∧
    ∃ x₀, (∀ x, x ≠ x₀ →
        (1 / 8 : ℝ) * ∑ i, quadraticLoss (blockU L c i) (blockA L c (etaFor B) i) x₀ <
        (1 / 8 : ℝ) * ∑ i, quadraticLoss (blockU L c i) (blockA L c (etaFor B) i) x) ∧
      clippedFlow c (fun i => quadraticLoss (blockU L c i) (blockA L c (etaFor B) i)) x₀ = 0
```

### `sharpness_hyperbolic`

**Theorem 1(2) in every dimension at least three with hyperbolicity in the spectrum form.** Main statement. For every finite-dimensional real inner product space E with dim E ≥ 3, every B > K = 5 + 4√2 and every cap c > 0 there are eight quadratic losses fᵢ(v) = ⟨uᵢ, v⟩ + ½⟨v, Aᵢv⟩ on E with all the properties of `sharpness` (self-adjoint Hessians, strong convexity, positive eigenvalues with condition numbers below B, equilibrium at the strict minimizer of the mean loss), such that the field of equation (1) with equal weights 1/8 has a periodic orbit γ with period T that is both an attracting periodic orbit and a hyperbolic attracting periodic orbit in the spectrum form.

```lean
theorem sharpness_hyperbolic {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : 3 ≤ Module.finrank ℝ E) {B c : ℝ} (hB : K < B) (hc : 0 < c) :
    ∃ (u : Fin 8 → E) (A : Fin 8 → E →L[ℝ] E),
      (∀ i, IsSelfAdjoint (A i) ∧
        ∀ x, fderiv ℝ (_root_.gradient (quadraticLoss (u i) (A i))) x = A i) ∧
      (∃ m > 0, ∀ i, StrongConvexOn univ m (quadraticLoss (u i) (A i))) ∧
      (∀ i μ, Module.End.HasEigenvalue (A i : E →ₗ[ℝ] E) μ → 0 < μ) ∧
      (∀ i μ ν, Module.End.HasEigenvalue (A i : E →ₗ[ℝ] E) μ →
        Module.End.HasEigenvalue (A i : E →ₗ[ℝ] E) ν → μ < B * ν) ∧
      (∃ γ T, AttractingPeriodicOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T ∧
        HyperbolicAttractingOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T) ∧
      ∃ x₀, (∀ x, x ≠ x₀ → (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x₀ <
          (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x) ∧
        clippedFlow c (fun i => quadraticLoss (u i) (A i)) x₀ = 0
```

### `sharpness_euclidean_hyperbolic`

**Theorem 1(2) on ℝ^d with hyperbolicity in the spectrum form.** Main statement. `sharpness_hyperbolic` for E = ℝ^d = `EuclideanSpace ℝ (Fin d)`, d ≥ 3.

```lean
theorem sharpness_euclidean_hyperbolic {d : ℕ} (hd : 3 ≤ d) {B c : ℝ} (hB : K < B)
    (hc : 0 < c) :
    ∃ (u : Fin 8 → EuclideanSpace ℝ (Fin d))
      (A : Fin 8 → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
      (∀ i, IsSelfAdjoint (A i) ∧
        ∀ x, fderiv ℝ (_root_.gradient (quadraticLoss (u i) (A i))) x = A i) ∧
      (∃ m > 0, ∀ i, StrongConvexOn univ m (quadraticLoss (u i) (A i))) ∧
      (∀ i μ, Module.End.HasEigenvalue
        (A i : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) μ → 0 < μ) ∧
      (∀ i μ ν, Module.End.HasEigenvalue
          (A i : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) μ →
        Module.End.HasEigenvalue
          (A i : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ν → μ < B * ν) ∧
      (∃ γ T, AttractingPeriodicOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T ∧
        HyperbolicAttractingOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T) ∧
      ∃ x₀, (∀ x, x ≠ x₀ → (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x₀ <
          (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x) ∧
        clippedFlow c (fun i => quadraticLoss (u i) (A i)) x₀ = 0
```

### `ten_saturated`

**Auxiliary.** On the Euclidean ball ‖v‖ ≤ 2η every gradient of the ten losses on ℝ³ (cap c > 0, 0 ≤ η ≤ 10⁻¹⁰, M ≥ `tenThreshold c η l`) has norm above c (`eight_saturated`, `pair_saturated`).

```lean
theorem ten_saturated {c η l M : ℝ} (hc : 0 < c) (hη : 0 ≤ η) (hcap : η ≤ cap)
    (hM : tenThreshold c η l ≤ M) (k : Fin 8 ⊕ Fin 2) {v : V ℝ} (hv : ‖v‖ ≤ 2 * η) :
    c < ‖tenU c M k + tenA c η l k v‖
```

### `ten_orbit_ball`

**Auxiliary.** For M ≥ `tenThreshold c η l`, the field of equation (1) for the ten losses on ℝ³, written with `tenU` and `tenA`, has a periodic orbit γ with period T that is both an attracting periodic orbit and a hyperbolic attracting periodic orbit, with ‖γ(t)‖ ≤ η for all t (the orbit of `tenloss_hyperbolic`, as in `ten_orbit_hyperbolic`).

```lean
theorem ten_orbit_ball {c η l M : ℝ} (hc : 0 < c) (hη : 0 < η) (hcap : η ≤ cap)
    (hM : tenThreshold c η l ≤ M) :
    ∃ γ T, AttractingPeriodicOrbit
        (clippedFlow c fun k => quadraticLoss (tenU c M k) (tenA c η l k)) γ T ∧
      HyperbolicAttractingOrbit
        (clippedFlow c fun k => quadraticLoss (tenU c M k) (tenA c η l k)) γ T ∧
      ∀ t, ‖γ t‖ ≤ η
```

### `ten_model_hyperbolic`

**Hyperbolic orbit for the ten extended losses.** On ℝ³ × Z with Z finite-dimensional, for M ≥ `tenThreshold c η l` and all coefficients `tenKappa c l` positive, the field of equation (1) for the ten extended losses (Hessians Aᵢ ⊕ 2cI and B_bal ⊕ (5λ − 8c)I, linear terms (uᵢ, 0) and (±Me₃, 0)) has a periodic orbit with period T that is both an attracting periodic orbit and a hyperbolic attracting periodic orbit in the spectrum form: the orbit of `ten_orbit_ball` times {0}.

```lean
theorem ten_model_hyperbolic {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] {c η l M : ℝ} (hc : 0 < c) (hη : 0 < η) (hcap : η ≤ cap)
    (hκ : ∀ k, 0 < tenKappa c l k) (hM : tenThreshold c η l ≤ M) :
    ∃ γ T, AttractingPeriodicOrbit (clippedFlow c fun k =>
        quadraticLoss (toLp 2 (tenU c M k, (0 : Z))) (blockOp (tenA c η l k) (tenKappa c l k)))
        γ T ∧
      HyperbolicAttractingOrbit (clippedFlow c fun k =>
        quadraticLoss (toLp 2 (tenU c M k, (0 : Z))) (blockOp (tenA c η l k) (tenKappa c l k)))
        γ T
```

### `mean_isotropy_hyperbolic_of_isometry`

**Theorem 1(3) on E for a given isometry, with hyperbolicity.** For the eight losses `blockU`, `blockA` with η = `etaFor B`, the unit vector e = L⁻¹(e₃, 0) and any linear isometry L : E → ℝ³ × Z onto (Z finite-dimensional), the conclusions of `mean_isotropy_of_isometry` hold with the orbit conjunct of the ten losses strengthened: one periodic orbit is both an attracting periodic orbit and a hyperbolic attracting periodic orbit in the spectrum form. The threshold is λ₀ = 4(BM₀ − 2c)/(5(B − 1)) with M₀ = 2c(a² + 3), and the proof takes M = `tenThreshold`.

```lean
theorem mean_isotropy_hyperbolic_of_isometry (L : E ≃ₗᵢ[ℝ] WithLp 2 (V ℝ × Z)) {B c : ℝ}
    (hB : K < B) (hc : 0 < c) :
    ∃ l₀ : ℝ, ∀ l, l₀ < l → ∃ Bbal : E →L[ℝ] E,
      Bbal = balanceOp ((1 / 8 : ℝ) • ∑ i, blockA L c (etaFor B) i) l ∧
      ∃ (M : ℝ) (f : Fin 8 ⊕ Fin 2 → E → ℝ),
        f = Sum.elim (fun i => quadraticLoss (blockU L c i) (blockA L c (etaFor B) i))
          (fun j => quadraticLoss (![M, -M] j • L.symm (toLp 2 (tenAxis, 0))) Bbal) ∧
        IsSelfAdjoint Bbal ∧
        (∀ k x, fderiv ℝ (_root_.gradient (f k)) x =
          Sum.elim (blockA L c (etaFor B)) (fun _ => Bbal) k) ∧
        (∃ m > 0, ∀ k, StrongConvexOn univ m (f k)) ∧
        (∀ μ, Module.End.HasEigenvalue (Bbal : E →ₗ[ℝ] E) μ → 0 < μ) ∧
        (∀ μ ν, Module.End.HasEigenvalue (Bbal : E →ₗ[ℝ] E) μ →
          Module.End.HasEigenvalue (Bbal : E →ₗ[ℝ] E) ν → μ < B * ν) ∧
        (1 / 10 : ℝ) • (∑ i, blockA L c (etaFor B) i + (2 : ℝ) • Bbal) =
          l • ContinuousLinearMap.id ℝ E ∧
        (∃ γ T, AttractingPeriodicOrbit (clippedFlow c f) γ T ∧
          HyperbolicAttractingOrbit (clippedFlow c f) γ T) ∧
        ∃ x₀, (∀ x, x ≠ x₀ → (1 / 10 : ℝ) * ∑ k, f k x₀ < (1 / 10 : ℝ) * ∑ k, f k x) ∧
          clippedFlow c f x₀ = 0
```

### `mean_isotropy_hyperbolic`

**Theorem 1(3) in every dimension at least three with hyperbolicity in the spectrum form.** Main statement. For every finite-dimensional real inner product space E with dim E ≥ 3, every B > K = 5 + 4√2 and every cap c > 0 take the eight losses fᵢ(v) = ⟨uᵢ, v⟩ + ½⟨v, Aᵢv⟩ of `sharpness_hyperbolic` with all their properties, including the periodic orbit that is both attracting and hyperbolic in the spectrum form, and a unit vector e. There is λ₀ such that for every λ > λ₀, with H̄ = (1/8)∑ᵢ Aᵢ and B_bal = 5λI − 4H̄, there is M such that the ten losses (the eight fᵢ and the two losses v ↦ ±M⟨e, v⟩ + ½⟨v, B_bal v⟩), indexed by Fin 8 ⊕ Fin 2, have all the properties of `mean_isotropy`, and the field of equation (1) with equal weights 1/10 has a periodic orbit γ with period T that is both an attracting periodic orbit and a hyperbolic attracting periodic orbit in the spectrum form.

```lean
theorem mean_isotropy_hyperbolic {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : 3 ≤ Module.finrank ℝ E) {B c : ℝ} (hB : K < B) (hc : 0 < c) :
    ∃ (u : Fin 8 → E) (A : Fin 8 → E →L[ℝ] E) (e : E), ‖e‖ = 1 ∧
      (∀ i, IsSelfAdjoint (A i) ∧
        ∀ x, fderiv ℝ (_root_.gradient (quadraticLoss (u i) (A i))) x = A i) ∧
      (∃ m > 0, ∀ i, StrongConvexOn univ m (quadraticLoss (u i) (A i))) ∧
      (∀ i μ, Module.End.HasEigenvalue (A i : E →ₗ[ℝ] E) μ → 0 < μ) ∧
      (∀ i μ ν, Module.End.HasEigenvalue (A i : E →ₗ[ℝ] E) μ →
        Module.End.HasEigenvalue (A i : E →ₗ[ℝ] E) ν → μ < B * ν) ∧
      (∃ γ T, AttractingPeriodicOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T ∧
        HyperbolicAttractingOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T) ∧
      (∃ x₀, (∀ x, x ≠ x₀ → (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x₀ <
          (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x) ∧
        clippedFlow c (fun i => quadraticLoss (u i) (A i)) x₀ = 0) ∧
      ∃ l₀ : ℝ, ∀ l, l₀ < l → ∃ Bbal : E →L[ℝ] E,
        Bbal = balanceOp ((1 / 8 : ℝ) • ∑ i, A i) l ∧
        ∃ (M : ℝ) (f : Fin 8 ⊕ Fin 2 → E → ℝ),
          f = Sum.elim (fun i => quadraticLoss (u i) (A i))
            (fun j => quadraticLoss (![M, -M] j • e) Bbal) ∧
          IsSelfAdjoint Bbal ∧
          (∀ k x, fderiv ℝ (_root_.gradient (f k)) x = Sum.elim A (fun _ => Bbal) k) ∧
          (∃ m > 0, ∀ k, StrongConvexOn univ m (f k)) ∧
          (∀ μ, Module.End.HasEigenvalue (Bbal : E →ₗ[ℝ] E) μ → 0 < μ) ∧
          (∀ μ ν, Module.End.HasEigenvalue (Bbal : E →ₗ[ℝ] E) μ →
            Module.End.HasEigenvalue (Bbal : E →ₗ[ℝ] E) ν → μ < B * ν) ∧
          (1 / 10 : ℝ) • (∑ i, A i + (2 : ℝ) • Bbal) = l • ContinuousLinearMap.id ℝ E ∧
          (∃ γ T, AttractingPeriodicOrbit (clippedFlow c f) γ T ∧
            HyperbolicAttractingOrbit (clippedFlow c f) γ T) ∧
          ∃ x₀, (∀ x, x ≠ x₀ → (1 / 10 : ℝ) * ∑ k, f k x₀ < (1 / 10 : ℝ) * ∑ k, f k x) ∧
            clippedFlow c f x₀ = 0
```

### `mean_isotropy_euclidean_hyperbolic`

**Theorem 1(3) on ℝ^d with hyperbolicity in the spectrum form.** Main statement. `mean_isotropy_hyperbolic` for E = ℝ^d = `EuclideanSpace ℝ (Fin d)`, d ≥ 3, with the pair ±Mx₃ + ½⟨x, B_bal x⟩ of the paper (e the third unit vector, `exists_euclidean_isometry`).

```lean
theorem mean_isotropy_euclidean_hyperbolic {d : ℕ} (hd : 3 ≤ d) {B c : ℝ} (hB : K < B)
    (hc : 0 < c) :
    ∃ (u : Fin 8 → EuclideanSpace ℝ (Fin d))
      (A : Fin 8 → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
      (∀ i, IsSelfAdjoint (A i) ∧
        ∀ x, fderiv ℝ (_root_.gradient (quadraticLoss (u i) (A i))) x = A i) ∧
      (∃ m > 0, ∀ i, StrongConvexOn univ m (quadraticLoss (u i) (A i))) ∧
      (∀ i μ, Module.End.HasEigenvalue
        (A i : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) μ → 0 < μ) ∧
      (∀ i μ ν, Module.End.HasEigenvalue
          (A i : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) μ →
        Module.End.HasEigenvalue
          (A i : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ν → μ < B * ν) ∧
      (∃ γ T, AttractingPeriodicOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T ∧
        HyperbolicAttractingOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T) ∧
      (∃ x₀, (∀ x, x ≠ x₀ → (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x₀ <
          (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x) ∧
        clippedFlow c (fun i => quadraticLoss (u i) (A i)) x₀ = 0) ∧
      ∃ l₀ : ℝ, ∀ l, l₀ < l →
        ∃ Bbal : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
        Bbal = balanceOp ((1 / 8 : ℝ) • ∑ i, A i) l ∧
        ∃ (M : ℝ) (f : Fin 8 ⊕ Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ),
          f = Sum.elim (fun i => quadraticLoss (u i) (A i))
            (fun j => quadraticLoss (![M, -M] j • EuclideanSpace.single ⟨2, by omega⟩ 1) Bbal) ∧
          IsSelfAdjoint Bbal ∧
          (∀ k x, fderiv ℝ (_root_.gradient (f k)) x = Sum.elim A (fun _ => Bbal) k) ∧
          (∃ m > 0, ∀ k, StrongConvexOn univ m (f k)) ∧
          (∀ μ, Module.End.HasEigenvalue
            (Bbal : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) μ → 0 < μ) ∧
          (∀ μ ν, Module.End.HasEigenvalue
              (Bbal : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) μ →
            Module.End.HasEigenvalue
              (Bbal : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ν →
            μ < B * ν) ∧
          (1 / 10 : ℝ) • (∑ i, A i + (2 : ℝ) • Bbal) =
            l • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) ∧
          (∃ γ T, AttractingPeriodicOrbit (clippedFlow c f) γ T ∧
            HyperbolicAttractingOrbit (clippedFlow c f) γ T) ∧
          ∃ x₀, (∀ x, x ≠ x₀ → (1 / 10 : ℝ) * ∑ k, f k x₀ < (1 / 10 : ℝ) * ∑ k, f k x) ∧
            clippedFlow c f x₀ = 0
```

## Variational equation of the added block

[Clipping.AddedBlock](Clipping/AddedBlock.lean)

Section 3.4. At a strictly saturated point (x,0), σ(x) = ∑ᵢ cκᵢ/(N‖uᵢ+Aᵢx‖), where N is the number of losses. The field derivative acts on every (0,z) by −σ(x). The solution with initial vector (0,z) is exp(−∫₀ᵗ σ(γ(s)) ds) times that vector. The proof of `added_cycle` applies the variational identity and the product characteristic polynomial formula. The assumptions on the base orbit and the ball are explicit. Both instances follow in the next section.

```lean
variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  {ι : Type*} [Fintype ι] {c : ℝ} {u : ι → E} {A : ι → E →L[ℝ] E} {κ : ι → ℝ}
def addedRate (c : ℝ) (u : ι → E) (A : ι → E →L[ℝ] E) (κ : ι → ℝ) (x : E) : ℝ :=
  ∑ i, 1 / (Fintype.card ι : ℝ) * (c / ‖u i + A i x‖ * κ i)
def blockFactor (σ : ℝ → ℝ) (t : ℝ) : ℝ := Real.exp (-(∫ s in (0)..t, σ s))
```

### `blockFactor_deriv`

Differentiate the scalar fundamental solution by the fundamental theorem of calculus.

```lean
theorem blockFactor_deriv {σ : ℝ → ℝ} (h : Continuous σ) (t : ℝ) :
    HasDerivAt (blockFactor σ) (blockFactor σ t * -σ t) t
```

### `blockFactor_range`

A continuous positive damping rate gives a multiplier strictly between zero and one.

```lean
theorem blockFactor_range {σ : ℝ → ℝ} (h : Continuous σ) (hp : ∀ t, 0 < σ t)
    {T : ℝ} (hT : 0 < T) : blockFactor σ T ∈ Ioo (0 : ℝ) 1
```

```lean
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ Z]
```

### `added_field_deriv`

Every added direction, including each extra basis vector, has the same rate.

```lean
theorem added_field_deriv (hc : 0 < c) (hA : ∀ i, IsSelfAdjoint (A i))
    (κ : ι → ℝ) {x : E} (hs : ∀ i, c < ‖u i + A i x‖) (z : Z) :
    fderiv ℝ (clippedFlow c fun i => quadraticLoss (toLp 2 (u i, (0 : Z)))
      (blockOp (A i) (κ i))) (toLp 2 (x, 0)) (toLp 2 (0, z)) =
        (-addedRate c u A κ x) • toLp 2 ((0 : E), z)
```

### `follow_flow`

Uniqueness with the initial time fixed at zero.

```lean
theorem follow_flow {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {F : Y → Y} {K : ℝ≥0} (hF : LipschitzWith K F) {Φ : ℝ → Y → Y}
    (hd : ∀ t x, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t) (h0 : ∀ x, Φ 0 x = x)
    {γ : ℝ → Y} (hg : ∀ t, HasDerivAt γ (F (γ t)) t) (t : ℝ) : Φ t (γ 0) = γ t
```

```lean
def transversePoly (μ ν lam : ℝ) (n : ℕ) : ℝ[X] :=
  (X - C μ) * (X - C ν) * (X - C lam) ^ n
structure FactoredCycle (F : E → E) (γ : ℝ → E) (T μ ν lam : ℝ) (n : ℕ) : Prop where
  att : AttractingPeriodicOrbit F γ T
  lip : ∃ K : ℝ≥0, LipschitzWith K F
  bound : ∃ b : ℝ, ∀ x, ‖F x‖ ≤ b
  smooth : ∃ r R : ℝ, r < R ∧ (∀ t, ‖γ t‖ ≤ r) ∧ ContDiffOn ℝ 1 F (Metric.ball 0 R)
  rates : μ ∈ Ioo (0 : ℝ) 1 ∧ ν ∈ Ioo (0 : ℝ) 1 ∧ lam ∈ Ioo (0 : ℝ) 1
  mono : ∃ Φ : ℝ → E → E, (∀ x, Φ 0 x = x) ∧
    (∀ t x, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t) ∧
    ∃ D : E →L[ℝ] E, HasFDerivAt (Φ T) D (γ 0) ∧
      LinearMap.charpoly (D : E →ₗ[ℝ] E) = (X - C 1) * transversePoly μ ν lam n
```

### `added_cycle`

Factorization in the whole space, including the zero-dimensional extra block.

```lean
theorem added_cycle [Nonempty ι] (hc : 0 < c) (hA : ∀ i, IsSelfAdjoint (A i))
    (hκ : ∀ i, 0 < κ i) {γ : ℝ → E} {T μ ν r R : ℝ}
    (ha : AttractingPeriodicOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T)
    (hr : r < R) (hb : ∀ t, ‖γ t‖ ≤ r)
    (hs : ∀ x : E, ‖x‖ < R → ∀ i, c < ‖u i + A i x‖)
    (hm : μ ∈ Ioo (0 : ℝ) 1) (hn : ν ∈ Ioo (0 : ℝ) 1)
    {Ψ : ℝ → E → E} (h0 : ∀ x, Ψ 0 x = x)
    (hd : ∀ t x, HasDerivAt (fun s => Ψ s x)
      (clippedFlow c (fun i => quadraticLoss (u i) (A i)) (Ψ t x)) t)
    {D : E →L[ℝ] E} (hD : HasFDerivAt (Ψ T) D (γ 0))
    (hp : LinearMap.charpoly (D : E →ₗ[ℝ] E) = (X - C 1) * ((X - C μ) * (X - C ν))) :
    FactoredCycle (clippedFlow c fun i => quadraticLoss (toLp 2 (u i, (0 : Z)))
      (blockOp (A i) (κ i))) (fun t => toLp 2 (γ t, (0 : Z))) T μ ν
      (Real.exp (-(∫ s in (0)..T, addedRate c u A κ (γ s)))) (Module.finrank ℝ Z)
```

## Exact model multipliers

[Clipping.ModelFactors](Clipping/ModelFactors.lean)

Section 3.4. Each model theorem keeps the radial derivative μ, the vertical multiplier ν and the integral formula for the added multiplier λ on the same orbit. The characteristic polynomial in `FactoredCycle.mono` is (X − 1)(X − μ)(X − ν)(X − λ)ⁿ for n = dim Z. The exponent is zero in dimension three. The eight-loss scaling gives κᵢ = 2c and gradients 2c gᵢ, hence σ = c∑ᵢ‖gᵢ‖⁻¹/8. In the doubled convention c = 1. The ten-loss theorem uses `tenKappa` and its stated positivity hypothesis.

```lean
variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
```

### `eight_factored`

Orbit and exact factors for the eight losses in the product model.

```lean
theorem eight_factored {c η : ℝ} (hc : 0 < c) (hη : 0 < η) (hcap : η ≤ cap) :
    ∃ γ : ℝ → V ℝ, ∃ T : ℝ, ∃ ℓ₀ μ ν : ℝ, oneTurn η ℓ₀ = ℓ₀ ∧ γ 0 = toLp 2 (polarPoint η ℓ₀) ∧
        HasDerivAt (oneTurn η) μ ℓ₀ ∧ 0 < μ ∧ μ < 1 ∧
        ν = Real.exp (-(c * ∫ t in (0)..T, verticalRate η (ofLp (γ t)))) ∧ 0 < ν ∧ ν < 1 ∧
        FactoredCycle (clippedFlow c fun i =>
          quadraticLoss (toLp 2 (eightU c i, (0 : Z))) (blockOp (eightA c η i) (2 * c)))
          (fun t => toLp 2 (γ t, (0 : Z))) T μ ν
          (Real.exp (-(∫ s in (0)..T, addedRate c (eightU c) (eightA c η) (fun _ => 2 * c) (γ s))))
          (Module.finrank ℝ Z)
```

### `ten_factored`

Orbit and exact factors for the ten losses in the product model.

```lean
theorem ten_factored {c η l M : ℝ} (hc : 0 < c) (hη : 0 < η) (hcap : η ≤ cap)
    (hM : tenThreshold c η l ≤ M) (hκ : ∀ i, 0 < tenKappa c l i) :
    ∃ γ : ℝ → V ℝ, ∃ T : ℝ, ∃ ℓ₀ μ ν : ℝ, shiftTurn η (tenShift c η l M) ℓ₀ = ℓ₀ ∧ γ 0 = toLp 2 (polarPoint η ℓ₀) ∧
        HasDerivAt (shiftTurn η (tenShift c η l M)) μ ℓ₀ ∧ 0 < μ ∧ μ < 1 ∧
        ν = Real.exp (∫ t in (0)..T, fderiv ℝ (tenFlow c η l M) (ofLp (γ t)) verticalDir 2) ∧
        0 < ν ∧ ν < 1 ∧
        FactoredCycle (clippedFlow c fun i =>
          quadraticLoss (toLp 2 (tenU c M i, (0 : Z))) (blockOp (tenA c η l i) (tenKappa c l i)))
          (fun t => toLp 2 (γ t, (0 : Z))) T μ ν
          (Real.exp (-(∫ s in (0)..T, addedRate c (tenU c M) (tenA c η l) (tenKappa c l) (γ s))))
          (Module.finrank ℝ Z)
```

## Forward invariance for the unit field

[Clipping.UnitAnnulus](Clipping/UnitAnnulus.lean)

Proposition 3. The equations and conclusions use Fη without clipping. A comparison solution from the clipped field remains in the annulus. Uniqueness up to a putative first exit from the larger ball of radius 2η rules out that exit. Only derivatives at nonnegative times are required, including a two-sided derivative at zero.

### `unit_forward`

On the nonnegative half-line, a solution starting in the annulus exists, stays in the annulus and agrees there with every other global unit-field solution.

```lean
theorem unit_forward {η : ℝ} (hη : 0 < η) (hc : η ≤ cap) {x : Coord}
    (hx : x ∈ planarAnnulus η) :
    ∃ δ : ℝ → Coord, δ 0 = x ∧
      (∀ t ≥ 0, HasDerivAt δ (unitField η (δ t)) t ∧ δ t ∈ planarAnnulus η) ∧
      ∀ γ : ℝ → Coord, γ 0 = x → (∀ t ≥ 0, HasDerivAt γ (unitField η (γ t)) t) →
        EqOn γ δ (Ici 0)
```

### `unit_annulus_invariant`

Forward invariance and clockwise speed for the unit field itself.

```lean
theorem unit_annulus_invariant {η : ℝ} (hη : 0 < η) (hc : η ≤ cap) {γ : ℝ → Coord}
    (hγ : ∀ t ≥ 0, HasDerivAt γ (unitField η (γ t)) t)
    (h0 : γ 0 ∈ planarAnnulus η) (t : ℝ) (ht : 0 ≤ t) :
    γ t ∈ planarAnnulus η ∧
    0.4 * η * length3 (γ t) ^ 2 < γ t 1 * deriv γ t 0 - γ t 0 * deriv γ t 1
```

## Transverse linear algebra

[Clipping.SectionLinear](Clipping/SectionLinear.lean)

Section 3.4. For p = γ(0) and v = F(p) ≠ 0, the affine section is p + v⊥. The section tangent space is a submodule. The maps `along` and `across` split E into the flow line and this tangent space.

```lean
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def sectionThrough (p v : E) : Set E := {x | ⟪x - p, v⟫ = 0}
def transverse (v : E) : Submodule ℝ E := (innerSL ℝ v).ker
```

### `transverse_iff`

Membership in the tangent subspace is orthogonality to v.

```lean
theorem transverse_iff {v x : E} : x ∈ transverse v ↔ ⟪v, x⟫ = 0
```

```lean
def along (v : E) : E →L[ℝ] ℝ := ⟪v, v⟫⁻¹ • innerSL ℝ v
```

### `along_self`

The normalized functional takes value one on v.

```lean
theorem along_self {v : E} (hv : v ≠ 0) : along v v = 1
```

### `along_transverse`

The functional annihilates the tangent space.

```lean
theorem along_transverse {v : E} (x : transverse v) : along v x = 0
```

### `section_iff`

The affine section is the zero set of the translated functional.

```lean
theorem section_iff {v p x : E} (hv : v ≠ 0) :
    x ∈ sectionThrough p v ↔ along v (x - p) = 0
```

```lean
def across {v : E} (hv : v ≠ 0) : E →L[ℝ] transverse v :=
  (ContinuousLinearMap.id ℝ E - (along v).smulRight v).codRestrict (transverse v) fun x => by
    change x - along v x • v ∈ transverse v
    rw [transverse_iff, inner_sub_right, real_inner_smul_right]
    change ⟪v, x⟫ - (⟪v, v⟫⁻¹ * ⟪v, x⟫) * ⟪v, v⟫ = 0
    field_simp [inner_self_ne_zero.mpr hv]
    ring
```

### `across_val`

Formula for the projection onto the tangent space.

```lean
theorem across_val {v : E} (hv : v ≠ 0) (x : E) :
    (across hv x : E) = x - along v x • v
```

### `across_self`

The projection kills the flow vector.

```lean
theorem across_self {v : E} (hv : v ≠ 0) : across hv v = 0
```

### `across_transverse`

The projection fixes every tangent vector.

```lean
theorem across_transverse {v : E} (hv : v ≠ 0) (x : transverse v) : across hv x = x
```

```lean
def sectionSplit {v : E} (hv : v ≠ 0) : E ≃ₗ[ℝ] ℝ × transverse v where
  toLinearMap := (along v).toLinearMap.prod (across hv).toLinearMap
  invFun q := q.1 • v + q.2
  left_inv x := by
    change along v x • v + (across hv x : E) = x
    rw [across_val]; abel
  right_inv := by
    rintro ⟨a, x⟩
    change (along v (a • v + (x : E)), across hv (a • v + (x : E))) = (a, x)
    simp only [map_add, map_smul, along_self hv, across_self hv, along_transverse,
      across_transverse, smul_zero, zero_add, add_zero, smul_eq_mul, mul_one]
variable [FiniteDimensional ℝ E]
```

### `section_charpoly`

A fixed flow vector and the transverse derivative determine the characteristic polynomial. The first row may contain arbitrary shear.

```lean
theorem section_charpoly {v : E} (hv : v ≠ 0) (D : E →L[ℝ] E)
    (A : transverse v →L[ℝ] transverse v) (hf : D v = v)
    (ha : ∀ x : transverse v, across hv (D x) = A x) :
    LinearMap.charpoly (D : E →ₗ[ℝ] E) = (X - C 1) *
      LinearMap.charpoly (A : transverse v →ₗ[ℝ] transverse v)
```

## Implicit section return

[Clipping.SectionReturn](Clipping/SectionReturn.lean)

Section 3.4. `ContDiffAt.implicitFunction` uses Mathlib’s strict-derivative product-domain implicit function theorem. The derivative in time of the normalized section equation is 1. The germ at (p,T) gives a C¹ crossing time and a C¹ landing on the section. The time is the locally unique branch near T. No claim concerns the first hit of the entire unbounded hyperplane. Projection eliminates the derivative of the return time. The characteristic polynomial identity applies independently of the clipping construction.

```lean
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {p v : E} {T : ℝ}
```

### `implicit_crossing`

The product-domain implicit function theorem for a transverse crossing. The parameter may include both the starting point and parameters of the field.

```lean
theorem implicit_crossing {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] {a : Y} {g : Y × ℝ → E}
    (hv : v ≠ 0) (hg : ContDiffAt ℝ 1 g (a, T)) (h0 : g (a, T) = p)
    (ht : HasDerivAt (fun t => g (a, t)) v T) :
    ∃ (τ : Y → ℝ) (L : Y → transverse v),
      τ a = T ∧ L a = 0 ∧ ContDiffAt ℝ 1 τ a ∧ ContDiffAt ℝ 1 L a ∧
      (∀ᶠ y in 𝓝 a, g (y, τ y) = p + (L y : E)) ∧
      ∀ᶠ q : Y × ℝ in 𝓝 (a, T), g q ∈ sectionThrough p v ↔ τ q.1 = q.2
```

```lean
def poincareMap (p : E) (L : E → transverse v) (x : transverse v) : transverse v :=
  L (p + (x : E))
structure SectionReturn (Φ : ℝ → E → E) (p v : E) (T : ℝ)
    (τ : E → ℝ) (L : E → transverse v) : Prop where
  regular : v ≠ 0
  time : τ p = T
  fixed : L p = 0
  timeC1 : ContDiffAt ℝ 1 τ p
  landC1 : ContDiffAt ℝ 1 L p
  lands : ∀ᶠ y in 𝓝 p, Φ (τ y) y = p + (L y : E)
  unique : ∀ᶠ q : E × ℝ in 𝓝 (p, T), Φ q.2 q.1 ∈ sectionThrough p v ↔ τ q.1 = q.2
variable {Φ : ℝ → E → E} {τ : E → ℝ} {L : E → transverse v}
```

### `poincare_local`

In centered coordinates P fixes zero, is C¹ there and agrees locally with the flow at the return time.

```lean
theorem poincare_local (h : SectionReturn Φ p v T τ L) :
    poincareMap p L 0 = 0 ∧ ContDiffAt ℝ 1 (poincareMap p L) 0 ∧
    ∀ᶠ x : transverse v in 𝓝 0,
      Φ (τ (p + (x : E))) (p + (x : E)) = p + (poincareMap p L x : E)
```

### `poincare_deriv`

Chain rule on the section. Projection kills the return-time derivative.

```lean
theorem poincare_deriv (h : SectionReturn Φ p v T τ L) {D : E →L[ℝ] E}
    (hd : HasFDerivAt (fun q : ℝ × E => Φ q.1 q.2)
      ((ContinuousLinearMap.fst ℝ ℝ E).smulRight v + D ∘L ContinuousLinearMap.snd ℝ ℝ E)
      (T, p)) (x : transverse v) :
    across h.regular (D x) = fderiv ℝ (poincareMap p L) 0 x
```

```lean
variable [FiniteDimensional ℝ E]
```

### `poincare_charpoly`

General characteristic polynomial identity for a local return.

```lean
theorem poincare_charpoly (h : SectionReturn Φ p v T τ L) {D : E →L[ℝ] E}
    (hd : HasFDerivAt (fun q : ℝ × E => Φ q.1 q.2)
      ((ContinuousLinearMap.fst ℝ ℝ E).smulRight v + D ∘L ContinuousLinearMap.snd ℝ ℝ E)
      (T, p)) (hf : D v = v) :
    LinearMap.charpoly (D : E →ₗ[ℝ] E) = (X - C 1) *
      LinearMap.charpoly (fderiv ℝ (poincareMap p L) 0 : transverse v →ₗ[ℝ] transverse v)
```

### `ball_flow_C1`

Joint C¹ regularity on a neighbourhood of a given orbit segment's endpoint in time and starting point, obtained by localizing the vector field.

```lean
theorem ball_flow_C1 {F : E → E} {K : ℝ≥0} (hF : LipschitzWith K F)
    (hΦ : ∀ t x, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t) (h0 : ∀ x, Φ 0 x = x)
    {r R : ℝ} (hsm : ContDiffOn ℝ 1 F (Metric.ball 0 R)) (hr : r < R) (hT : 0 ≤ T)
    (hseg : ∀ t ∈ Icc 0 T, Φ t p ∈ Metric.closedBall 0 r) :
    ContDiffAt ℝ 1 (fun q : ℝ × E => Φ q.1 q.2) (T, p)
```

### `cycle_regular`

The nontriviality clause in the definition of the orbit excludes a zero field.

```lean
theorem cycle_regular {F : E → E} {γ : ℝ → E} {K : ℝ≥0} (hF : LipschitzWith K F)
    (ha : AttractingPeriodicOrbit F γ T) : F (γ 0) ≠ 0
```

```lean
def returnLinear (p : E) (L : E → transverse v) : Module.End ℝ (transverse v) :=
  (fderiv ℝ (poincareMap p L) 0).toLinearMap
```

### `return_spectrum`

For a closed trajectory, divide out exactly the neutral factor.

```lean
theorem return_spectrum {F : E → E} {γ : ℝ → E} {K : ℝ≥0} (hF : LipschitzWith K F)
    (ha : AttractingPeriodicOrbit F γ T)
    (hΦ : ∀ t x, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t) (h0 : ∀ x, Φ 0 x = x)
    {r R : ℝ} (hsm : ContDiffOn ℝ 1 F (Metric.ball 0 R)) (hr : r < R)
    (hb : ∀ t, ‖γ t‖ ≤ r) {D : E →L[ℝ] E} (hD : HasFDerivAt (Φ T) D (γ 0))
    {q : ℝ[X]} (hq : LinearMap.charpoly (D : E →ₗ[ℝ] E) = (X - C 1) * q) :
    ∃ (τ : E → ℝ) (L : E → transverse (F (γ 0))),
      SectionReturn Φ (γ 0) (F (γ 0)) T τ L ∧ (returnLinear (γ 0) L).charpoly = q
```

## Spectrum of the section derivative

[Clipping.ReturnSpectrum](Clipping/ReturnSpectrum.lean)

The neutral factor cancels once. The roots of the remaining polynomial over ℂ are real and strictly between 0 and 1. Real eigenvalues are stated as an equivalence, allowing coincident factors. The exact factors and regularity transport by a linear isometry.

```lean
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup M] [InnerProductSpace ℝ M]
  [FiniteDimensional ℝ M] {T μ ν lam : ℝ} {n : ℕ}
```

### `transverse_eigenvalues`

The real eigenvalues of a derivative with the displayed factorization. The third alternative contributes only in dimensions above three.

```lean
theorem transverse_eigenvalues {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    [FiniteDimensional ℝ Y] {D : Module.End ℝ Y}
    (h : D.charpoly = transversePoly μ ν lam n) (a : ℝ) :
    D.HasEigenvalue a ↔ a = μ ∨ a = ν ∨ (a = lam ∧ 0 < n)
```

### `transverse_roots`

Every complex root is the image of a real number in (0,1).

```lean
theorem transverse_roots (hμ : μ ∈ Ioo (0 : ℝ) 1) (hν : ν ∈ Ioo (0 : ℝ) 1)
    (hl : lam ∈ Ioo (0 : ℝ) 1) (z : ℂ)
    (hz : ((transversePoly μ ν lam n).map (algebraMap ℝ ℂ)).IsRoot z) :
    ∃ a : ℝ, a ∈ Ioo (0 : ℝ) 1 ∧ z = a
```

### `factored_conj`

All data for a factored orbit pull back together.

```lean
theorem factored_conj (L : E ≃ₗᵢ[ℝ] M) {F : M → M} {γ : ℝ → M}
    (h : FactoredCycle F γ T μ ν lam n) :
    FactoredCycle (fun x => L.symm (F (L x))) (fun t => L.symm (γ t)) T μ ν lam n
```

### `extra_dimension`

The extra dimension in any isometric realization is exactly d minus three.

```lean
theorem extra_dimension (L : E ≃ₗᵢ[ℝ] WithLp 2 (V ℝ × M)) :
    Module.finrank ℝ M = Module.finrank ℝ E - 3
```

```lean
variable {F : E → E} {γ : ℝ → E}
def PoincareAttractingOrbit (F : E → E) (γ : ℝ → E) (T : ℝ) : Prop :=
  AttractingPeriodicOrbit F γ T ∧
  ∃ Φ : ℝ → E → E, (∀ x, Φ 0 x = x) ∧
    (∀ t x, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t) ∧
    ∃ (τ : E → ℝ) (L : E → transverse (F (γ 0))),
      SectionReturn Φ (γ 0) (F (γ 0)) T τ L ∧
      (∀ z : ℂ, ((returnLinear (γ 0) L).charpoly.map (algebraMap ℝ ℂ)).IsRoot z → ‖z‖ < 1) ∧
      ∃ μ ν lam : ℝ, μ ∈ Ioo (0 : ℝ) 1 ∧ ν ∈ Ioo (0 : ℝ) 1 ∧ lam ∈ Ioo (0 : ℝ) 1 ∧
        (returnLinear (γ 0) L).charpoly = transversePoly μ ν lam (Module.finrank ℝ E - 3) ∧
        ∀ a : ℝ, (returnLinear (γ 0) L).HasEigenvalue a ↔
          a = μ ∨ a = ν ∨ (a = lam ∧ 3 < Module.finrank ℝ E)
```

### `factored_return`

The same orbit, with the same multipliers, admits the paper's return map.

```lean
theorem factored_return (h : FactoredCycle F γ T μ ν lam n) :
    ∃ Φ : ℝ → E → E, (∀ x, Φ 0 x = x) ∧
      (∀ t x, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t) ∧
      ∃ (τ : E → ℝ) (L : E → transverse (F (γ 0))),
        SectionReturn Φ (γ 0) (F (γ 0)) T τ L ∧
        (returnLinear (γ 0) L).charpoly = transversePoly μ ν lam n
```

### `factored_poincare`

A factored cycle with n = dim E − 3 has the section hyperbolicity and the exact eigenvalues recorded in `PoincareAttractingOrbit`.

```lean
theorem factored_poincare (h : FactoredCycle F γ T μ ν lam (Module.finrank ℝ E - 3)) :
    PoincareAttractingOrbit F γ T
```

## Theorem 1 with a transverse return map

[Clipping.PaperOrbit](Clipping/PaperOrbit.lean)

Theorem 1(2) and (3). The hypotheses and quadratic conclusions are those of the corresponding spectrum statements. Each orbit now carries a C¹ section, the spectrum of its return map and the factored time-T derivative. Apply `paper_orbit_phase` to each `PaperOrbit` witness for the stronger uniform estimate below.

```lean
def PaperOrbit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (F : E → E) (γ : ℝ → E) (T : ℝ) : Prop :=
  PoincareAttractingOrbit F γ T ∧
  ∃ μ ν lam, FactoredCycle F γ T μ ν lam (Module.finrank ℝ E - 3)
```

### `model_paper_orbit`

Transport the full conclusion from the product model, with the dimension of the extra block determined by the isometry.

```lean
theorem model_paper_orbit {Z E : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : E ≃ₗᵢ[ℝ] WithLp 2 (V ℝ × Z))
    {F : WithLp 2 (V ℝ × Z) → WithLp 2 (V ℝ × Z)} {γ : ℝ → WithLp 2 (V ℝ × Z)}
    {T μ ν lam : ℝ} (h : FactoredCycle F γ T μ ν lam (Module.finrank ℝ Z)) :
    PaperOrbit (fun x => L.symm (F (L x))) (fun t => L.symm (γ t)) T
```

```lean
section Application
variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
```

### `sharpness_poincare_of_isometry`

Theorem 1(2) under a chosen isometry, with a C¹ section return.

```lean
theorem sharpness_poincare_of_isometry (L : E ≃ₗᵢ[ℝ] WithLp 2 (V ℝ × Z)) {B c : ℝ}
    (hB : K < B) (hc : 0 < c) :
    (∀ i, IsSelfAdjoint (blockA L c (etaFor B) i) ∧ ∀ x, fderiv ℝ (_root_.gradient
      (quadraticLoss (blockU L c i) (blockA L c (etaFor B) i))) x = blockA L c (etaFor B) i) ∧
    (∃ m > 0, ∀ i, StrongConvexOn univ m
      (quadraticLoss (blockU L c i) (blockA L c (etaFor B) i))) ∧
    (∀ i μ, Module.End.HasEigenvalue (blockA L c (etaFor B) i : E →ₗ[ℝ] E) μ → 0 < μ) ∧
    (∀ i μ ν, Module.End.HasEigenvalue (blockA L c (etaFor B) i : E →ₗ[ℝ] E) μ →
      Module.End.HasEigenvalue (blockA L c (etaFor B) i : E →ₗ[ℝ] E) ν → μ < B * ν) ∧
    (∃ γ T, AttractingPeriodicOrbit
        (clippedFlow c fun i => quadraticLoss (blockU L c i) (blockA L c (etaFor B) i)) γ T ∧
      PaperOrbit
        (clippedFlow c fun i => quadraticLoss (blockU L c i) (blockA L c (etaFor B) i)) γ T) ∧
    ∃ x₀, (∀ x, x ≠ x₀ →
        (1 / 8 : ℝ) * ∑ i, quadraticLoss (blockU L c i) (blockA L c (etaFor B) i) x₀ <
        (1 / 8 : ℝ) * ∑ i, quadraticLoss (blockU L c i) (blockA L c (etaFor B) i) x) ∧
      clippedFlow c (fun i => quadraticLoss (blockU L c i) (blockA L c (etaFor B) i)) x₀ = 0
```

### `mean_isotropy_poincare_of_isometry`

Theorem 1(3) under a chosen isometry, with a C¹ section return.

```lean
theorem mean_isotropy_poincare_of_isometry (L : E ≃ₗᵢ[ℝ] WithLp 2 (V ℝ × Z)) {B c : ℝ}
    (hB : K < B) (hc : 0 < c) :
    ∃ l₀ : ℝ, ∀ l, l₀ < l → ∃ Bbal : E →L[ℝ] E,
      Bbal = balanceOp ((1 / 8 : ℝ) • ∑ i, blockA L c (etaFor B) i) l ∧
      ∃ (M : ℝ) (f : Fin 8 ⊕ Fin 2 → E → ℝ),
        f = Sum.elim (fun i => quadraticLoss (blockU L c i) (blockA L c (etaFor B) i))
          (fun j => quadraticLoss (![M, -M] j • L.symm (toLp 2 (tenAxis, 0))) Bbal) ∧
        IsSelfAdjoint Bbal ∧
        (∀ k x, fderiv ℝ (_root_.gradient (f k)) x =
          Sum.elim (blockA L c (etaFor B)) (fun _ => Bbal) k) ∧
        (∃ m > 0, ∀ k, StrongConvexOn univ m (f k)) ∧
        (∀ μ, Module.End.HasEigenvalue (Bbal : E →ₗ[ℝ] E) μ → 0 < μ) ∧
        (∀ μ ν, Module.End.HasEigenvalue (Bbal : E →ₗ[ℝ] E) μ →
          Module.End.HasEigenvalue (Bbal : E →ₗ[ℝ] E) ν → μ < B * ν) ∧
        (1 / 10 : ℝ) • (∑ i, blockA L c (etaFor B) i + (2 : ℝ) • Bbal) =
          l • ContinuousLinearMap.id ℝ E ∧
        (∃ γ T, AttractingPeriodicOrbit (clippedFlow c f) γ T ∧
          PaperOrbit (clippedFlow c f) γ T) ∧
        ∃ x₀, (∀ x, x ≠ x₀ → (1 / 10 : ℝ) * ∑ k, f k x₀ < (1 / 10 : ℝ) * ∑ k, f k x) ∧
          clippedFlow c f x₀ = 0
```

```lean
end Application
```

### `sharpness_poincare`

Theorem 1(2) in any finite-dimensional inner product space of dimension at least three, with a C¹ section return.

```lean
theorem sharpness_poincare {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : 3 ≤ Module.finrank ℝ E) {B c : ℝ} (hB : K < B) (hc : 0 < c) :
    ∃ (u : Fin 8 → E) (A : Fin 8 → E →L[ℝ] E),
      (∀ i, IsSelfAdjoint (A i) ∧
        ∀ x, fderiv ℝ (_root_.gradient (quadraticLoss (u i) (A i))) x = A i) ∧
      (∃ m > 0, ∀ i, StrongConvexOn univ m (quadraticLoss (u i) (A i))) ∧
      (∀ i μ, Module.End.HasEigenvalue (A i : E →ₗ[ℝ] E) μ → 0 < μ) ∧
      (∀ i μ ν, Module.End.HasEigenvalue (A i : E →ₗ[ℝ] E) μ →
        Module.End.HasEigenvalue (A i : E →ₗ[ℝ] E) ν → μ < B * ν) ∧
      (∃ γ T, AttractingPeriodicOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T ∧
        PaperOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T) ∧
      ∃ x₀, (∀ x, x ≠ x₀ → (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x₀ <
          (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x) ∧
        clippedFlow c (fun i => quadraticLoss (u i) (A i)) x₀ = 0
```

### `mean_isotropy_poincare`

Theorem 1(3) in any finite-dimensional inner product space of dimension at least three, with a C¹ section return.

```lean
theorem mean_isotropy_poincare {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : 3 ≤ Module.finrank ℝ E) {B c : ℝ} (hB : K < B) (hc : 0 < c) :
    ∃ (u : Fin 8 → E) (A : Fin 8 → E →L[ℝ] E) (e : E), ‖e‖ = 1 ∧
      (∀ i, IsSelfAdjoint (A i) ∧
        ∀ x, fderiv ℝ (_root_.gradient (quadraticLoss (u i) (A i))) x = A i) ∧
      (∃ m > 0, ∀ i, StrongConvexOn univ m (quadraticLoss (u i) (A i))) ∧
      (∀ i μ, Module.End.HasEigenvalue (A i : E →ₗ[ℝ] E) μ → 0 < μ) ∧
      (∀ i μ ν, Module.End.HasEigenvalue (A i : E →ₗ[ℝ] E) μ →
        Module.End.HasEigenvalue (A i : E →ₗ[ℝ] E) ν → μ < B * ν) ∧
      (∃ γ T, AttractingPeriodicOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T ∧
        PaperOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T) ∧
      (∃ x₀, (∀ x, x ≠ x₀ → (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x₀ <
          (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x) ∧
        clippedFlow c (fun i => quadraticLoss (u i) (A i)) x₀ = 0) ∧
      ∃ l₀ : ℝ, ∀ l, l₀ < l → ∃ Bbal : E →L[ℝ] E,
        Bbal = balanceOp ((1 / 8 : ℝ) • ∑ i, A i) l ∧
        ∃ (M : ℝ) (f : Fin 8 ⊕ Fin 2 → E → ℝ),
          f = Sum.elim (fun i => quadraticLoss (u i) (A i))
            (fun j => quadraticLoss (![M, -M] j • e) Bbal) ∧
          IsSelfAdjoint Bbal ∧
          (∀ k x, fderiv ℝ (_root_.gradient (f k)) x = Sum.elim A (fun _ => Bbal) k) ∧
          (∃ m > 0, ∀ k, StrongConvexOn univ m (f k)) ∧
          (∀ μ, Module.End.HasEigenvalue (Bbal : E →ₗ[ℝ] E) μ → 0 < μ) ∧
          (∀ μ ν, Module.End.HasEigenvalue (Bbal : E →ₗ[ℝ] E) μ →
            Module.End.HasEigenvalue (Bbal : E →ₗ[ℝ] E) ν → μ < B * ν) ∧
          (1 / 10 : ℝ) • (∑ i, A i + (2 : ℝ) • Bbal) = l • ContinuousLinearMap.id ℝ E ∧
          (∃ γ T, AttractingPeriodicOrbit (clippedFlow c f) γ T ∧
            PaperOrbit (clippedFlow c f) γ T) ∧
          ∃ x₀, (∀ x, x ≠ x₀ → (1 / 10 : ℝ) * ∑ k, f k x₀ < (1 / 10 : ℝ) * ∑ k, f k x) ∧
            clippedFlow c f x₀ = 0
```

### `sharpness_euclidean_poincare`

Theorem 1(2) on Euclidean space, with a C¹ section return.

```lean
theorem sharpness_euclidean_poincare {d : ℕ} (hd : 3 ≤ d) {B c : ℝ} (hB : K < B)
    (hc : 0 < c) :
    ∃ (u : Fin 8 → EuclideanSpace ℝ (Fin d))
      (A : Fin 8 → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
      (∀ i, IsSelfAdjoint (A i) ∧
        ∀ x, fderiv ℝ (_root_.gradient (quadraticLoss (u i) (A i))) x = A i) ∧
      (∃ m > 0, ∀ i, StrongConvexOn univ m (quadraticLoss (u i) (A i))) ∧
      (∀ i μ, Module.End.HasEigenvalue
        (A i : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) μ → 0 < μ) ∧
      (∀ i μ ν, Module.End.HasEigenvalue
          (A i : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) μ →
        Module.End.HasEigenvalue
          (A i : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ν → μ < B * ν) ∧
      (∃ γ T, AttractingPeriodicOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T ∧
        PaperOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T) ∧
      ∃ x₀, (∀ x, x ≠ x₀ → (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x₀ <
          (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x) ∧
        clippedFlow c (fun i => quadraticLoss (u i) (A i)) x₀ = 0
```

### `mean_isotropy_euclidean_poincare`

Theorem 1(3) on Euclidean space, with a C¹ section return.

```lean
theorem mean_isotropy_euclidean_poincare {d : ℕ} (hd : 3 ≤ d) {B c : ℝ} (hB : K < B)
    (hc : 0 < c) :
    ∃ (u : Fin 8 → EuclideanSpace ℝ (Fin d))
      (A : Fin 8 → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
      (∀ i, IsSelfAdjoint (A i) ∧
        ∀ x, fderiv ℝ (_root_.gradient (quadraticLoss (u i) (A i))) x = A i) ∧
      (∃ m > 0, ∀ i, StrongConvexOn univ m (quadraticLoss (u i) (A i))) ∧
      (∀ i μ, Module.End.HasEigenvalue
        (A i : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) μ → 0 < μ) ∧
      (∀ i μ ν, Module.End.HasEigenvalue
          (A i : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) μ →
        Module.End.HasEigenvalue
          (A i : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ν → μ < B * ν) ∧
      (∃ γ T, AttractingPeriodicOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T ∧
        PaperOrbit (clippedFlow c fun i => quadraticLoss (u i) (A i)) γ T) ∧
      (∃ x₀, (∀ x, x ≠ x₀ → (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x₀ <
          (1 / 8 : ℝ) * ∑ i, quadraticLoss (u i) (A i) x) ∧
        clippedFlow c (fun i => quadraticLoss (u i) (A i)) x₀ = 0) ∧
      ∃ l₀ : ℝ, ∀ l, l₀ < l →
        ∃ Bbal : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
        Bbal = balanceOp ((1 / 8 : ℝ) • ∑ i, A i) l ∧
        ∃ (M : ℝ) (f : Fin 8 ⊕ Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ),
          f = Sum.elim (fun i => quadraticLoss (u i) (A i))
            (fun j => quadraticLoss (![M, -M] j • EuclideanSpace.single ⟨2, by omega⟩ 1) Bbal) ∧
          IsSelfAdjoint Bbal ∧
          (∀ k x, fderiv ℝ (_root_.gradient (f k)) x = Sum.elim A (fun _ => Bbal) k) ∧
          (∃ m > 0, ∀ k, StrongConvexOn univ m (f k)) ∧
          (∀ μ, Module.End.HasEigenvalue
            (Bbal : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) μ → 0 < μ) ∧
          (∀ μ ν, Module.End.HasEigenvalue
              (Bbal : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) μ →
            Module.End.HasEigenvalue
              (Bbal : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ν →
            μ < B * ν) ∧
          (1 / 10 : ℝ) • (∑ i, A i + (2 : ℝ) • Bbal) =
            l • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) ∧
          (∃ γ T, AttractingPeriodicOrbit (clippedFlow c f) γ T ∧
            PaperOrbit (clippedFlow c f) γ T) ∧
          ∃ x₀, (∀ x, x ≠ x₀ → (1 / 10 : ℝ) * ∑ k, f k x₀ < (1 / 10 : ℝ) * ∑ k, f k x) ∧
            clippedFlow c f x₀ = 0
```

## Adapted norm and contraction

[Clipping.AdaptedNorm](Clipping/AdaptedNorm.lean)

The argument uses Cayley–Hamilton for the real split polynomial of these returns. On adjoining a factor X − a, take N′(x) = ‖x‖ + N((D − aI)x)/(s − q) with max(q,|a|) < s < 1. The bounds on N imply positive definiteness and norm equivalence. Strict differentiability controls the nonlinear two-point remainder.

```lean
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
structure EquivalentNorm (N : Y → ℝ) (M : ℝ) : Prop where
  positive : 0 < M
  lower (x : Y) : ‖x‖ ≤ N x
  upper (x : Y) : N x ≤ M * ‖x‖
  triangle (x y : Y) : N (x + y) ≤ N x + N y
  scale (a : ℝ) (x : Y) : N (a • x) = |a| * N x
```

### `equivalent_zero`

Homogeneity gives N(0) = 0.

```lean
theorem equivalent_zero {N : Y → ℝ} {M : ℝ} (h : EquivalentNorm N M) : N 0 = 0
```

```lean
def ContractsKernel (D : Y →L[ℝ] Y) (p : ℝ[X]) : Prop :=
  ∃ (N : Y → ℝ) (M q : ℝ), EquivalentNorm N M ∧ q ∈ Ioo (0 : ℝ) 1 ∧
    ∀ x : Y, aeval (D : Module.End ℝ Y) p x = 0 → N (D x) ≤ q * N x
```

### `kernel_one`

The constant polynomial 1 starts the induction with a zero kernel.

```lean
theorem kernel_one (D : Y →L[ℝ] Y) : ContractsKernel D 1
```

### `kernel_factor`

Add one real root. The new norm controls the shear by measuring (D - aI)x in the previous norm. No diagonalizability or separation of roots is needed.

```lean
theorem kernel_factor {D : Y →L[ℝ] Y} {p : ℝ[X]} (hp : ContractsKernel D p)
    {a : ℝ} (ha : |a| < 1) : ContractsKernel D (p * (X - C a))
```

### `adapted_norm`

Cayley-Hamilton applied to the full transverse polynomial.

```lean
theorem adapted_norm [FiniteDimensional ℝ Y] (D : Y →L[ℝ] Y) {μ ν lam : ℝ} {n : ℕ}
    (hμ : |μ| < 1) (hν : |ν| < 1) (hl : |lam| < 1)
    (hc : (D : Module.End ℝ Y).charpoly = transversePoly μ ν lam n) :
    ∃ (N : Y → ℝ) (M q : ℝ), EquivalentNorm N M ∧ q ∈ Ioo (0 : ℝ) 1 ∧
      ∀ x, N (D x) ≤ q * N x
```

### `adapted_contraction`

Strict differentiability transfers linear contraction to a two-point Lipschitz estimate on a neighbourhood.

```lean
theorem adapted_contraction {P : Y → Y} {a : Y} {D : Y →L[ℝ] Y}
    (hd : HasStrictFDerivAt P D a) {N : Y → ℝ} {M q : ℝ} (hN : EquivalentNorm N M)
    (hq : q ∈ Ioo (0 : ℝ) 1) (h : ∀ x, N (D x) ≤ q * N x) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ∃ U ∈ 𝓝 a, ∀ x ∈ U, ∀ y ∈ U, N (P x - P y) ≤ s * N (x - y)
```

## Geometric return times

[Clipping.ReturnTimes](Clipping/ReturnTimes.lean)

The first crossing may start off the section. The subsequent points iterate the actual section map. The errors in the flight times relative to T are summable. Their series gives a single phase correction with a geometric tail.

```lean
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p v : E} {T : ℝ} {Φ : ℝ → E → E} {τ : E → ℝ} {L : E → transverse v}
```

### `geometric_offset`

A partial sum of the time errors has a geometric tail.

```lean
theorem geometric_offset {u : ℕ → ℝ} {b q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (hu : ∀ i, |u i| ≤ b * q ^ i) :
    Summable u ∧ ∀ n : ℕ,
      |(∑' i, u i) - ∑ i ∈ Finset.range n, u i| ≤ b / (1 - q) * q ^ n
```

### `germ_bound`

A C¹ germ is Lipschitz relative to its base point.

```lean
theorem germ_bound {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : E → Y} (hf : ContDiffAt ℝ 1 f p) :
    ∃ B > 0, ∀ᶠ y in 𝓝 p, ‖f y - f p‖ ≤ B * ‖y - p‖
```

### `geometric_returns`

Successive returns, beginning with the first crossing from y at time τ(y). Both the section displacements and the excess flight times decay geometrically.

```lean
theorem geometric_returns (h : SectionReturn Φ p v T τ L) (hT : 0 < T)
    {N : transverse v → ℝ} {M q : ℝ} (hN : EquivalentNorm N M) (hq : q ∈ Ioo (0 : ℝ) 1)
    {U : Set (transverse v)} (hU : U ∈ 𝓝 0)
    (hP : ∀ x ∈ U, ∀ y ∈ U, N (poincareMap p L x - poincareMap p L y) ≤ q * N (x - y)) :
    ∃ B > 0, ∀ᶠ y in 𝓝 p, T / 2 < τ y ∧ τ y < 2 * T ∧
      ∀ n : ℕ, let x := (poincareMap p L)^[n] (L y)
        ‖x‖ ≤ B * ‖y - p‖ * q ^ n ∧
        |τ (p + (x : E)) - T| ≤ B * ‖y - p‖ * q ^ n ∧
        T / 2 < τ (p + (x : E)) ∧
        Φ (τ (p + (x : E))) (p + (x : E)) = p + (poincareMap p L x : E)
```

### `crossing_offsets`

The actual crossing times differ from nT by a bounded offset converging geometrically to S. The first crossing has index zero.

```lean
theorem crossing_offsets (h : SectionReturn Φ p v T τ L) (hT : 0 < T)
    (hadd : ∀ s t y, Φ (s + t) y = Φ s (Φ t y))
    {N : transverse v → ℝ} {M q : ℝ} (hN : EquivalentNorm N M) (hq : q ∈ Ioo (0 : ℝ) 1)
    {U : Set (transverse v)} (hU : U ∈ 𝓝 0)
    (hP : ∀ x ∈ U, ∀ y ∈ U, N (poincareMap p L x - poincareMap p L y) ≤ q * N (x - y)) :
    ∃ B > 0, ∀ᶠ y in 𝓝 p, ∃ S : ℝ, ∀ n : ℕ, ∃ t : ℝ,
      ‖Φ t y - p‖ ≤ B * ‖y - p‖ * q ^ n ∧
      |t - n * T - S| ≤ B * ‖y - p‖ * q ^ n ∧ |t - n * T| ≤ 4 * T
```

## Orbital stability and asymptotic phase

[Clipping.AsymptoticPhase](Clipping/AsymptoticPhase.lean)

Theorem 1(2) and (3). On a tube of positive radius, every solution δ admits one real shift S such that ‖δ(t) − γ(t − S)‖ ≤ C dist(δ(0), range γ) exp(−rt) for all t ≥ 0. The constants are uniform and existential. Comparison over bounded times and compactness of the orbit extend the section estimate to the tube.

```lean
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → E} {γ : ℝ → E} {T : ℝ} {K : ℝ≥0} {Φ : ℝ → E → E}
```

### `geometric_clock`

Convert geometric decay per turn to an exponential in physical time.

```lean
theorem geometric_clock {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (hT : 0 < T) :
    ∃ r > 0, ∀ t ≥ 0, ∃ n : ℕ, n * T ≤ t ∧ t < n * T + T ∧
      q ^ n ≤ Real.exp (r * T) * Real.exp (-(r * t))
```

### `compare_crossing`

Comparison from any crossing, forward or backward for a bounded time.

```lean
theorem compare_crossing (hK : LipschitzWith K F)
    (hd : ∀ t x, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t)
    (hg : ∀ t, HasDerivAt γ (F (γ t)) t) {s t a H : ℝ} (y : E) (hw : |t - s| ≤ H) :
    ‖Φ t y - γ (t - a)‖ ≤ ‖Φ s y - γ (s - a)‖ * Real.exp (K * H)
```

### `local_phase`

Tracking at a single phase, locally at the base point of the section.

```lean
theorem local_phase (hK : LipschitzWith K F)
    (hd : ∀ t x, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t)
    (ha : AttractingPeriodicOrbit F γ T) {b : ℝ} (hb : ∀ x, ‖F x‖ ≤ b)
    {q B : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (hB : 0 < B)
    (ho : ∀ᶠ y in 𝓝 (γ 0), ∃ S : ℝ, ∀ n : ℕ, ∃ s : ℝ,
      ‖Φ s y - γ 0‖ ≤ B * ‖y - γ 0‖ * q ^ n ∧
      |s - n * T - S| ≤ B * ‖y - γ 0‖ * q ^ n ∧ |s - n * T| ≤ 4 * T) :
    ∃ C > 0, ∃ r > 0, ∀ᶠ y in 𝓝 (γ 0), ∃ S : ℝ, ∀ t ≥ 0,
      ‖Φ t y - γ (t - S)‖ ≤ C * ‖y - γ 0‖ * Real.exp (-(r * t))
```

```lean
def OrbitalPhase (F : E → E) (γ : ℝ → E) : Prop :=
  ∃ ρ > 0, ∃ C > 0, ∃ r > 0, ∀ δ : ℝ → E, (∀ t, HasDerivAt δ (F (δ t)) t) →
    Metric.infDist (δ 0) (range γ) < ρ → ∃ S : ℝ, ∀ t ≥ 0,
      ‖δ t - γ (t - S)‖ ≤ C * Metric.infDist (δ 0) (range γ) * Real.exp (-(r * t))
variable [FiniteDimensional ℝ E]
```

### `tube_phase`

Uniformize over the tube by going back at most one period from a closest point.

```lean
theorem tube_phase (hK : LipschitzWith K F)
    (hd : ∀ t x, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t) (h0 : ∀ x, Φ 0 x = x)
    (ha : AttractingPeriodicOrbit F γ T) {C r : ℝ} (hC : 0 < C) (hr : 0 < r)
    (hl : ∀ᶠ y in 𝓝 (γ 0), ∃ S : ℝ, ∀ t ≥ 0,
      ‖Φ t y - γ (t - S)‖ ≤ C * ‖y - γ 0‖ * Real.exp (-(r * t))) :
    OrbitalPhase F γ
```

### `factored_phase`

A real factored section spectrum in the open unit disc gives a single asymptotic phase with an exponential bound proportional to initial distance.

```lean
theorem factored_phase {μ ν lam : ℝ} {n : ℕ} (h : FactoredCycle F γ T μ ν lam n) :
    OrbitalPhase F γ
```

### `paper_orbit_phase`

Applies to the very orbit in each of the single-statement results.

```lean
theorem paper_orbit_phase (h : PaperOrbit F γ T) : OrbitalPhase F γ
```

### `phase_distance`

Orbital stability in the distance-to-orbit formulation.

```lean
theorem phase_distance (h : OrbitalPhase F γ) :
    ∃ ρ > 0, ∃ C > 0, ∃ r > 0, ∀ δ : ℝ → E, (∀ t, HasDerivAt δ (F (δ t)) t) →
      Metric.infDist (δ 0) (range γ) < ρ → ∀ t ≥ 0,
        Metric.infDist (δ t) (range γ) ≤ C * Metric.infDist (δ 0) (range γ) *
          Real.exp (-(r * t))
```

## Expanded Floquet formulas

[Clipping.ExpandedSpectrum](Clipping/ExpandedSpectrum.lean)

Section 3.4. These consequences make the damping formula, the fundamental solution on every added direction, and the full multiplicities explicit. The field derivative formula holds in the strictly saturated region. The scalar algebra relating the two normalizations of σ holds even without saturation.

### `eight_added_rate`

The original samples appear without the common gradient scaling. At c = 1 this is the doubled-clock rate from Section 3.4.

```lean
theorem eight_added_rate {c : ℝ} (hc : 0 < c) (η : ℝ) (v : V ℝ) :
    addedRate c (eightU c) (eightA c η) (fun _ => 2 * c) v =
      (c / 8) * ∑ i : Fin 8, (length3 (sampleGrad η (frameIndex i) (ofLp v)))⁻¹
```

### `added_variation`

Scalar solution of the added block of the variational equation at every time.

```lean
theorem added_variation {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c)
    {u : ι → E} {A : ι → E →L[ℝ] E} (hA : ∀ i, IsSelfAdjoint (A i))
    (κ : ι → ℝ) {γ : ℝ → E} (hg : Continuous γ)
    (hs : ∀ t i, c < ‖u i + A i (γ t)‖) (z : Z) (t : ℝ) :
    let F := clippedFlow c fun i => quadraticLoss (toLp 2 (u i, (0 : Z))) (blockOp (A i) (κ i))
    let y := fun s => blockFactor (fun a => addedRate c u A κ (γ a)) s • toLp 2 ((0 : E), z)
    y 0 = toLp 2 (0, z) ∧ HasDerivAt y (fderiv ℝ F (toLp 2 (γ t, 0)) (y t)) t
```

### `full_charpoly`

Expanded time-T polynomial for every flow and every time-T derivative at the chosen base point. Repeated transverse factors are allowed.

```lean
theorem full_charpoly {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → E} {γ : ℝ → E} {T μ ν lam : ℝ}
    (h : FactoredCycle F γ T μ ν lam (Module.finrank ℝ E - 3))
    {Φ : ℝ → E → E} (h0 : ∀ x, Φ 0 x = x)
    (hd : ∀ t x, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t)
    {D : E →L[ℝ] E} (hD : HasFDerivAt (Φ T) D (γ 0)) :
    LinearMap.charpoly (D : E →ₗ[ℝ] E) =
      (X - 1) * (X - C μ) * (X - C ν) * (X - C lam) ^ (Module.finrank ℝ E - 3)
```

## The reciprocal parameter

[Clipping.ReciprocalField](Clipping/ReciprocalField.lean)

Theorem 1(3), Section 3.4. In the eight-loss time variable, the ten-loss perturbation is F − (1/8) pairField. The actual field is 4/5 times this expression. Introduce u = k/M and normalize the pair at cap 1/2, using its cancellation at u = 0. Choosing k large gives a single regular ball in the product of the parameter and state spaces.

```lean
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → E} {B : E →L[ℝ] E} {e : E} {c M R : ℝ}
def perturbed (F : E → E) (c : ℝ) (B : E →L[ℝ] E) (e : E) (M : ℝ) (x : E) :=
  F x - (1 / 8 : ℝ) • pairField c B e M x
def reciprocalField (F : E → E) (c : ℝ) (B : E →L[ℝ] E) (e : E)
    (k : ℝ) (w : ℝ × E) :=
  F w.2 - (1 / 8 : ℝ) • ((2 * c) • pairField (1 / 2) B e 1 ((w.1 / k) • w.2))
```

### `reciprocal_zero`

At parameter zero the normalized pair cancels and the field is F.

```lean
theorem reciprocal_zero (F : E → E) (c : ℝ) (B : E →L[ℝ] E) (e : E) (k : ℝ) (x : E) :
    reciprocalField F c B e k (0, x) = F x
```

### `reciprocal_clip`

For M > 2c and ‖g‖ > M/2, scaling the argument by 1/M and the cap to 1/2 gives exactly the prescribed clipped gradient after multiplication by 2c.

```lean
theorem reciprocal_clip (hc : 0 < c) (hM : 2 * c < M) {g : E} (hg : M / 2 < ‖g‖) :
    (2 * c) • clip (1 / 2) (M⁻¹ • g) = clip c g
```

### `reciprocal_agrees`

Exact agreement with finite M on a fixed ball for all sufficiently large M.

```lean
theorem reciprocal_agrees (F : E → E) (hc : 0 < c) (B : E →L[ℝ] E)
    (he : ‖e‖ = 1) {k : ℝ} (hk : 0 < k) (R : ℝ) :
    ∀ᶠ M : ℝ in atTop, ∀ x : E, ‖x‖ < R →
      reciprocalField F c B e k (k / M, x) = perturbed F c B e M x
```

### `reciprocal_regular`

Scaling k lets a single product ball contain the entire orbit at parameter zero.

```lean
theorem reciprocal_regular (hR : 0 < R) (hF : ContDiffOn ℝ 1 F (Metric.ball 0 R))
    (c : ℝ) (B : E →L[ℝ] E) (he : ‖e‖ = 1) :
    ∃ k > 0, ContDiffOn ℝ 1 (reciprocalField F c B e k) (Metric.ball 0 R)
```

### `perturbed_equation`

The actual ten-loss field, with arbitrary original losses and a self-adjoint pair.

```lean
theorem perturbed_equation [CompleteSpace E] (f : Fin 8 → E → ℝ)
    (c : ℝ) (hB : IsSelfAdjoint B) (e : E) (M : ℝ) (x : E) :
    clippedFlow c (Sum.elim f (fun j => quadraticLoss (![M, -M] j • e) B)) x =
      (4 / 5 : ℝ) • perturbed (clippedFlow c f) c B e M x
```

## Joint dependence on the parameter

[Clipping.ParameterFlow](Clipping/ParameterFlow.lean)

A cutoff of the localized vector field gives a jointly C¹ flow on the product space with u constant. The cutoff agrees on a common neighbourhood of the limiting orbit segment for all times in [0,T+1]. The global C¹ witness ψ represents the prescribed dynamics only in the stated local region.

```lean
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → E} {γ : ℝ → E} {T : ℝ}
```

### `frozen_flow`

Integrate a cutoff field with the parameter as a stationary coordinate. Only the values on the smaller ball enter the resulting local statement.

```lean
theorem frozen_flow {G : ℝ × E → E} {r R : ℝ} (hr : r < R)
    (hs : ContDiffOn ℝ 1 G (Metric.ball 0 R))
    (hb : ∀ t, ‖γ t‖ ≤ r) (hg : ∀ t, HasDerivAt γ (G (0, γ t)) t) (T : ℝ) :
    ∃ ψ : ℝ → ℝ × E → E, ContDiff ℝ 1 (fun q : ℝ × ℝ × E => ψ q.1 q.2) ∧
      (∀ w, ψ 0 w = w.2) ∧ (∀ t, ψ t (0, γ 0) = γ t) ∧
      ∀ᶠ w in 𝓝 ((0 : ℝ), γ 0), ∀ t ∈ Icc 0 T,
        ‖ψ t w‖ < R ∧ HasDerivAt (fun s => ψ s w) (G (w.1, ψ t w)) t
```

### `smooth_shooting`

Smooth dependence near the entire limiting orbit segment. For all sufficiently large M this same C¹ function solves the finite-M equation on a fixed time interval.

```lean
theorem smooth_shooting {c : ℝ} (hc : 0 < c) (B : E →L[ℝ] E) {e : E} (he : ‖e‖ = 1)
    {r R : ℝ} (hr : r < R) (hs : ContDiffOn ℝ 1 F (Metric.ball 0 R))
    (hb : ∀ t, ‖γ t‖ ≤ r) (hg : ∀ t, HasDerivAt γ (F (γ t)) t) (T : ℝ) :
    ∃ k > 0, ∃ ψ : ℝ → ℝ × E → E, ContDiff ℝ 1 (fun q : ℝ × ℝ × E => ψ q.1 q.2) ∧
      (∀ w, ψ 0 w = w.2) ∧ (∀ t, ψ t (0, γ 0) = γ t) ∧
      (∀ᶠ x in 𝓝 (γ 0), ∀ t ∈ Icc 0 (T + 1),
        HasDerivAt (fun s => ψ s (0, x)) (F (ψ t (0, x))) t) ∧
      ∃ U ∈ 𝓝 (γ 0), ∀ᶠ M : ℝ in atTop, ∀ x ∈ U, ∀ t ∈ Icc 0 (T + 1),
        HasDerivAt (fun s => ψ s (k / M, x))
          (perturbed F c B e M (ψ t (k / M, x))) t
```

## Uniform convergence and the fixed point equation

[Clipping.SectionFamily](Clipping/SectionFamily.lean)

The Fréchet derivatives below are spatial derivatives of the maps on a fixed section. Joint C¹ regularity gives uniform convergence of the values and the derivatives on a smaller closed ball. The absence of the eigenvalue 1 gives the inverse required for the implicit function theorem applied to P(u,x) − x. A single adapted norm gives a contraction on a product neighbourhood, so the continued fixed points attract nearby iterates.

```lean
variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
```

### `slice_derivative`

Partial derivative in the section variable.

```lean
theorem slice_derivative {f : ℝ × Y → Z} {u : ℝ} {x : Y}
    (hf : ContDiffAt ℝ 1 f (u, x)) :
    fderiv ℝ (fun y => f (u, y)) x =
      fderiv ℝ f (u, x) ∘L ContinuousLinearMap.inr ℝ ℝ Y
```

### `uniform_slice`

Compactness turns joint continuity along a compact slice into uniform convergence.

```lean
theorem uniform_slice {g : ℝ × Y → Z} {S : Set Y} (hc : IsCompact S)
    (hg : ∀ x ∈ S, ContinuousAt g (0, x)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in 𝓝 (0 : ℝ), ∀ x ∈ S, ‖g (u, x) - g (0, x)‖ < ε
```

```lean
variable [FiniteDimensional ℝ Y]
```

### `uniform_C1_slice`

Uniform C¹ convergence on a fixed closed ball, with the actual spatial Fréchet derivatives.

```lean
theorem uniform_C1_slice {f : ℝ × Y → Z} (hf : ContDiffAt ℝ 1 f (0, 0)) :
    ∃ r > 0, ∀ ε > 0, ∀ᶠ u in 𝓝 (0 : ℝ), ∀ x ∈ Metric.closedBall (0 : Y) r,
      ‖f (u, x) - f (0, x)‖ < ε ∧
      ‖fderiv ℝ (fun y => f (u, y)) x - fderiv ℝ (fun y => f (0, y)) x‖ < ε
```

### `section_residual_invertible`

Invertibility of the spatial derivative of P minus the identity.

```lean
theorem section_residual_invertible {P : ℝ × Y → Y} (hp : ContDiffAt ℝ 1 P (0, 0))
    (hne : ¬ Module.End.HasEigenvalue (fderiv ℝ (fun x => P (0, x)) 0 : Module.End ℝ Y) 1) :
    (fderiv ℝ (fun q : ℝ × Y => P q - q.2) (0, 0) ∘L ContinuousLinearMap.inr ℝ ℝ Y).IsInvertible
```

### `section_fixed_branch`

The second implicit function theorem, now on the section.

```lean
theorem section_fixed_branch {P : ℝ × Y → Y} (hp : ContDiffAt ℝ 1 P (0, 0))
    (hp0 : P (0, 0) = 0)
    (hne : ¬ Module.End.HasEigenvalue (fderiv ℝ (fun x => P (0, x)) 0 : Module.End ℝ Y) 1) :
    ∃ w : ℝ → Y, w 0 = 0 ∧ ContDiffAt ℝ 1 w 0 ∧
      (∀ᶠ u in 𝓝 (0 : ℝ), P (u, w u) = w u) ∧
      ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : Y)), P q = q.2 ↔ w q.1 = q.2
```

### `family_contraction`

A common contraction estimate on a product neighbourhood. The parameter is held equal at the two points in the strict derivative estimate.

```lean
theorem family_contraction {P : ℝ × Y → Y} (hp : ContDiffAt ℝ 1 P (0, 0))
    {N : Y → ℝ} {M q : ℝ} (hN : EquivalentNorm N M) (hq : q ∈ Ioo (0 : ℝ) 1)
    (h : ∀ x, N (fderiv ℝ (fun y => P (0, y)) 0 x) ≤ q * N x) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ∃ U ∈ 𝓝 ((0 : ℝ), (0 : Y)),
      ∀ u x y, (u, x) ∈ U → (u, y) ∈ U →
        N (P (u, x) - P (u, y)) ≤ s * N (x - y)
```

### `contracting_iterates`

Iteration at a fixed parameter stays in any prescribed neighbourhood of the fixed point for sufficiently close starts, with geometric convergence.

```lean
theorem contracting_iterates {P : Y → Y} {a : Y} (hp : P a = a)
    {N : Y → ℝ} {M q : ℝ} (hN : EquivalentNorm N M) (hq : q ∈ Ioo (0 : ℝ) 1)
    (h : ∀ᶠ x in 𝓝 a, N (P x - P a) ≤ q * N (x - a)) {U : Set Y} (hu : U ∈ 𝓝 a) :
    ∀ᶠ x in 𝓝 a, ∀ n : ℕ, P^[n] x ∈ U ∧
      ‖P^[n] x - a‖ ≤ M * ‖x - a‖ * q ^ n
```

### `attracting_branch`

A C¹ local family with the limiting characteristic polynomial has a locally unique attracting C¹ branch of fixed points.

```lean
theorem attracting_branch {P : ℝ × Y → Y} (hp : ContDiffAt ℝ 1 P (0, 0))
    (h0 : P (0, 0) = 0) {μ ν lam : ℝ} {n : ℕ}
    (hm : μ ∈ Ioo (0 : ℝ) 1) (hn : ν ∈ Ioo (0 : ℝ) 1) (hl : lam ∈ Ioo (0 : ℝ) 1)
    (hc : LinearMap.charpoly (fderiv ℝ (fun x => P (0, x)) 0 : Module.End ℝ Y) =
      transversePoly μ ν lam n) :
    ∃ w : ℝ → Y, w 0 = 0 ∧ ContDiffAt ℝ 1 w 0 ∧
      (∀ᶠ q in 𝓝 ((0 : ℝ), (0 : Y)), P q = q.2 ↔ w q.1 = q.2) ∧
      ∃ A > 0, ∃ q ∈ Ioo (0 : ℝ) 1, ∀ᶠ u in 𝓝 (0 : ℝ), P (u, w u) = w u ∧
        ∀ U ∈ 𝓝 (w u), ∀ᶠ x in 𝓝 (w u), ∀ n : ℕ,
          let z := (fun y => P (u, y))^[n] x
          z ∈ U ∧ ‖z - w u‖ ≤ A * ‖x - w u‖ * q ^ n
```

## Returns on a common section

[Clipping.MovingSection](Clipping/MovingSection.lean)

The section remains perpendicular to the original field at p = γ(0). The return of the limiting flow agrees as a germ with the previously constructed Poincaré map. The derivative and its characteristic polynomial therefore agree as well.

```lean
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → E} {γ : ℝ → E} {T : ℝ} {K : ℝ≥0} {Φ : ℝ → E → E}
```

### `segment_agrees`

A solution on a compact forward time interval agrees with the global flow.

```lean
theorem segment_agrees (hl : LipschitzWith K F)
    (hd : ∀ t x, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t) (h0 : ∀ x, Φ 0 x = x)
    {δ : ℝ → E} (hδ : ∀ t ∈ Icc 0 T, HasDerivAt δ (F (δ t)) t) {t : ℝ} (ht : t ∈ Icc 0 T) :
    δ t = Φ t (δ 0)
```

### `moving_section`

A common local time branch and section map for the entire smooth family.

```lean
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
      (fun z => P (0, z)) =ᶠ[𝓝 0] poincareMap (γ 0) L
```

## Persistence by the implicit function theorem

[Clipping.Persistence](Clipping/Persistence.lean)

The branch argument starts with the original eight-loss orbit. `PersistentSection` records dependence of the localized flow and the section returns, uniform C¹ convergence as M → ∞, a C¹ branch in k/M and geometric attraction of the fixed points. The flow is in the original clock, so the physical return time is 5θ/4. The hypotheses allow an arbitrary fixed self-adjoint pair. Positivity, conditioning and mean isotropy are supplied in `balanced_branch`.

```lean
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → E} {γ : ℝ → E} {T : ℝ}
structure PersistentSection (F : E → E) (G : ℝ → E → E) (γ : ℝ → E) (T k : ℝ)
    (ψ : ℝ → ℝ × E → E) (θ : ℝ × transverse (F (γ 0)) → ℝ)
    (P : ℝ × transverse (F (γ 0)) → transverse (F (γ 0)))
    (w : ℝ → transverse (F (γ 0))) : Prop where
  scale : 0 < k
  smooth : ContDiff ℝ 1 (fun q : ℝ × ℝ × E => ψ q.1 q.2)
  start : ∀ a, ψ 0 a = a.2
  base : ∀ t, ψ t (0, γ 0) = γ t
  limitFlow : ∀ᶠ x in 𝓝 (γ 0), ∀ t ∈ Icc 0 (T + 1),
    HasDerivAt (fun s => ψ s (0, x)) (F (ψ t (0, x))) t
  finiteFlow : ∃ U ∈ 𝓝 (γ 0), ∀ᶠ M : ℝ in atTop, ∀ x ∈ U, ∀ t ∈ Icc 0 (T + 1),
    HasDerivAt (fun s => ψ s (k / M, x)) ((5 / 4 : ℝ) • G M (ψ t (k / M, x))) t
  time : θ (0, 0) = T
  timeC1 : ContDiffAt ℝ 1 θ (0, 0)
  returnC1 : ContDiffAt ℝ 1 P (0, 0)
  returnEq : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : transverse (F (γ 0)))),
    ψ (θ q) (q.1, γ 0 + (q.2 : E)) = γ 0 + (P q : E)
  uniqueTime : ∀ᶠ q in 𝓝 (((0 : ℝ), (0 : transverse (F (γ 0)))), T),
    ψ q.2 (q.1.1, γ 0 + (q.1.2 : E)) ∈ sectionThrough (γ 0) (F (γ 0)) ↔ θ q.1 = q.2
  limitReturn : ∃ (Φ : ℝ → E → E) (τ : E → ℝ) (L : E → transverse (F (γ 0))),
    (∀ x, Φ 0 x = x) ∧ (∀ t x, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t) ∧
    SectionReturn Φ (γ 0) (F (γ 0)) T τ L ∧
    (fun z => P (0, z)) =ᶠ[𝓝 0] poincareMap (γ 0) L
  convergence : ∃ r > 0, ∀ ε > 0, ∀ᶠ M : ℝ in atTop,
    ∀ x ∈ Metric.closedBall (0 : transverse (F (γ 0))) r,
      ‖P (k / M, x) - P (0, x)‖ < ε ∧
      ‖fderiv ℝ (fun y => P (k / M, y)) x - fderiv ℝ (fun y => P (0, y)) x‖ < ε
  origin : w 0 = 0
  branch : ContDiffAt ℝ 1 w 0
  uniqueFixed : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : transverse (F (γ 0)))), P q = q.2 ↔ w q.1 = q.2
  attraction : ∃ A > 0, ∃ q ∈ Ioo (0 : ℝ) 1, ∀ᶠ M : ℝ in atTop,
    P (k / M, w (k / M)) = w (k / M) ∧
    ∀ U ∈ 𝓝 (w (k / M)), ∀ᶠ x in 𝓝 (w (k / M)), ∀ n : ℕ,
      let z := (fun y => P (k / M, y))^[n] x
      z ∈ U ∧ ‖z - w (k / M)‖ ≤ A * ‖x - w (k / M)‖ * q ^ n
```

### `pair_persistence`

All sufficiently large finite M, in the chosen dimension, for a fixed original orbit and any fixed self-adjoint pair. No direct construction of a ten-loss orbit is used in this argument.

```lean
theorem pair_persistence {c : ℝ} (hc : 0 < c) {B : E →L[ℝ] E} (hB : IsSelfAdjoint B)
    {e : E} (he : ‖e‖ = 1) {f : Fin 8 → E → ℝ}
    (h : PaperOrbit (clippedFlow c f) γ T) :
    ∃ k ψ θ P w, PersistentSection (clippedFlow c f)
      (fun M => clippedFlow c (Sum.elim f (fun j => quadraticLoss (![M, -M] j • e) B)))
      γ T k ψ θ P w
```

## Physical periods and convergence

[Clipping.PersistentOrbit](Clipping/PersistentOrbit.lean)

The continued fixed points give genuine nonconstant periodic trajectories for all sufficiently large finite M. Their starting points converge to γ(0) and their physical return times to 5T/4. Nonconstancy follows by comparison at the limiting half-period. This argument proves a period and attraction on the common section. Minimal periods, the explicit three types of multipliers and the phase estimate in the single statements come from the direct construction. No identification of these two choices of orbit is needed.

```lean
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → E} {G : ℝ → E → E} {γ : ℝ → E} {T k : ℝ}
    {ψ : ℝ → ℝ × E → E} {θ : ℝ × transverse (F (γ 0)) → ℝ}
    {P : ℝ × transverse (F (γ 0)) → transverse (F (γ 0))}
    {w : ℝ → transverse (F (γ 0))}
```

### `pair_flow_lipschitz`

Lipschitz fields of the actual ten quadratic losses, at every M.

```lean
theorem pair_flow_lipschitz {c : ℝ} (hc : 0 < c) (u : Fin 8 → E)
    {A : Fin 8 → E →L[ℝ] E} (hA : ∀ i, IsSelfAdjoint (A i))
    {B : E →L[ℝ] E} (hB : IsSelfAdjoint B) (e : E) (M : ℝ) :
    ∃ K, LipschitzWith K (clippedFlow c (Sum.elim (fun i => quadraticLoss (u i) (A i))
      (fun j => quadraticLoss (![M, -M] j • e) B)))
```

### `periodic_segment`

A fixed point of a normalized return is periodic in the actual clock.

```lean
theorem periodic_segment {H : E → E} {K : ℝ≥0} (hl : LipschitzWith K H)
    {δ : ℝ → E} (hd : ∀ t ∈ Icc 0 T, HasDerivAt δ ((5 / 4 : ℝ) • H (δ t)) t)
    {s : ℝ} (hs : s ∈ Icc 0 T) (he : δ s = δ 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) (hne : δ t ≠ δ 0) :
    ∃ β : ℝ → E, β 0 = δ 0 ∧ (∀ t, HasDerivAt β (H (β t)) t) ∧
      Function.Periodic β (5 / 4 * s) ∧ β (5 / 4 * t) ≠ β 0
```

### `branch_limit`

Initial points and physical return times converge.

```lean
theorem branch_limit (h : PersistentSection F G γ T k ψ θ P w) :
    Tendsto (fun M => γ 0 + (w (k / M) : E)) atTop (𝓝 (γ 0)) ∧
    Tendsto (fun M => 5 / 4 * θ (k / M, w (k / M))) atTop (𝓝 (5 / 4 * T))
```

### `persistent_orbit`

Nonconstant periodic solutions obtained from the implicit branch, independently of the shifted polar equation. The displayed time is a period.

```lean
theorem persistent_orbit (h : PersistentSection F G γ T k ψ θ P w)
    (ha : AttractingPeriodicOrbit F γ T) (hl : ∀ M, ∃ K, LipschitzWith K (G M)) :
    ∀ᶠ M : ℝ in atTop, 0 < 5 / 4 * θ (k / M, w (k / M)) ∧
      ∃ β : ℝ → E, β 0 = γ 0 + (w (k / M) : E) ∧
        (∀ t, HasDerivAt β (G M (β t)) t) ∧
        Function.Periodic β (5 / 4 * θ (k / M, w (k / M))) ∧ β (5 / 4 * (T / 2)) ≠ β 0
```

## Application to the balanced pair

[Clipping.BalancedBranch](Clipping/BalancedBranch.lean)

Theorem 1(3), Section 3.4. Use `exists_model_isometry` in any dimension d ≥ 3, or `exists_euclidean_isometry` to place the pair on the third axis. The threshold on l uses the same bounds as the direct proof. Choose one original eight-loss orbit before l and M. For every l above the threshold, the losses have the prescribed mean Hessian and a balancing pair with condition numbers below B, with the C¹ return family and nonconstant periodic solutions for every sufficiently large M. The large-M statement is qualitative. The separate direct proof retains its explicit `tenThreshold`.

```lean
variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
```

### `finite_return_regular`

At every sufficiently large M the reciprocal family is a C¹ family in M itself near the section. The time formula uses the physical ten-loss clock.

```lean
theorem finite_return_regular {F : E → E} {G : ℝ → E → E} {γ : ℝ → E} {T k : ℝ}
    {ψ : ℝ → ℝ × E → E} {θ : ℝ × transverse (F (γ 0)) → ℝ}
    {P : ℝ × transverse (F (γ 0)) → transverse (F (γ 0))}
    {w : ℝ → transverse (F (γ 0))} (h : PersistentSection F G γ T k ψ θ P w) :
    ∀ᶠ M : ℝ in atTop,
      ContDiffAt ℝ 1 (fun q : ℝ × transverse (F (γ 0)) => P (k / q.1, q.2)) (M, w (k / M)) ∧
      ContDiffAt ℝ 1 (fun q : ℝ × transverse (F (γ 0)) => 5 / 4 * θ (k / q.1, q.2))
        (M, w (k / M)) ∧ ContDiffAt ℝ 1 (fun m => w (k / m)) M ∧
      ∀ t x, ContDiffAt ℝ 1 (fun q : ℝ × ℝ × E =>
        ψ (4 / 5 * q.2.1) (k / q.1, q.2.2)) (M, t, x)
```

### `balanced_branch`

A fixed original orbit, and its persisting returns and physical periods for the balanced ten-loss family. The direction is the third axis in the model.

```lean
theorem balanced_branch (L : E ≃ₗᵢ[ℝ] WithLp 2 (V ℝ × Z)) {B c : ℝ}
    (hB : K < B) (hc : 0 < c) :
    let A := blockA L c (etaFor B)
    let e := L.symm (toLp 2 (tenAxis, 0))
    let f := fun i => quadraticLoss (blockU L c i) (A i)
    ∃ γ T, PaperOrbit (clippedFlow c f) γ T ∧
      ∀ l > 4 * (B * (2 * c * (a ^ 2 + 3)) - 2 * c) / (5 * (B - 1)),
        let H := balanceOp ((1 / 8 : ℝ) • ∑ i, A i) l
        let G := fun M => clippedFlow c (Sum.elim f (fun j => quadraticLoss (![M, -M] j • e) H))
        IsSelfAdjoint H ∧
        (∀ μ, Module.End.HasEigenvalue (H : E →ₗ[ℝ] E) μ → 0 < μ) ∧
        (∀ μ ν, Module.End.HasEigenvalue (H : E →ₗ[ℝ] E) μ →
          Module.End.HasEigenvalue (H : E →ₗ[ℝ] E) ν → μ < B * ν) ∧
        (1 / 10 : ℝ) • (∑ i, A i + (2 : ℝ) • H) = l • ContinuousLinearMap.id ℝ E ∧
        (∃ m > 0, ∀ b : E, StrongConvexOn univ m (quadraticLoss b H)) ∧
        ∃ k ψ θ P w, PersistentSection (clippedFlow c f) G γ T k ψ θ P w ∧
          ∀ᶠ M : ℝ in atTop, 0 < 5 / 4 * θ (k / M, w (k / M)) ∧
            ∃ β : ℝ → E, β 0 = γ 0 + (w (k / M) : E) ∧
              (∀ t, HasDerivAt β (G M (β t)) t) ∧
              Function.Periodic β (5 / 4 * θ (k / M, w (k / M))) ∧ β (5 / 4 * (T / 2)) ≠ β 0
```

## Not formalized

All three parts of Theorem 1 (along with Lemma 2 and Proposition 3) are formalized above. Section 4 of the paper (Propositions 4, 5, 8, 9 and Corollaries 6, 7: circulation integrability for general curves, averaged speed decay, zero topological entropy, exclusion of finite-length loops, planar convergence, and leading asymptotics of the near-threshold cycle) is proved on paper and checked by independent scripts in `code/`, and is not part of the Lean development.
