# The Sharp Condition-Number Threshold for Periodic Orbits in Per-Sample Clipped Gradient Flow

This index maps 96 Lean theorems to the paper’s numbered results. Section 2 develops the trace and circulation estimates for Theorem 1(1). Section 3 gives the eight-quadratic construction for Theorem 1(2) and the mean-conditioning extension for Theorem 1(3). Proposition 3 in Section 3.3 gives the explicit parameter choice.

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

**Section 3.3, proof of Proposition 3.** The continuous self-map of the scaled radius interval [1/5,1] has a fixed point. Lean proves the intermediate value argument for any such map, assuming continuity and the self-map property. Construction of the one-turn map is separate.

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

**Section 3.3, variational formula in Proposition 3.** The exponential of the integral of a continuous, strictly negative function on [0,2π] lies in (0,1). The intended integrand is ∂ℓ(ηP/Q) along a returning trajectory. Identifying this expression with the return-map derivative requires the variational equation.

```lean
theorem multiplier_range (d : ℝ → ℝ) (hc : ContinuousOn d (Set.Icc 0 (2 * Real.pi)))
    (hn : ∀ t ∈ Set.Icc 0 (2 * Real.pi), d t < 0) :
    Real.exp (∫ t in (0 : ℝ)..(2 * Real.pi), d t) ∈ Set.Ioo (0 : ℝ) 1
```

## Not formalized

- **From losses to the local field.** The plane lemmas start from the clipped derivative formula and an adapted frame. They do not construct that frame from an arbitrary plane, differentiate the clipping rule, prove the almost-everywhere seam claim, or construct an inward ball. The finite weighted inequality is pointwise.
- **From the local field to a periodic-orbit contradiction.** The proofs cover the tangent calculation, the integral inequalities and the final scalar implication. They do not construct a flow or spanning surface, prove Stokes’ identity for it, justify differentiation under its integral, or handle smoothing and the limiting nonzero circulation. Theorem 1(1) as a whole remains outside scope, as do the related energy bounds for open trajectories and finite Euler steps.
- **Analytic remainders.** The radial polynomial uses the paper’s binomial truncation. The complex norm bound applies to any square root at a point. The holomorphic branch, Cauchy coefficient and derivative estimates, and the identification of the normalized drift errors with the shifted Taylor tails are not proved here. The numerical estimates on E₃ and E₄ themselves are unconditional on the paper’s parameter interval. The drift signs require the displayed error hypotheses.
- **Dynamics above the threshold.** The field identities give tangency, oddness and saturation. The flow, forward invariance of the annulus, construction and continuity of the one-turn map, and its variational equation remain outside scope. The fixed-point and multiplier lemmas apply once those inputs are supplied. Existence and hyperbolicity of the periodic orbit are not proved here.
- **The ten-loss construction.** The balancing result covers positive definiteness, the individual condition-number budget and the exact mean identity. The convergence of the two additional clipped terms in C¹ and persistence of the orbit under that perturbation remain outside scope.
