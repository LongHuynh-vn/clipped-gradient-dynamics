module

public import Clipping.ModelFactors

@[expose] public section
noncomputable section
namespace Clipping
open WithLp Set Filter Polynomial
open scoped Topology NNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Affine section through p with normal v. -/
def sectionThrough (p v : E) : Set E := {x | ⟪x - p, v⟫ = 0}

/-- Tangent space of the section, in coordinates centered at p. -/
def transverse (v : E) : Submodule ℝ E := (innerSL ℝ v).ker

theorem transverse_iff {v x : E} : x ∈ transverse v ↔ ⟪v, x⟫ = 0 := Iff.rfl

/-- Coordinate along v, normalized to take value 1 at v. -/
def along (v : E) : E →L[ℝ] ℝ := ⟪v, v⟫⁻¹ • innerSL ℝ v

theorem along_self {v : E} (hv : v ≠ 0) : along v v = 1 :=
  inv_mul_cancel₀ (inner_self_ne_zero.mpr hv)

theorem along_transverse {v : E} (x : transverse v) : along v x = 0 := by
  change ⟪v, v⟫⁻¹ * ⟪v, (x : E)⟫ = 0
  rw [transverse_iff.mp x.property, mul_zero]

theorem section_iff {v p x : E} (hv : v ≠ 0) :
    x ∈ sectionThrough p v ↔ along v (x - p) = 0 := by
  change ⟪x - p, v⟫ = 0 ↔ ⟪v, v⟫⁻¹ * ⟪v, x - p⟫ = 0
  rw [real_inner_comm, mul_eq_zero, or_iff_right (inv_ne_zero (inner_self_ne_zero.mpr hv))]

/-- Orthogonal projection with values in the actual tangent space. -/
def across {v : E} (hv : v ≠ 0) : E →L[ℝ] transverse v :=
  (ContinuousLinearMap.id ℝ E - (along v).smulRight v).codRestrict (transverse v) fun x => by
    change x - along v x • v ∈ transverse v
    rw [transverse_iff, inner_sub_right, real_inner_smul_right]
    change ⟪v, x⟫ - (⟪v, v⟫⁻¹ * ⟪v, x⟫) * ⟪v, v⟫ = 0
    field_simp [inner_self_ne_zero.mpr hv]
    ring

theorem across_val {v : E} (hv : v ≠ 0) (x : E) :
    (across hv x : E) = x - along v x • v := rfl

theorem across_self {v : E} (hv : v ≠ 0) : across hv v = 0 := by
  apply Subtype.ext
  simp [across_val, along_self hv]

theorem across_transverse {v : E} (hv : v ≠ 0) (x : transverse v) : across hv x = x := by
  apply Subtype.ext
  rw [across_val, along_transverse, zero_smul, sub_zero]

/-- Splitting off the flow line. -/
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

/-- A fixed flow vector and the transverse derivative determine the characteristic
polynomial. The first row may contain arbitrary shear. -/
theorem section_charpoly {v : E} (hv : v ≠ 0) (D : E →L[ℝ] E)
    (A : transverse v →L[ℝ] transverse v) (hf : D v = v)
    (ha : ∀ x : transverse v, across hv (D x) = A x) :
    LinearMap.charpoly (D : E →ₗ[ℝ] E) = (X - C 1) *
      LinearMap.charpoly (A : transverse v →ₗ[ℝ] transverse v) := by
  classical
  let L := (sectionSplit hv).conj (D : E →ₗ[ℝ] E)
  have hl (a : ℝ) : L (a, 0) = (a, 0) := by
    change (along v (D (a • v + ((0 : transverse v) : E))),
      across hv (D (a • v + ((0 : transverse v) : E)))) = _
    simp [hf, along_self hv, across_self hv]
  have hr (x : transverse v) : (L (0, x)).2 = A x := by
    change across hv (D ((0 : ℝ) • v + (x : E))) = A x
    rw [zero_smul, zero_add, ha]
  let b := Module.Free.chooseBasis ℝ ℝ
  let d := Module.Free.chooseBasis ℝ (transverse v)
  have h11 : LinearMap.fst ℝ ℝ (transverse v) ∘ₗ L ∘ₗ LinearMap.inl ℝ ℝ (transverse v) =
      LinearMap.id := LinearMap.ext fun a => congrArg Prod.fst (hl a)
  have h21 : LinearMap.snd ℝ ℝ (transverse v) ∘ₗ L ∘ₗ LinearMap.inl ℝ ℝ (transverse v) =
      0 := LinearMap.ext fun a => congrArg Prod.snd (hl a)
  have h22 : LinearMap.snd ℝ ℝ (transverse v) ∘ₗ L ∘ₗ LinearMap.inr ℝ ℝ (transverse v) =
      A.toLinearMap := LinearMap.ext hr
  have hid : LinearMap.charpoly (LinearMap.id : ℝ →ₗ[ℝ] ℝ) = X - C 1 := by
    simpa using scalar_charpoly (Z := ℝ) 1
  rw [← LinearEquiv.charpoly_conj (sectionSplit hv), ← LinearMap.charpoly_toMatrix L (b.prod d),
    LinearMap.toMatrix_prod_eq_fromBlocks, h11, h21, h22, map_zero,
    Matrix.charpoly_fromBlocks_zero₂₁, LinearMap.charpoly_toMatrix, LinearMap.charpoly_toMatrix, hid]

end Clipping
