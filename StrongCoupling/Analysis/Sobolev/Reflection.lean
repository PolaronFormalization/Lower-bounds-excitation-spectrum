module

public import MathPhys.Analysis.Fourier.Physical
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import StrongCoupling.Analysis.Sobolev

/-!
# Reflections in an affine plane and the two half-spaces
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Set
open scoped InnerProductSpace
namespace StrongCoupling.Analysis.Sobolev

/-- Mathlib's reflection across the orthogonal complement of the normal. -/
def normalReflection (n : ℝ³) :
    ℝ³ ≃ₗᵢ[ℝ] ℝ³ :=
  (ℝ ∙ n)ᗮ.reflection

/-- The affine isometry obtained by conjugating the orthogonal reflection
with translation to the point b n. -/
def halfSpaceReflection (n : ℝ³) (b : ℝ) :
    ℝ³ ≃ᵃⁱ[ℝ] ℝ³ :=
  ((AffineIsometryEquiv.vaddConst ℝ (b • n)).symm.trans
    (normalReflection n).toAffineIsometryEquiv).trans
      (AffineIsometryEquiv.vaddConst ℝ (b • n))

def affineReflectionPlane (n : ℝ³) (b : ℝ) : Set ℝ³ :=
  {x | ⟪n, x⟫_ℝ = b}

def affinePositiveHalfSpace (n : ℝ³) (b : ℝ) : Set ℝ³ :=
  {x | b < ⟪n, x⟫_ℝ}

def affineNegativeHalfSpace (n : ℝ³) (b : ℝ) : Set ℝ³ :=
  {x | ⟪n, x⟫_ℝ < b}

lemma halfSpaceReflection_apply (n x : ℝ³) (b : ℝ) :
    halfSpaceReflection n b x = normalReflection n (x - b • n) + b • n := rfl

lemma normalReflection_apply (n : ℝ³) (hn : ‖n‖ = 1)
    (x : ℝ³) :
    normalReflection n x = x - (2 * ⟪n, x⟫_ℝ) • n := by
  rw [normalReflection, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp only [hn, two_smul, neg_sub]
  module

lemma halfSpaceReflection_apply_of_unit (n : ℝ³) (hn : ‖n‖ = 1)
    (b : ℝ) (x : ℝ³) :
    halfSpaceReflection n b x = x - (2 * (⟪n, x⟫_ℝ - b)) • n := by
  rw [halfSpaceReflection_apply, normalReflection_apply n hn, inner_sub_right,
    inner_smul_right, real_inner_self_eq_norm_sq, hn]
  simp only [one_pow, mul_one]
  module

lemma halfSpaceReflection_normalCoordinate (n : ℝ³) (hn : ‖n‖ = 1)
    (b : ℝ) (x : ℝ³) :
    ⟪n, halfSpaceReflection n b x⟫_ℝ = 2 * b - ⟪n, x⟫_ℝ := by
  rw [halfSpaceReflection_apply_of_unit n hn, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq, hn]
  ring

lemma halfSpaceReflection_involutive (n : ℝ³) (b : ℝ) :
    Function.Involutive (halfSpaceReflection n b) := by
  intro x
  rw [halfSpaceReflection_apply, halfSpaceReflection_apply]
  simp only [add_sub_cancel_right]
  rw [normalReflection, Submodule.reflection_reflection]
  exact sub_add_cancel _ _

lemma halfSpaceReflection_fixed_iff (n : ℝ³) (hn : ‖n‖ = 1)
    (b : ℝ) (x : ℝ³) :
    halfSpaceReflection n b x = x ↔ x ∈ affineReflectionPlane n b := by
  constructor
  · intro hx
    have he := halfSpaceReflection_normalCoordinate n hn b x
    rw [hx] at he
    change ⟪n, x⟫_ℝ = b
    linarith
  · intro hx
    change ⟪n, x⟫_ℝ = b at hx
    rw [halfSpaceReflection_apply_of_unit n hn, hx, sub_self, mul_zero, zero_smul, sub_zero]

lemma halfSpaceReflection_mem_positive_iff (n : ℝ³) (hn : ‖n‖ = 1)
    (b : ℝ) (x : ℝ³) :
    halfSpaceReflection n b x ∈ affinePositiveHalfSpace n b ↔ x ∈ affineNegativeHalfSpace n b := by
  change b < ⟪n, halfSpaceReflection n b x⟫_ℝ ↔ ⟪n, x⟫_ℝ < b
  rw [halfSpaceReflection_normalCoordinate n hn]
  constructor <;> intro h <;> linarith

lemma halfSpaceReflection_mem_negative_iff (n : ℝ³) (hn : ‖n‖ = 1)
    (b : ℝ) (x : ℝ³) :
    halfSpaceReflection n b x ∈ affineNegativeHalfSpace n b ↔ x ∈ affinePositiveHalfSpace n b := by
  change ⟪n, halfSpaceReflection n b x⟫_ℝ < b ↔ b < ⟪n, x⟫_ℝ
  rw [halfSpaceReflection_normalCoordinate n hn]
  constructor <;> intro h <;> linarith

lemma halfSpaceReflection_image_positive (n : ℝ³) (hn : ‖n‖ = 1) (b : ℝ) :
    halfSpaceReflection n b '' affinePositiveHalfSpace n b = affineNegativeHalfSpace n b := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (halfSpaceReflection_mem_negative_iff n hn b y).mpr hy
  · intro hx
    exact ⟨halfSpaceReflection n b x, (halfSpaceReflection_mem_positive_iff n hn b x).mpr hx,
      halfSpaceReflection_involutive n b x⟩

lemma measurePreserving_halfSpaceReflection (n : ℝ³) (b : ℝ) :
    MeasurePreserving (halfSpaceReflection n b) (volume : Measure ℝ³) volume := by
  have hp := (measurePreserving_add_right (volume : Measure ℝ³) (b • n)).comp
    (((normalReflection n).measurePreserving).comp
      (measurePreserving_sub_right (volume : Measure ℝ³) (b • n)))
  convert hp using 1
  funext x
  rfl

lemma isClosed_affineReflectionPlane (n : ℝ³) (b : ℝ) :
    IsClosed (affineReflectionPlane n b) :=
  isClosed_eq ((innerSL ℝ n).continuous) continuous_const

lemma isOpen_affinePositiveHalfSpace (n : ℝ³) (b : ℝ) :
    IsOpen (affinePositiveHalfSpace n b) :=
  isOpen_lt continuous_const ((innerSL ℝ n).continuous)

lemma isOpen_affineNegativeHalfSpace (n : ℝ³) (b : ℝ) :
    IsOpen (affineNegativeHalfSpace n b) :=
  isOpen_lt ((innerSL ℝ n).continuous) continuous_const

/-- The boundary plane is null, proved from a proper coordinate kernel. -/
lemma volume_affineReflectionPlane (n : ℝ³) (hn : ‖n‖ = 1) (b : ℝ) :
    (volume : Measure ℝ³) (affineReflectionPlane n b) = 0 := by
  let T : ℝ³ →L[ℝ] ℝ := innerSL ℝ n
  have hproper : T.toLinearMap.ker ≠ ⊤ := by
    intro htop
    have hv : n ∈ T.toLinearMap.ker := by rw [htop]; trivial
    have he := LinearMap.mem_ker.mp hv
    simp [T, hn] at he
  have hnull := MeasureTheory.Measure.addHaar_submodule
    (volume : Measure ℝ³) T.toLinearMap.ker hproper
  have he : affineReflectionPlane n b =
      (fun x : ℝ³ => x - b • n) ⁻¹' (T.toLinearMap.ker : Set _) := by
    ext x
    change ⟪n, x⟫_ℝ = b ↔ ⟪n, x - b • n⟫_ℝ = 0
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn]
    simp only [one_pow, mul_one, sub_eq_zero]
  rw [he, (measurePreserving_sub_right (volume : Measure ℝ³) (b • n)).measure_preimage
    T.isClosed_ker.measurableSet.nullMeasurableSet]
  exact hnull

end StrongCoupling.Analysis.Sobolev

end
