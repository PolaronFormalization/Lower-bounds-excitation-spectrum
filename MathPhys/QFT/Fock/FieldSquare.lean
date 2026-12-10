module

public import MathPhys.QFT.Fock.FieldNumberBounds

/-!
# Products of fields on the number operator domain

For `u∈D(N)`, the actual vector `φ(g)u` belongs to `D(N¹ᐟ²)`, so
`φ(f)φ(g)u` is well-defined. The bound is `6‖f‖‖g‖‖(N+1)u‖`.
The corresponding normalized graph maps are bounded operators on Fock
space. The same intermediate domain estimate holds for skew fields.
-/

@[expose] public section

noncomputable section

namespace Fock

def fieldNumberRoot (f : OneParticleSpace) (u : number.domain) : NumberRoot :=
  creationNumberRoot f u + annihilationNumberRoot f u

@[simp] theorem fieldNumberRoot_coe (f : OneParticleSpace) (u : number.domain) :
    (fieldNumberRoot f u : Space) = field f (numberRootInput u) := rfl

theorem field_number_mem_root (f : OneParticleSpace) (u : number.domain) :
    field f (numberRootInput u) ∈ (numberPower (1 / 2)).domain := (fieldNumberRoot f u).property

theorem fieldNumberRoot_bound (f : OneParticleSpace) (u : number.domain) :
    ‖shiftedNumberPower (1 / 2) (shiftedRootInput (fieldNumberRoot f u))‖ ≤
      3 * ‖f‖ * ‖numberGraphCoordinates u‖ := by
  change ‖((shiftedNumberPower (1 / 2)).toFun.comp shiftedRootInput)
    (creationNumberRoot f u + annihilationNumberRoot f u)‖ ≤ _
  rw [map_add]
  calc
    _ ≤ ‖shiftedNumberPower (1 / 2) (shiftedRootInput (creationNumberRoot f u))‖ +
        ‖shiftedNumberPower (1 / 2) (shiftedRootInput (annihilationNumberRoot f u))‖ := norm_add_le _ _
    _ ≤ (2 * ‖f‖ * ‖numberGraphCoordinates u‖) + (‖f‖ * ‖numberGraphCoordinates u‖) :=
      add_le_add (creationNumberRoot_bound f u) (annihilationNumberRoot_bound f u)
    _ = _ := by ring

def skewNumberRoot (f : OneParticleSpace) (u : number.domain) : NumberRoot :=
  creationNumberRoot f u - annihilationNumberRoot f u

@[simp] theorem skewNumberRoot_coe (f : OneParticleSpace) (u : number.domain) :
    (skewNumberRoot f u : Space) = skewField f (numberRootInput u) := rfl

theorem skewNumberRoot_bound (f : OneParticleSpace) (u : number.domain) :
    ‖shiftedNumberPower (1 / 2) (shiftedRootInput (skewNumberRoot f u))‖ ≤
      3 * ‖f‖ * ‖numberGraphCoordinates u‖ := by
  change ‖((shiftedNumberPower (1 / 2)).toFun.comp shiftedRootInput)
    (creationNumberRoot f u - annihilationNumberRoot f u)‖ ≤ _
  rw [map_sub]
  calc
    _ ≤ ‖shiftedNumberPower (1 / 2) (shiftedRootInput (creationNumberRoot f u))‖ +
        ‖shiftedNumberPower (1 / 2) (shiftedRootInput (annihilationNumberRoot f u))‖ := norm_sub_le _ _
    _ ≤ (2 * ‖f‖ * ‖numberGraphCoordinates u‖) + (‖f‖ * ‖numberGraphCoordinates u‖) :=
      add_le_add (creationNumberRoot_bound f u) (annihilationNumberRoot_bound f u)
    _ = _ := by ring

def fieldNumberRootLinear (f : OneParticleSpace) : number.domain →ₗ[ℂ] NumberRoot :=
  ((field f).toFun.comp numberRootInclusion).codRestrict _ (fun u => by
    change field f (numberRootInclusion u) ∈ (numberPower (1 / 2)).domain
    rw [numberRootInclusion_apply]
    exact field_number_mem_root f u)

@[simp] theorem fieldNumberRootLinear_apply (f : OneParticleSpace) (u : number.domain) :
    fieldNumberRootLinear f u = fieldNumberRoot f u := by
  apply Subtype.ext
  change field f (numberRootInclusion u) = field f (numberRootInput u)
  rw [numberRootInclusion_apply]

/-- The literal composition of fields on a proved common operator domain. -/
def fieldProduct (f g : OneParticleSpace) : number.domain →ₗ[ℂ] Space :=
  (field f).toFun.comp (fieldNumberRootLinear g)

@[simp] theorem fieldProduct_apply (f g : OneParticleSpace) (u : number.domain) :
    fieldProduct f g u = field f (fieldNumberRoot g u) := by
  change field f (fieldNumberRootLinear g u) = _
  rw [fieldNumberRootLinear_apply]

theorem fieldProduct_bound (f g : OneParticleSpace) (u : number.domain) :
    ‖fieldProduct f g u‖ ≤ 6 * ‖f‖ * ‖g‖ * ‖numberGraphCoordinates u‖ := by
  rw [fieldProduct_apply]
  calc
    _ ≤ 2 * ‖f‖ * ‖shiftedNumberPower (1 / 2) (shiftedRootInput (fieldNumberRoot g u))‖ :=
      field_norm_le f (fieldNumberRoot g u)
    _ ≤ (2 * ‖f‖) * (3 * ‖g‖ * ‖numberGraphCoordinates u‖) :=
      mul_le_mul_of_nonneg_left (fieldNumberRoot_bound g u) (by positivity)
    _ = _ := by ring

theorem field_square_bound (f : OneParticleSpace) (u : number.domain) :
    ‖field f (fieldNumberRoot f u)‖ ≤ 6 * ‖f‖ ^ 2 * ‖numberGraphCoordinates u‖ := by
  simpa only [fieldProduct_apply, pow_two, mul_assoc] using fieldProduct_bound f f u

theorem numberGraphCoordinates_input (u : Space) : numberGraphCoordinates (numberGraphInput u) = u := by
  apply lp.ext
  funext n
  rw [numberGraphCoordinates_apply, numberGraphInput_coe, numberGraphEmbedding_apply, smul_smul,
    ← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity : (n : ℝ) + 1 ≠ 0),
    Complex.ofReal_one, one_smul]

/-- `φ(f)φ(g)(N+1)⁻¹` is bounded, with its graph interpretation proved above. -/
def fieldProductMap (f g : OneParticleSpace) : Space →L[ℂ] Space :=
  ((fieldProduct f g).comp numberGraphInput).mkContinuous (6 * ‖f‖ * ‖g‖) (fun u => by
    change ‖fieldProduct f g (numberGraphInput u)‖ ≤ (6 * ‖f‖ * ‖g‖) * ‖u‖
    simpa only [numberGraphCoordinates_input] using fieldProduct_bound f g (numberGraphInput u))

@[simp] theorem fieldProductMap_apply (f g : OneParticleSpace) (u : Space) :
    fieldProductMap f g u = field f (fieldNumberRoot g (numberGraphInput u)) :=
  fieldProduct_apply f g (numberGraphInput u)

theorem fieldProductMap_norm_le (f g : OneParticleSpace) : ‖fieldProductMap f g‖ ≤ 6 * ‖f‖ * ‖g‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  change ‖fieldProduct f g (numberGraphInput u)‖ ≤ _
  simpa only [numberGraphCoordinates_input] using fieldProduct_bound f g (numberGraphInput u)

end Fock
