module

public import MathPhys.Analysis.Measure.L2
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Bounded operator fields on Bochner L²

An operator field is strongly measurable in operator norm and essentially
uniformly bounded. It defines a bounded multiplication operator on Bochner
L² by `(M u)(x) = M(x) u(x)` almost everywhere. Pointwise injectivity,
adjoints and positivity pass to the L² operator. All action statements
respect the almost-everywhere quotient used for L² functions.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace MathPhys

/-- An essentially bounded field of operators, measurable in operator norm. -/
structure OperatorField {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] where
  operator : X → E →L[ℂ] F
  measurable : AEStronglyMeasurable operator μ
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  norm_le : ∀ᵐ x ∂μ, ‖operator x‖ ≤ bound

namespace OperatorField

variable {X E F : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

instance : CoeFun (OperatorField μ E F) (fun _ => X → E →L[ℂ] F) := ⟨operator⟩

variable (M : OperatorField μ E F)

theorem apply_memLp (u : L2 X E μ) : MemLp (fun x => M x (u x)) 2 μ := by
  apply (Lp.memLp u).of_le_mul
  · exact ((continuous_fst : Continuous (fun p : (E →L[ℂ] F) × E => p.1)).clm_apply
      continuous_snd).comp_aestronglyMeasurable (M.measurable.prodMk (Lp.aestronglyMeasurable u))
  · exact M.norm_le.mono (fun x hx => (M x).le_of_opNorm_le hx (u x))

private def applyL2 (u : L2 X E μ) : L2 X F μ :=
  (M.apply_memLp u).toLp (fun x => M x (u x))

private theorem applyL2_ae (u : L2 X E μ) :
    M.applyL2 u =ᵐ[μ] fun x => M x (u x) := (M.apply_memLp u).coeFn_toLp

private def linearMap : L2 X E μ →ₗ[ℂ] L2 X F μ where
  toFun := M.applyL2
  map_add' u v := by
    apply Lp.ext
    filter_upwards [M.applyL2_ae (u + v), M.applyL2_ae u, M.applyL2_ae v,
      Lp.coeFn_add u v, Lp.coeFn_add (M.applyL2 u) (M.applyL2 v)] with x h₁ h₂ h₃ h₄ h₅
    simp only [h₁, h₄, h₅, Pi.add_apply, h₂, h₃, map_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [M.applyL2_ae (c • u), M.applyL2_ae u,
      Lp.coeFn_smul c u, Lp.coeFn_smul c (M.applyL2 u)] with x h₁ h₂ h₃ h₄
    simp only [RingHom.id_apply, h₁, h₃, h₄, Pi.smul_apply, h₂, map_smul]

private theorem applyL2_norm (u : L2 X E μ) : ‖M.applyL2 u‖ ≤ M.bound * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [M.applyL2_ae u, M.norm_le] with x h₁ h₂
  rw [h₁]
  exact (M x).le_of_opNorm_le h₂ (u x)

/-- Multiplication by the operator field on Bochner L². -/
@[no_expose] def toL2 : L2 X E μ →L[ℂ] L2 X F μ :=
  (linearMap M).mkContinuous M.bound (applyL2_norm M)

theorem toL2_apply (u : L2 X E μ) : M.toL2 u =ᵐ[μ] fun x => M x (u x) :=
  M.applyL2_ae u

theorem toL2_norm_le : ‖M.toL2‖ ≤ M.bound :=
  M.toL2.opNorm_le_bound M.bound_nonneg M.applyL2_norm

theorem toL2_eq_iff (u : L2 X E μ) (v : L2 X F μ) :
    M.toL2 u = v ↔ ∀ᵐ x ∂μ, M x (u x) = v x := by
  constructor
  · intro h
    filter_upwards [M.toL2_apply u] with x hx
    rw [h] at hx
    exact hx.symm
  · intro h
    exact Lp.ext ((M.toL2_apply u).trans h)

/-- Pointwise injectivity outside a null set implies injectivity on L². -/
theorem toL2_injective (h : ∀ᵐ x ∂μ, Function.Injective (M x)) :
    Function.Injective M.toL2 := by
  intro u v huv
  apply Lp.ext
  have he : ∀ᵐ x ∂μ, M x (u x) = M x (v x) :=
    (M.toL2_apply u).symm.trans (huv ▸ M.toL2_apply v)
  exact h.mp (he.mono (fun x hx hi => hi hx))

theorem toL2_congr (N : OperatorField μ E F) (h : ∀ᵐ x ∂μ, M x = N x) :
    M.toL2 = N.toL2 := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [M.toL2_apply u, N.toL2_apply u, h] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃]

end OperatorField

namespace OperatorField

variable {X E F : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The pointwise adjoint is again a bounded measurable operator field. -/
def adjoint (M : OperatorField μ E F) : OperatorField μ F E where
  operator x := (M x).adjoint
  measurable := ContinuousLinearMap.adjoint.continuous.comp_aestronglyMeasurable M.measurable
  bound := M.bound
  bound_nonneg := M.bound_nonneg
  norm_le := M.norm_le.mono (fun x hx =>
    (ContinuousLinearMap.adjoint.norm_map (M x)).le.trans hx)

@[simp] theorem adjoint_apply (M : OperatorField μ E F) (x : X) :
    M.adjoint x = (M x).adjoint := rfl

/-- Taking adjoints commutes with operator-valued multiplication on L². -/
theorem toL2_adjoint (M : OperatorField μ E F) : M.toL2.adjoint = M.adjoint.toL2 := by
  apply Eq.symm
  apply (ContinuousLinearMap.eq_adjoint_iff M.adjoint.toL2 M.toL2).mpr
  intro v u
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [M.adjoint.toL2_apply v, M.toL2_apply u] with x h₁ h₂
  rw [h₁, h₂, adjoint_apply]
  exact (M x).adjoint_inner_left (u x) (v x)

/-- Almost-everywhere self-adjointness passes to the bounded operator on L². -/
theorem toL2_adjoint_eq (M : OperatorField μ E E)
    (h : ∀ᵐ x ∂μ, (M x).adjoint = M x) : M.toL2.adjoint = M.toL2 := by
  rw [M.toL2_adjoint]
  exact M.adjoint.toL2_congr M h

omit [CompleteSpace E] in
/-- Pointwise nonnegativity passes through the L² integral pairing. -/
theorem toL2_nonneg (M : OperatorField μ E E)
    (h : ∀ᵐ x ∂μ, ∀ v : E, 0 ≤ (⟪v, M x v⟫_ℂ).re) (u : L2 X E μ) :
    0 ≤ (⟪u, M.toL2 u⟫_ℂ).re := by
  change 0 ≤ RCLike.re (⟪u, M.toL2 u⟫_ℂ)
  rw [MeasureTheory.L2.inner_def, ← integral_re
    (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) u (M.toL2 u))]
  apply integral_nonneg_of_ae
  filter_upwards [M.toL2_apply u, h] with x hx hp
  rw [hx]
  exact hp (u x)

end OperatorField
end MathPhys
