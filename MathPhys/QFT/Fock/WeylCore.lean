module

public import MathPhys.QFT.Fock.ExponentialTotality
public import MathPhys.QFT.Fock.ExponentialInner
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Weyl isometry on exponential vectors

The displacement prescription multiplies `exponential (g+f)` by
`exp(-‖f‖²/2-⟪f,g⟫)`. Its Gram matrix is exactly that of the exponential
vectors, so it descends to their actual algebraic span and extends by
density to a Fock-space isometry.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace Fock

def Weyl.coefficient (f g : OneParticleSpace) : ℂ :=
  Complex.exp (-((‖f‖^2:ℝ):ℂ)/2-⟪f,g⟫_ℂ)

def Weyl.shiftedExponential (f g : OneParticleSpace) : Space :=
  Weyl.coefficient f g • exponential (g+f)

theorem Weyl.shiftedExponential_inner (f g h : OneParticleSpace) :
    ⟪Weyl.shiftedExponential f g, Weyl.shiftedExponential f h⟫_ℂ = ⟪exponential g,exponential h⟫_ℂ := by
  unfold Weyl.shiftedExponential Weyl.coefficient
  rw [inner_smul_left,inner_smul_right,exponential_inner,exponential_inner]
  rw [← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hff : ⟪f,f⟫_ℂ = ((‖f‖^2:ℝ):ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    exact (RCLike.ofReal_pow (K := ℂ) ‖f‖ 2).symm
  simp only [map_sub,inner_conj_symm,
    inner_add_left,inner_add_right,hff]
  simp only [map_div₀, map_neg, map_pow, map_ofNat, Complex.conj_ofReal, Complex.ofReal_pow]
  ring


theorem Weyl.combination_inner (f : OneParticleSpace) (c d : OneParticleSpace →₀ ℂ) :
    ⟪Finsupp.linearCombination ℂ (Weyl.shiftedExponential f) c,
      Finsupp.linearCombination ℂ (Weyl.shiftedExponential f) d⟫_ℂ =
    ⟪Finsupp.linearCombination ℂ exponential c,
      Finsupp.linearCombination ℂ exponential d⟫_ℂ := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum_inner, Finsupp.inner_sum,
    inner_smul_left, inner_smul_right, Weyl.shiftedExponential_inner]

theorem Weyl.combination_norm (f : OneParticleSpace) (c : OneParticleSpace →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ (Weyl.shiftedExponential f) c‖ =
      ‖Finsupp.linearCombination ℂ exponential c‖ := by
  have h := congrArg (fun z : ℂ => RCLike.re z) (Weyl.combination_inner f c c)
  rw [← norm_sq_eq_re_inner (𝕜 := ℂ), ← norm_sq_eq_re_inner (𝕜 := ℂ)] at h
  nlinarith [norm_nonneg (Finsupp.linearCombination ℂ (Weyl.shiftedExponential f) c),
    norm_nonneg (Finsupp.linearCombination ℂ exponential c)]


def Weyl.input : (OneParticleSpace →₀ ℂ) →ₗ[ℂ] Space :=
  Finsupp.linearCombination ℂ exponential

def Weyl.output (f : OneParticleSpace) : (OneParticleSpace →₀ ℂ) →ₗ[ℂ] Space :=
  Finsupp.linearCombination ℂ (Weyl.shiftedExponential f)

theorem Weyl.core_kernel (f : OneParticleSpace) :
    LinearMap.ker Weyl.input.rangeRestrict ≤ LinearMap.ker (Weyl.output f) := by
  intro c hc
  have hi : Weyl.input c = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hc)
  rw [LinearMap.mem_ker]
  apply norm_eq_zero.mp
  change ‖Finsupp.linearCombination ℂ (Weyl.shiftedExponential f) c‖ = 0
  rw [Weyl.combination_norm]
  change ‖Weyl.input c‖ = 0
  rw [hi, norm_zero]

def Weyl.algebraic (f : OneParticleSpace) : LinearMap.range Weyl.input →ₗ[ℂ] Space :=
  (Weyl.input.rangeRestrict.liftOfSurjective Weyl.input.surjective_rangeRestrict)
    ⟨Weyl.output f, Weyl.core_kernel f⟩

theorem Weyl.algebraic_apply (f : OneParticleSpace) (c : OneParticleSpace →₀ ℂ) :
    Weyl.algebraic f (Weyl.input.rangeRestrict c) = Weyl.output f c :=
  LinearMap.equivOfSurjective_apply _ _

theorem Weyl.algebraic_norm (f : OneParticleSpace) (u : LinearMap.range Weyl.input) :
    ‖Weyl.algebraic f u‖ = ‖(u : Space)‖ := by
  obtain ⟨c, rfl⟩ := Weyl.input.surjective_rangeRestrict u
  rw [Weyl.algebraic_apply]
  exact Weyl.combination_norm f c


theorem Weyl.core_range : LinearMap.range Weyl.input = exponentialSpan ⊤ := by
  rw [Weyl.input, Finsupp.range_linearCombination, exponentialSpan]
  congr 1
  ext u
  simp only [Set.mem_range, Set.mem_ofPred_eq, Submodule.mem_top, true_and]
  exact ⟨fun ⟨g,h⟩ => ⟨g,h.symm⟩, fun ⟨g,h⟩ => ⟨g,h.symm⟩⟩

theorem Weyl.core_dense : DenseRange (LinearMap.range Weyl.input).subtype := by
  change Dense (Set.range (Subtype.val : LinearMap.range Weyl.input → Space))
  rw [Subtype.range_coe_subtype]
  rw [Weyl.core_range]
  exact exponentialSpan_dense ⊤ (by simp)

def Weyl.isometry (f : OneParticleSpace) : Space →ₗᵢ[ℂ] Space :=
  (Weyl.algebraic f).extendOfIsometry Weyl.core_dense (Weyl.algebraic_norm f)

theorem Weyl.isometry_core (f : OneParticleSpace) (u : LinearMap.range Weyl.input) :
    Weyl.isometry f (u : Space) = Weyl.algebraic f u :=
  LinearMap.extendOfIsometry_eq _ _ _ u

theorem Weyl.isometry_exponential (f g : OneParticleSpace) :
    Weyl.isometry f (exponential g) = Weyl.shiftedExponential f g := by
  have hi : Weyl.input (Finsupp.single g 1) = exponential g := by
    simp [Weyl.input]
  rw [← hi]
  change Weyl.isometry f ((Weyl.input.rangeRestrict (Finsupp.single g 1) : LinearMap.range Weyl.input) : Space) = _
  rw [Weyl.isometry_core, Weyl.algebraic_apply]
  simp [Weyl.output]


end Fock
