module

public import MathPhys.QFT.Fock.ExponentialField
public import MathPhys.QFT.Fock.ExponentialInner
public import MathPhys.QFT.Fock.Weyl

/-!
# Second quantization of a one-particle unitary

Each symmetric sector is determined by its diagonal tensor powers. Their
Gram matrix gives the induced unitary without any choice of a basis.
The construction preserves all number-power domains.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open scoped InnerProductSpace ENNReal

namespace Fock

/-- Inner products with diagonal tensors separate vectors in every sector,
including the scalar vacuum sector. -/
theorem tensorPower_inner_ext {n : ℕ} {u v : Sector n}
    (h : ∀ f, ⟪u, tensorPower n f⟫_ℂ = ⟪v, tensorPower n f⟫_ℂ) : u = v := by
  have hs : (lp.single 2 n u : Space) = lp.single 2 n v := by
    apply exponential_inner_ext
    intro f
    rw [lp.inner_single_left, lp.inner_single_left, exponential_apply, exponentialSector,
      inner_smul_right, inner_smul_right, h]
  simpa only [lp.single_apply_self] using congrArg (fun x : Space => x n) hs

theorem tensorPower_span_dense (n : ℕ) :
    Dense (Submodule.span ℂ (Set.range (tensorPower n)) : Set (Sector n)) := by
  let V := Submodule.span ℂ (Set.range (tensorPower n))
  change Dense (V : Set (Sector n))
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    ← Submodule.orthogonal_eq_bot_iff, Submodule.orthogonal_closure]
  apply le_antisymm _ bot_le
  intro u hu
  rw [Submodule.mem_bot]
  apply tensorPower_inner_ext
  intro f
  rw [inner_zero_left]
  exact (V.mem_orthogonal' u).mp hu _ (Submodule.subset_span (Set.mem_range_self f))

variable (U : OneParticleSpace ≃ₗᵢ[ℂ] OneParticleSpace) (n : ℕ)

namespace UnitaryLift

def input : (OneParticleSpace →₀ ℂ) →ₗ[ℂ] Sector n :=
  Finsupp.linearCombination ℂ (tensorPower n)

def output : (OneParticleSpace →₀ ℂ) →ₗ[ℂ] Sector n :=
  Finsupp.linearCombination ℂ (fun f => tensorPower n (U f))

theorem norm_eq (c : OneParticleSpace →₀ ℂ) :
    ‖output U n c‖ = ‖input n c‖ := by
  have h : ⟪output U n c, output U n c⟫_ℂ = ⟪input n c, input n c⟫_ℂ := by
    simp only [output, input, Finsupp.linearCombination_apply, Finsupp.sum_inner,
      Finsupp.inner_sum, inner_smul_left, inner_smul_right, tensorPower_inner, U.inner_map_map]
  have he := congrArg (fun z : ℂ => RCLike.re z) h
  rw [← norm_sq_eq_re_inner (𝕜 := ℂ), ← norm_sq_eq_re_inner (𝕜 := ℂ)] at he
  nlinarith [norm_nonneg (output U n c), norm_nonneg (input n c)]

theorem ker_le :
    LinearMap.ker (input n).rangeRestrict ≤ LinearMap.ker (output U n) := by
  intro c hc
  have h : input n c = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hc)
  rw [LinearMap.mem_ker, ← norm_eq_zero, norm_eq, h, norm_zero]

def algebraic : LinearMap.range (input n) →ₗ[ℂ] Sector n :=
  ((input n).rangeRestrict.liftOfSurjective (input n).surjective_rangeRestrict)
    ⟨output U n, ker_le U n⟩

theorem algebraic_apply (c : OneParticleSpace →₀ ℂ) :
    algebraic U n ((input n).rangeRestrict c) = output U n c :=
  LinearMap.equivOfSurjective_apply _ _

theorem algebraic_norm (u : LinearMap.range (input n)) :
    ‖algebraic U n u‖ = ‖(u : Sector n)‖ := by
  obtain ⟨c, rfl⟩ := (input n).surjective_rangeRestrict u
  rw [algebraic_apply]
  exact norm_eq U n c

theorem dense : DenseRange (LinearMap.range (input n)).subtype := by
  change Dense (Set.range (Subtype.val : LinearMap.range (input n) → Sector n))
  rw [Subtype.range_coe_subtype, input, Finsupp.range_linearCombination]
  exact tensorPower_span_dense n

/-- Continuous extension from finite linear combinations of diagonal tensors. -/
def sectorMap : Sector n →ₗᵢ[ℂ] Sector n :=
  (algebraic U n).extendOfIsometry (dense n) (algebraic_norm U n)

theorem sectorMap_tensorPower (f : OneParticleSpace) :
    sectorMap U n (tensorPower n f) = tensorPower n (U f) := by
  have hi : input n (Finsupp.single f 1) = tensorPower n f := by simp [input]
  rw [← hi]
  let x := (input n).rangeRestrict (Finsupp.single f 1)
  have hx : sectorMap U n x.val = algebraic U n x := LinearMap.extendOfIsometry_eq _ _ _ x
  change sectorMap U n x.val = _
  rw [hx, algebraic_apply]
  simp [output]

theorem sectorMap_inverse (u : Sector n) : sectorMap U n (sectorMap U.symm n u) = u := by
  apply tensorPower_inner_ext
  intro f
  calc
    _ = ⟪sectorMap U n (sectorMap U.symm n u),
          sectorMap U n (tensorPower n (U.symm f))⟫_ℂ := by
            rw [sectorMap_tensorPower, U.apply_symm_apply]
    _ = ⟪sectorMap U.symm n u, sectorMap U.symm n (tensorPower n f)⟫_ℂ := by
            rw [LinearIsometry.inner_map_map, sectorMap_tensorPower]
    _ = _ := (sectorMap U.symm n).inner_map_map _ _

end UnitaryLift

/-- The restriction of the induced unitary to the symmetric sector of degree `n`. -/
def sectorUnitary : Sector n ≃ₗᵢ[ℂ] Sector n :=
  LinearIsometryEquiv.ofSurjective (UnitaryLift.sectorMap U n)
    (fun u => ⟨_, UnitaryLift.sectorMap_inverse U n u⟩)

@[simp] theorem sectorUnitary_tensorPower (f : OneParticleSpace) :
    sectorUnitary U n (tensorPower n f) = tensorPower n (U f) :=
  UnitaryLift.sectorMap_tensorPower U n f

/-- The functorial lift of a unitary, traditionally denoted by Γ(U). -/
def liftUnitary : Space ≃ₗᵢ[ℂ] Space where
  toFun u := ⟨fun n => sectorUnitary U n (u n),
    (lp.memℓp u).mono' (fun n => ((sectorUnitary U n).norm_map (u n)).le)⟩
  invFun u := ⟨fun n => (sectorUnitary U n).symm (u n),
    (lp.memℓp u).mono' (fun n => ((sectorUnitary U n).symm.norm_map (u n)).le)⟩
  left_inv u := by
    apply lp.ext
    funext n
    exact (sectorUnitary U n).symm_apply_apply (u n)
  right_inv u := by
    apply lp.ext
    funext n
    exact (sectorUnitary U n).apply_symm_apply (u n)
  map_add' u v := by
    apply lp.ext
    funext n
    exact map_add (sectorUnitary U n) _ _
  map_smul' c u := by
    apply lp.ext
    funext n
    exact map_smul (sectorUnitary U n) c (u n)
  norm_map' u := by
    apply le_antisymm <;> apply lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0)
    · intro n
      exact ((sectorUnitary U n).norm_map (u n)).le
    · intro n
      exact ((sectorUnitary U n).norm_map (u n)).ge

@[simp] theorem liftUnitary_apply (u : Space) :
    liftUnitary U u n = sectorUnitary U n (u n) := rfl

theorem liftUnitary_exponential (f : OneParticleSpace) :
    liftUnitary U (exponential f) = exponential (U f) := by
  apply lp.ext
  funext k
  rw [liftUnitary_apply, exponential_apply, exponential_apply]
  simp only [exponentialSector, map_smul, sectorUnitary_tensorPower]

theorem liftUnitary_symm : (liftUnitary U).symm = liftUnitary U.symm := by
  apply LinearIsometryEquiv.ext
  intro u
  apply (liftUnitary U).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply lp.ext
  funext k
  exact (UnitaryLift.sectorMap_inverse U k (u k)).symm

theorem liftUnitary_mem_numberPower_iff (s : ℝ) (u : Space) :
    liftUnitary U u ∈ (numberPower s).domain ↔ u ∈ (numberPower s).domain := by
  simp only [numberPower_domain_iff, liftUnitary_apply, LinearIsometryEquiv.norm_map]

theorem numberPower_liftUnitary (s : ℝ) (u : (numberPower s).domain) :
    numberPower s ⟨liftUnitary U u.val, (liftUnitary_mem_numberPower_iff U s u.val).mpr u.property⟩ =
      liftUnitary U (numberPower s u) := by
  apply lp.ext
  funext k
  simp only [numberPower_apply, liftUnitary_apply, map_smul]

end Fock
