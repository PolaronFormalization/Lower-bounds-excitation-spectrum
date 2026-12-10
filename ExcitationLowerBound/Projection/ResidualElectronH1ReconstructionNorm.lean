import ExcitationLowerBound.Coherent.Measure.PekarPhysicalResidualDensityField
import ExcitationLowerBound.Electron.Cutoff.HilbertSquareSums
import ExcitationLowerBound.Ground.Displacement.FreeFormRadialNumberGraph
import ExcitationLowerBound.Ground.Displacement.PhysicalElectronExcitationDecay
import ExcitationLowerBound.Ground.Displacement.PhysicalEnergyWindowKinetic
import ExcitationLowerBound.Ground.Preparation.PekarProductFormDomain
import MathPhys.Analysis.Forms.ChangeCoordinates
import StrongCoupling.Analysis.Sobolev.Embedding
import StrongCoupling.Analysis.Sobolev.FirstOrder
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Bogoliubov.QuadraticForm
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Fock.Unitary
import StrongCoupling.Spatial.Energy.PhysicalVariationalInputs

/-!
# Residual Electron H1 Reconstruction Norm
-/

section

/-!
# Spatial inputs for the Bogoliubov form

The spatial estimates use a complete graph for the square root of the
number operator. The variational comparison uses the ambient Fock norm
on its form domain. Both representations have the same particle sectors.
We identify their fields by testing against tensor powers, then evaluate
the pullback of the Bogoliubov form on the spatial graph.
-/

set_option autoImplicit false

noncomputable section

namespace Spatial.Bosons

/-- The graph energy with arbitrary mode weights. The full Hessian and
the internal Hessian occur separately in the translation splitting. -/
def numberQuadraticEnergy {L : Type*} (b : HilbertBasis L ℂ OneBoson) (t : L → ℝ)
    (u : PhononNumberFormGraph) : ℝ :=
  ‖numberHalfMap u‖ ^ 2 - (1/4 : ℝ) * weightedFieldEnergy b t u

private theorem numberRoot_mem (u : BosonicFockSpace) :
    u ∈ (numberPower Sector (1/2)).domain ↔ u ∈ (_root_.Fock.numberPower (1/2)).domain := by
  have h : numberPowerCoefficient (1/2) = fun n : ℕ => (n : ℝ) ^ (1/2 : ℝ) := by
    funext n
    norm_num [numberPowerCoefficient]
  rw [numberPower, h]
  rfl

/-- The map preserves the physical vector, with no rescaling of its mass. -/
def quadraticMap : (numberPower Sector (1/2)).domain →ₗ[ℂ] _root_.Fock.NumberRoot where
  toFun u := ⟨u.val, (numberRoot_mem u.val).mp u.property⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

theorem quadraticMap_norm (u : (numberPower Sector (1/2)).domain) :
    ‖quadraticMap u‖ = ‖u‖ := rfl

theorem quadraticMap_number (u : (numberPower Sector (1/2)).domain) :
    _root_.Fock.numberPower (1/2) (quadraticMap u) = numberPower Sector (1/2) u := by
  apply lp.ext
  funext n
  change (((n : ℝ) ^ (1/2 : ℝ) : ℝ) : ℂ) • u.val n =
    (numberPowerCoefficient (1/2) n : ℂ) • u.val n
  norm_num [numberPowerCoefficient]

private theorem creationSector_eq (f : OneBoson) (n : ℕ) (u : Sector n) :
    sectorCreation ordinarySectorKernel (ordinaryKernel f) n u = _root_.Fock.creationSector f n u := by
  refine _root_.Fock.tensorPower_inner_ext (n := n + 1)
    (u := sectorCreation ordinarySectorKernel (ordinaryKernel f) n u)
    (v := _root_.Fock.creationSector f n u) ?_
  intro g
  have h₁ := sectorCreation_pairing ordinarySectorKernel (ordinaryKernel f) n u (tensorPower (n + 1) g)
  have h₂ := _root_.Fock.creationSector_pairing f n u (_root_.Fock.tensorPower (n + 1) g)
  rw [exponentialTensor_annihilation] at h₁
  rw [_root_.Fock.annihilationSector_tensorPower] at h₂
  exact h₁.trans h₂.symm

private theorem annihilationSector_eq (f : OneBoson) (n : ℕ) (u : Sector (n + 1)) :
    sectorAnnihilation ordinarySectorKernel (ordinaryKernel f) n u = _root_.Fock.annihilationSector f n u := by
  apply ext_inner_left ℂ
  intro v
  have h₁ := sectorCreation_pairing ordinarySectorKernel (ordinaryKernel f) n v u
  rw [creationSector_eq] at h₁
  exact h₁.symm.trans (_root_.Fock.creationSector_pairing f n v u)

private theorem creation_eq (f : OneBoson) (u : BosonicFockSpace)
    (h : u ∈ (ordinaryCreation f).domain) (h' : u ∈ (_root_.Fock.creation f).domain) :
    ordinaryCreation f ⟨u, h⟩ = _root_.Fock.creation f ⟨u, h'⟩ := by
  apply lp.ext
  funext n
  cases n with
  | zero => exact (ordinaryCreation_zero f ⟨u, h⟩).trans (_root_.Fock.creation_zero f ⟨u, h'⟩).symm
  | succ n =>
    exact (ordinaryCreation_succ f ⟨u, h⟩ n).trans
      ((creationSector_eq f n (u n)).trans (_root_.Fock.creation_succ f ⟨u, h'⟩ n).symm)

private theorem annihilation_eq (f : OneBoson) (u : BosonicFockSpace)
    (h : u ∈ (ordinaryAnnihilation f).domain) (h' : u ∈ (_root_.Fock.annihilation f).domain) :
    ordinaryAnnihilation f ⟨u, h⟩ = _root_.Fock.annihilation f ⟨u, h'⟩ := by
  apply lp.ext
  funext n
  exact (ordinaryAnnihilation_apply f ⟨u, h⟩ n).trans
    ((annihilationSector_eq f n (u (n + 1))).trans (_root_.Fock.annihilation_apply f ⟨u, h'⟩ n).symm)

/-- The spatial graph and the library normalization give identical fields. -/
theorem quadraticMap_field (f : OneBoson) (u : (numberPower Sector (1/2)).domain) :
    _root_.Fock.field f (quadraticMap u) = ordinaryField f u := by
  have h₁ := creation_eq f u.val (ordinaryCreationRootInput f u).property
    (_root_.Fock.creation_mem_root f (quadraticMap u))
  have h₂ := annihilation_eq f u.val (ordinaryAnnihilationRootInput f u).property
    (_root_.Fock.annihilation_mem_root f (quadraticMap u))
  exact ((ordinaryField_action f u).trans
    ((add_comm _ _).trans (congrArg₂ (· + ·) h₁ h₂))).symm

end Spatial.Bosons

namespace Spatial.Analysis
open Spatial.Bosons StrongCoupling.Pekar StrongCoupling.Bogoliubov

/-- Energy on the spatial number graph, using the internal modes. -/
def pekarQuadraticEnergy (u : PhononNumberFormGraph) : ℝ :=
  numberQuadraticEnergy hessianComplexBasis quadraticFieldWeight u

/-- Pull back the library form along the map of number-root domains. -/
def pekarQuadraticForm : Spatial.Operators.AlgebraicForm (numberPower Sector (1/2)).domain :=
  MathPhys.Form.pullback quadraticForm quadraticMap

theorem quadraticMap_diagonal (u : (numberPower Sector (1/2)).domain) :
    MathPhys.Form.diagonal quadraticForm (quadraticMap u) =
      SpatialVariational.energy pekarQuadraticForm u := rfl

theorem pekarQuadraticForm_hermitian (u v : (numberPower Sector (1/2)).domain) :
    pekarQuadraticForm u v = star (pekarQuadraticForm v u) :=
  _root_.Fock.numberQuadraticPairing_hermitian hessianComplexBasis quadraticFieldWeight
    quadraticFieldWeight_nonneg quadraticFieldWeight_summable
    (_root_.Fock.numberRootEquiv (quadraticMap u)) (_root_.Fock.numberRootEquiv (quadraticMap v))

/-- The pullback has the spatial graph energy at each graph vector. -/
theorem pekarQuadraticForm_weightedInput_energy (u : PhononNumberFormGraph) :
    SpatialVariational.energy pekarQuadraticForm (numberHalfWeightedInput u) = pekarQuadraticEnergy u := by
  rw [← quadraticMap_diagonal, quadraticForm_diagonal_eq_series, quadraticMap_number]
  simp_rw [quadraticMap_field]
  unfold pekarQuadraticEnergy numberQuadraticEnergy
  rw [← (weightedFieldEnergy_hasSum hessianComplexBasis quadraticFieldWeight
    quadraticFieldWeight_nonneg quadraticFieldWeight_summable u).tsum_eq]
  rfl

/-- The Hessian gap and trace constants carry over without any norm loss. -/
theorem pekarQuadraticEnergy_lower (u : PhononNumberFormGraph) :
    internalHessianFrequency ^ 2 * ‖numberHalfMap u‖ ^ 2 -
      (1/2 : ℝ) * quadraticTrace * ‖numberDomainEmbedding (1/2) (by norm_num) u‖ ^ 2 ≤
      pekarQuadraticEnergy u := by
  have h := quadraticForm_coercive (quadraticMap (numberHalfWeightedInput u))
  rw [quadraticMap_number, quadraticMap_diagonal, pekarQuadraticForm_weightedInput_energy] at h
  exact h

end Spatial.Analysis

end

end

section

noncomputable section
open scoped InnerProductSpace
namespace Spatial.Analysis
variable {R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]

/-- The original ground coefficient of an arbitrary original product,
with the actual conjugate-first convention. -/
lemma electronGroundProductLift_adjoint_product (ψ h : Spatial.OnePhonon) (v : R) :
    (electronGroundProductLift ψ).adjoint (residualElectronBasisLift v h)=inner ℂ ψ h • v := by
  apply ext_inner_left ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right,electronGroundProductLift_apply,
    residualElectronBasisLift_inner,inner_smul_right]
  ring

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
variable {R S : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [CompleteSpace S]

private lemma electronGroundProductLift_inner_naturality (ψ : Spatial.OnePhonon)
    (T : R →L[ℂ] S) (U : Lp R 2 (volume : Measure Spatial.EuclideanSpace3)) (w : S) :
    inner ℂ (electronGroundProductLift ψ (T.adjoint w)) U=
      inner ℂ (electronGroundProductLift ψ w) (T.compLpL 2 volume U) := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [residualElectronBasisLift_ae (T.adjoint w) ψ,
    residualElectronBasisLift_ae w ψ,T.coeFn_compLpL U] with x hl hr ht
  change inner ℂ (residualElectronBasisLift (T.adjoint w) ψ x) (U x)=
    inner ℂ (residualElectronBasisLift w ψ x) (T.compLpL 2 volume U x)
  rw [hl,hr,ht,inner_smul_left,inner_smul_left,T.adjoint_inner_left]

/-- Original ground-coefficient extraction commutes with every original
bounded residual operator, including the actual number-graph embedding. -/
theorem electronGroundProductLift_adjoint_naturality (ψ : Spatial.OnePhonon)
    (T : R →L[ℂ] S) (U : Lp R 2 (volume : Measure Spatial.EuclideanSpace3)) :
    T ((electronGroundProductLift ψ).adjoint U)=
      (electronGroundProductLift ψ).adjoint (T.compLpL 2 volume U) := by
  apply ext_inner_left ℂ
  intro w
  calc
    inner ℂ w (T ((electronGroundProductLift ψ).adjoint U))=
        inner ℂ (T.adjoint w) ((electronGroundProductLift ψ).adjoint U) :=
      (T.adjoint_inner_left ((electronGroundProductLift (R := R) ψ).adjoint U) w).symm
    _ = inner ℂ (electronGroundProductLift ψ (T.adjoint w)) U :=
      (electronGroundProductLift (R := R) ψ).adjoint_inner_right (T.adjoint w) U
    _ = inner ℂ (electronGroundProductLift ψ w) (T.compLpL 2 volume U) :=
      electronGroundProductLift_inner_naturality ψ T U w
    _ = inner ℂ w ((electronGroundProductLift ψ).adjoint (T.compLpL 2 volume U)) :=
      ((electronGroundProductLift (R := S) ψ).adjoint_inner_right w (T.compLpL 2 volume U)).symm

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- The ground coefficient of an original joint form state lies in the
WHOLE original number form graph. This is an actual bounded map obtained
from the original Bochner number graph, not a domain premise. -/
def pekarGroundNumberCoefficient : FreeFormDomain →L[ℂ] PhononNumberFormGraph :=
  (electronGroundProductLift (R := PhononNumberFormGraph)
    (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))).adjoint.comp unshiftedNumberGraphFamilyCLM

/-- Its physical Fock value is the same original electron ground coefficient. -/
lemma pekarGroundNumberCoefficient_embedding (U : FreeFormDomain) :
    numberDomainEmbedding (1/2) (by norm_num) (pekarGroundNumberCoefficient U)=
      (electronGroundProductLift (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))).adjoint U.val := by
  have h := electronGroundProductLift_adjoint_naturality
    (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
    (numberDomainEmbedding (1/2) (by norm_num)) (unshiftedNumberGraphFamily U)
  rw [unshiftedNumberGraphFamily_embedding] at h
  exact h

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
variable {R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]

/-- Exact orthogonal ground/excitation norm splitting in the original
Bochner space, also applicable to the original number graph as residual space. -/
theorem electronGroundProjection_norm_decomposition (ψ : Spatial.OnePhonon)
    (hm : ‖ψ‖^2=1) (U : Lp R 2 (volume : Measure Spatial.EuclideanSpace3)) :
    ‖U‖^2=‖(electronGroundProductLift ψ).adjoint U‖^2+
      ‖physicalElectronExcitationProjection ψ U‖^2 := by
  let L := electronGroundProductLift (R := R) ψ
  let s := L.adjoint U
  have hp : ‖L s‖^2=‖s‖^2 := by
    rw [electronGroundProductLift_apply,residualElectronBasisLift_norm_sq,hm,mul_one]
  have hself : inner ℂ s s=((‖s‖^2:ℝ):ℂ) := by
    rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
    rfl
  have hi : inner ℂ U (L s)=((‖s‖^2:ℝ):ℂ) :=
    (L.adjoint_inner_left s U).symm.trans hself
  have hn := norm_sub_sq (𝕜 := ℂ) U (L s)
  rw [hi,hp] at hn
  simp only [RCLike.re_eq_complex_re,Complex.ofReal_re] at hn
  change ‖U‖^2=‖s‖^2+‖U-L s‖^2
  linarith

end Spatial.Analysis

end
end

section

/-! Homogeneity and normalization for the variational values. -/
namespace SpatialVariational
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The real diagonal has the quadratic complex homogeneity of the original form. -/
theorem energy_smul (q : Spatial.Operators.AlgebraicForm E) (c : ℂ) (u : E) :
    energy q (c • u) = ‖c‖ ^ 2 * energy q u := by
  simp only [energy, map_smulₛₗ, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul]
  rw [← mul_assoc, Complex.mul_conj']
  simp [pow_two]

/-- Normalizing a nonzero vector gives its Rayleigh quotient. -/
theorem energy_normalize (q : Spatial.Operators.AlgebraicForm E) {u : E} (hu : u ≠ 0) :
    energy q (((‖u‖ : ℂ)⁻¹) • u) = energy q u / ‖u‖ ^ 2 := by
  rw [energy_smul]
  simp only [norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg u)]
  ring

/-- Every nonzero vector in a finite trial space has Rayleigh quotient at
most that trial space's unit-energy supremum. -/
theorem rayleighQuotient_le_rayleighSup (q : Spatial.Operators.AlgebraicForm E)
    (V : Submodule ℂ E) [FiniteDimensional ℂ V] {u : V} (hu : u ≠ 0) :
    energy q (u : E) / ‖(u : E)‖ ^ 2 ≤ rayleighSup q V := by
  have huE : (u : E) ≠ 0 := by
    intro h
    exact hu (Subtype.ext h)
  let v : V := ((‖u‖ : ℂ)⁻¹) • u
  have hv : ‖v‖ = 1 := norm_smul_inv_norm hu
  have h := energy_le_rayleighSup q V (u := v) hv
  change energy q (((‖(u : E)‖ : ℂ)⁻¹) • (u : E)) ≤ _ at h
  rwa [energy_normalize q huE] at h

end SpatialVariational

end

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons

/-- The original ground coefficient on the original ambient-norm number
form domain, retaining its already proved complete-graph membership. -/
def pekarGroundNumberDomainCoefficient : FreeFormDomain →ₗ[ℂ]
    (numberPower Sector (1/2)).domain :=
  numberHalfInputLinear.comp pekarGroundNumberCoefficient.toLinearMap

lemma pekarGroundNumberDomainCoefficient_value (X : FreeFormDomain) :
    (pekarGroundNumberDomainCoefficient X).val=
      numberDomainEmbedding (1/2) (by norm_num) (pekarGroundNumberCoefficient X) := rfl

lemma pekarGroundNumberDomainCoefficient_energy (X : FreeFormDomain) :
    SpatialVariational.energy pekarQuadraticForm (pekarGroundNumberDomainCoefficient X)=
      pekarQuadraticEnergy (pekarGroundNumberCoefficient X) :=
  pekarQuadraticForm_weightedInput_energy _

lemma pekarGroundNumberDomainCoefficient_mass_decomposition (X : FreeFormDomain) :
    ‖X.val‖^2=‖(pekarGroundNumberDomainCoefficient X).val‖^2+
      ‖physicalElectronExcitationProjection (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) X.val‖^2 := by
  rw [pekarGroundNumberDomainCoefficient_value,pekarGroundNumberCoefficient_embedding]
  exact electronGroundProjection_norm_decomposition _ StrongCoupling.Pekar.centeredMinimizer_mass _

lemma pekarGroundNumberDomainCoefficient_rayleigh_smul (c : ℂ) (hc : c ≠ 0)
    (X : FreeFormDomain) :
    SpatialVariational.energy pekarQuadraticForm (pekarGroundNumberDomainCoefficient (c • X))/
        ‖(pekarGroundNumberDomainCoefficient (c • X)).val‖^2=
    SpatialVariational.energy pekarQuadraticForm (pekarGroundNumberDomainCoefficient X)/
        ‖(pekarGroundNumberDomainCoefficient X).val‖^2 := by
  rw [map_smul,SpatialVariational.energy_smul]
  change ‖c‖^2*SpatialVariational.energy pekarQuadraticForm (pekarGroundNumberDomainCoefficient X)/
    ‖c • (pekarGroundNumberDomainCoefficient X).val‖^2=_
  rw [norm_smul,mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc))

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
variable {J R : Type*} [Countable J] [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]

/-- Parseval for the four original weak H1 coordinates of a reconstructed
original graph. The actual graph and its literal coefficients are explicit. -/
theorem residualElectronSobolev_reconstruction_norm_sq (b : HilbertBasis J ℂ R)
    (u : lp (fun _ : J => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) (G : ResidualElectronSobolevSpace R)
    (hcoord : ∀ β, G.val β=pekarResidualGraphComponent b.orthonormal u β) : ‖G‖^2=‖u‖^2 := by
  calc
    ‖G‖^2 = ∑ β : StrongCoupling.Analysis.Sobolev.MultiIndex 1, ‖G.val β‖^2 := residualElectronSobolevSpace_norm_sq G
    _ = ‖G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2+
        ∑ j : Fin 3, ‖G.val (StrongCoupling.Analysis.Sobolev.firstIndex j)‖^2 := StrongCoupling.Analysis.Sobolev.sum_firstOrderIndex _
    _ = ‖pekarResidualGraphComponent b.orthonormal u (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2+
        ∑ j : Fin 3, ‖pekarResidualGraphComponent b.orthonormal u (StrongCoupling.Analysis.Sobolev.firstIndex j)‖^2 := by
      simp_rw [hcoord]
    _ = pekarResidualMassSq u+pekarResidualKineticEnergy u :=
      congrArg₂ (fun x y : ℝ => x+y) (pekarResidualGraphComponent_mass b.orthonormal u)
        (pekarResidualGraphComponent_kinetic b.orthonormal u)
    _ = ‖u‖^2 := (pekarResidualSobolev_norm_sq u).symm

end Spatial.Analysis

end
end
