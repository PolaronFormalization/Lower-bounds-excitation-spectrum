import ExcitationLowerBound.Coherent.Measure.CoherentLawExpectations
import ExcitationLowerBound.Coherent.Measure.PekarPhysicalResidualDensityField
import ExcitationLowerBound.Ground.Displacement.PekarResidualElectronGap
import ExcitationLowerBound.Ground.Displacement.PhysicalElectronExcitationDecay
import ExcitationLowerBound.Projection.PekarElectronEnergyFieldMap
import StrongCoupling.Analysis.Sobolev.FirstOrder
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Classical.Electron.EnergySpace
import StrongCoupling.Classical.Electron.Response
import StrongCoupling.Classical.Hessian.Operator.Definition
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Basic

/-!
# Full Form Energy Coordinates
-/

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons
local notation "E" => StrongCoupling.Pekar.electronOrthogonal StrongCoupling.Pekar.centeredMinimizer

private abbrev chosenElectronEnergyNorm :=
  StrongCoupling.Pekar.electronEnergyNormedGroup StrongCoupling.Pekar.centeredMinimizer StrongCoupling.Pekar.centeredMinimizer_mass
    StrongCoupling.Pekar.centeredMinimizer_energy StrongCoupling.Pekar.hessianRealProfile StrongCoupling.Pekar.hessianRealProfile_contDiff
    StrongCoupling.Pekar.hessianRealProfile_pos StrongCoupling.Pekar.hessianRealProfile_ae
private abbrev chosenElectronEnergyInner :=
  StrongCoupling.Pekar.electronEnergyInner StrongCoupling.Pekar.centeredMinimizer StrongCoupling.Pekar.centeredMinimizer_mass
    StrongCoupling.Pekar.centeredMinimizer_energy StrongCoupling.Pekar.hessianRealProfile StrongCoupling.Pekar.hessianRealProfile_contDiff
    StrongCoupling.Pekar.hessianRealProfile_pos StrongCoupling.Pekar.hessianRealProfile_ae
local instance : NormedAddCommGroup E := chosenElectronEnergyNorm
local instance : SeminormedAddCommGroup E := chosenElectronEnergyNorm.toSeminormedAddCommGroup
local instance : Norm E := chosenElectronEnergyNorm.toNorm
local instance : UniformSpace E := chosenElectronEnergyNorm.toMetricSpace.toUniformSpace
local instance : Inner ℂ E := chosenElectronEnergyInner.toInner
local instance : InnerProductSpace ℂ E := chosenElectronEnergyInner
local instance : CompleteSpace E :=
  StrongCoupling.Pekar.electronEnergy_complete StrongCoupling.Pekar.centeredMinimizer StrongCoupling.Pekar.centeredMinimizer_mass
    StrongCoupling.Pekar.centeredMinimizer_energy StrongCoupling.Pekar.hessianRealProfile StrongCoupling.Pekar.hessianRealProfile_contDiff
    StrongCoupling.Pekar.hessianRealProfile_pos StrongCoupling.Pekar.hessianRealProfile_ae

lemma residualElectronBasisLift_eq_tensorEmbedding (r : BosonicFockSpace) (f : Spatial.OnePhonon) :
    residualElectronBasisLift r f=tensorEmbedding volume f r := by
  apply Lp.ext
  exact (residualElectronBasisLift_ae r f).trans (tensorEmbedding_ae volume f r).symm

/-- The specified energy tensor embeds as the LITERAL original product
h(x)v in the original physical Bochner Fock space. The equality is proved
from the original Fock basis expansion, not imposed as a tensor axiom. -/
theorem pekarElectronFockEnergyTensor_inclusion {J : Type*} (b : HilbertBasis J ℂ BosonicFockSpace)
    (h : StrongCoupling.Pekar.electronOrthogonal StrongCoupling.Pekar.centeredMinimizer) (v : BosonicFockSpace) :
    pekarElectronFockEnergyInclusion b (pekarElectronFockEnergyTensor b h v)=
      tensorEmbedding volume (h.val.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) v := by
  let G := hilbertSumMap (StrongCoupling.Pekar.electronEnergyInclusion StrongCoupling.Pekar.centeredMinimizer)
    (pekarElectronFockEnergyTensor b h v)
  have hG (j : J) : G j=(b.repr v j) • h.val.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) := rfl
  have hs := residualElectronCoordinateIsometry_hasSum b.orthonormal G
  have ht := (b.hasSum_repr v).mapL (tensorEmbedding volume (h.val.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)))
  apply hs.unique
  apply ht.congr_fun
  intro j
  simp only [hG,map_smul,residualElectronBasisLift_eq_tensorEmbedding]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons
local notation "E" => StrongCoupling.Pekar.electronOrthogonal StrongCoupling.Pekar.centeredMinimizer

private local instance energySobolevNormedAddCommGroup : NormedAddCommGroup E := chosenElectronEnergyNorm
private local instance energySobolevSeminormedAddCommGroup : SeminormedAddCommGroup E := chosenElectronEnergyNorm.toSeminormedAddCommGroup
private local instance energySobolevNorm : Norm E := chosenElectronEnergyNorm.toNorm
private local instance energySobolevUniformSpace : UniformSpace E := chosenElectronEnergyNorm.toMetricSpace.toUniformSpace
private local instance energySobolevInner : Inner ℂ E := chosenElectronEnergyInner.toInner
private local instance energySobolevInnerProductSpace : InnerProductSpace ℂ E := chosenElectronEnergyInner
private local instance energySobolevCompleteSpace : CompleteSpace E :=
  StrongCoupling.Pekar.electronEnergy_complete StrongCoupling.Pekar.centeredMinimizer StrongCoupling.Pekar.centeredMinimizer_mass
    StrongCoupling.Pekar.centeredMinimizer_energy StrongCoupling.Pekar.hessianRealProfile StrongCoupling.Pekar.hessianRealProfile_contDiff
    StrongCoupling.Pekar.hessianRealProfile_pos StrongCoupling.Pekar.hessianRealProfile_ae

/-- The actual original H1 inclusion of the energy-normed orthogonal subtype.
Its topology is the already proved equivalent H1 topology. -/
def pekarElectronEnergyH1Inclusion : E →L[ℂ] StrongCoupling.Analysis.Sobolev.WeakSpace 1 :=
  ⟨(StrongCoupling.Pekar.electronOrthogonal StrongCoupling.Pekar.centeredMinimizer).subtype,continuous_subtype_val⟩

def pekarElectronFockEnergyH1Coordinates {J : Type*} :
    PekarElectronFockEnergySpace J →L[ℂ] lp (fun _ : J => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2 :=
  hilbertSumMap pekarElectronEnergyH1Inclusion

@[simp] lemma pekarElectronFockEnergyH1Coordinates_apply {J : Type*}
    (U : PekarElectronFockEnergySpace J) (j : J) :
    pekarElectronFockEnergyH1Coordinates U j=(U j).val := rfl

/-- Every energy coefficient has the original electron ground-state
orthogonality, proved from its actual subtype and never assumed as a packet. -/
lemma pekarElectronFockEnergyH1Coordinates_orthogonal {J : Type*}
    (U : PekarElectronFockEnergySpace J) (j : J) :
    pekarElectronFockEnergyH1Coordinates U j ∈ StrongCoupling.Pekar.electronOrthogonal StrongCoupling.Pekar.centeredMinimizer :=
  (U j).property

/-- Actual weak electron Sobolev graph of every energy-space vector, obtained
by original coefficient reconstruction and all four genuine weak identities. -/
def pekarElectronFockEnergySobolev {J : Type*} [Countable J]
    (b : HilbertBasis J ℂ BosonicFockSpace) (U : PekarElectronFockEnergySpace J) :
    ResidualElectronSobolevSpace BosonicFockSpace :=
  ⟨WithLp.toLp 2 (fun β => pekarResidualGraphComponent b.orthonormal
    (pekarElectronFockEnergyH1Coordinates U) β),
    (mem_residualElectronSobolevGraph _).mpr
      ((residualElectronWeakGraph_iff_coordinates b _).mpr ⟨_,fun _ => rfl⟩)⟩

/-- Its value is the same original physical energy inclusion. -/
theorem pekarElectronFockEnergySobolev_value {J : Type*} [Countable J]
    (b : HilbertBasis J ℂ BosonicFockSpace) (U : PekarElectronFockEnergySpace J) :
    (pekarElectronFockEnergySobolev b U).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)=
      pekarElectronFockEnergyInclusion b U := by
  change residualElectronCoordinateIsometry b.orthonormal
    (pekarResidualSobolevCoordinates (pekarElectronFockEnergyH1Coordinates U) (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))=
    residualElectronCoordinateIsometry b.orthonormal
      (hilbertSumMap (StrongCoupling.Pekar.electronEnergyInclusion StrongCoupling.Pekar.centeredMinimizer) U)
  congr 1

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons
local notation "E" => StrongCoupling.Pekar.electronOrthogonal StrongCoupling.Pekar.centeredMinimizer

private local instance energyProjectionNormedAddCommGroup : NormedAddCommGroup E := chosenElectronEnergyNorm
private local instance energyProjectionSeminormedAddCommGroup : SeminormedAddCommGroup E := chosenElectronEnergyNorm.toSeminormedAddCommGroup
private local instance energyProjectionNorm : Norm E := chosenElectronEnergyNorm.toNorm
private local instance energyProjectionUniformSpace : UniformSpace E := chosenElectronEnergyNorm.toMetricSpace.toUniformSpace
private local instance energyProjectionInner : Inner ℂ E := chosenElectronEnergyInner.toInner
private local instance energyProjectionInnerProductSpace : InnerProductSpace ℂ E := chosenElectronEnergyInner
private local instance energyProjectionCompleteSpace : CompleteSpace E :=
  StrongCoupling.Pekar.electronEnergy_complete StrongCoupling.Pekar.centeredMinimizer StrongCoupling.Pekar.centeredMinimizer_mass
    StrongCoupling.Pekar.centeredMinimizer_energy StrongCoupling.Pekar.hessianRealProfile StrongCoupling.Pekar.hessianRealProfile_contDiff
    StrongCoupling.Pekar.hessianRealProfile_pos StrongCoupling.Pekar.hessianRealProfile_ae

/-- The original bounded H1 excitation projection with its codomain in
its same original energy space. Its topology is the original H1 topology. -/
def pekarElectronEnergyProjection : StrongCoupling.Analysis.Sobolev.WeakSpace 1 →L[ℂ] E where
  toFun h := ⟨pekarElectronExcitationH1 StrongCoupling.Pekar.centeredMinimizer h,
    (StrongCoupling.Pekar.mem_electronOrthogonal _ _).mpr (pekarElectronExcitationH1_orthogonal
      StrongCoupling.Pekar.centeredMinimizer StrongCoupling.Pekar.centeredMinimizer_mass h)⟩
  map_add' h k := by
    apply Subtype.ext
    exact (pekarElectronExcitationH1 StrongCoupling.Pekar.centeredMinimizer).map_add h k
  map_smul' c h := by
    apply Subtype.ext
    exact (pekarElectronExcitationH1 StrongCoupling.Pekar.centeredMinimizer).map_smul c h
  cont := (pekarElectronExcitationH1 StrongCoupling.Pekar.centeredMinimizer).continuous.subtype_mk _

/-- The specified energy coefficient family of an arbitrary original
vector-valued H1 graph after the actual electron excitation projection. -/
def pekarResidualElectronEnergyCoordinates {J : Type*} [Countable J]
    (b : HilbertBasis J ℂ BosonicFockSpace) (G : ResidualElectronSobolevSpace BosonicFockSpace) :
    PekarElectronFockEnergySpace J :=
  hilbertSumMap pekarElectronEnergyProjection (residualElectronGraphCoordinates b G)

lemma pekarResidualElectronEnergyCoordinates_apply {J : Type*} [Countable J]
    (b : HilbertBasis J ℂ BosonicFockSpace) (G : ResidualElectronSobolevSpace BosonicFockSpace) (j : J) :
    (pekarResidualElectronEnergyCoordinates b G j).val=
      pekarElectronExcitationH1 StrongCoupling.Pekar.centeredMinimizer (residualElectronGraphCoordinates b G j) := rfl

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*} [Countable J]

lemma pekarResidualElectronEnergyCoordinates_h1 (b : HilbertBasis J ℂ BosonicFockSpace)
    (G : ResidualElectronSobolevSpace BosonicFockSpace) :
    pekarElectronFockEnergyH1Coordinates (pekarResidualElectronEnergyCoordinates b G)=
      pekarResidualExcitationCoordinates StrongCoupling.Pekar.centeredMinimizer (residualElectronGraphCoordinates b G) := by
  apply Subtype.ext
  funext j
  rfl

/-- The coefficient energy representative has the same original physical
Q projection, with all original weak H1 coordinates. -/
lemma pekarResidualElectronEnergyCoordinates_sobolev (b : HilbertBasis J ℂ BosonicFockSpace)
    (G : ResidualElectronSobolevSpace BosonicFockSpace) :
    pekarElectronFockEnergySobolev b (pekarResidualElectronEnergyCoordinates b G)=
      pekarPhysicalElectronProjectedGraph b StrongCoupling.Pekar.centeredMinimizer G := by
  apply Subtype.ext
  exact congrArg (fun v : lp (fun _ : J => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2 =>
    WithLp.toLp 2 (fun β => pekarResidualGraphComponent b.orthonormal v β))
      (pekarResidualElectronEnergyCoordinates_h1 b G)

lemma pekarResidualElectronEnergyCoordinates_value (b : HilbertBasis J ℂ BosonicFockSpace)
    (G : ResidualElectronSobolevSpace BosonicFockSpace) :
    pekarElectronFockEnergyInclusion b (pekarResidualElectronEnergyCoordinates b G)=
      physicalElectronExcitationProjection (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
        (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) := by
  rw [←pekarElectronFockEnergySobolev_value,pekarResidualElectronEnergyCoordinates_sobolev,
    pekarPhysicalElectronProjectedGraph_value]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
variable {J R : Type*} [Countable J] [NormedAddCommGroup R]
  [InnerProductSpace ℂ R] [CompleteSpace R]

/-- The actual H1 coefficients are obtained by the original physical L2
coefficient map in EACH weak coordinate. -/
lemma residualElectronGraphCoordinates_coordinate (b : HilbertBasis J ℂ R)
    (G : ResidualElectronSobolevSpace R) (j : J) (β : StrongCoupling.Analysis.Sobolev.MultiIndex 1) :
    (residualElectronGraphCoordinates b G j).val β=residualElectronBasisCoefficient (b j) (G.val β) := by
  have h := residualElectronBasisCoefficient_coordinateIsometry b
    (pekarResidualSobolevCoordinates (residualElectronGraphCoordinates b G) β) j
  change residualElectronBasisCoefficient (b j)
    (pekarResidualGraphComponent b.orthonormal (residualElectronGraphCoordinates b G) β)=
      (residualElectronGraphCoordinates b G j).val β at h
  rw [residualElectronGraphCoordinates_component] at h
  exact h.symm

/-- Uniqueness in the weak graph gives injectivity of the zeroth component. -/
lemma residualElectronGraphCoordinates_zeroth_injective (b : HilbertBasis J ℂ R) :
    Function.Injective (fun G : ResidualElectronSobolevSpace R => G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) :=
  residualElectronSobolev_zeroth_injective b

/-- Coordinate extraction is a genuine continuous complex-linear map,
with the original graph norm preserved exactly. -/
def residualElectronGraphCoordinatesMap (b : HilbertBasis J ℂ R) :
    ResidualElectronSobolevSpace R →L[ℂ] lp (fun _ : J => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2 :=
  ({ toFun := residualElectronGraphCoordinates b
     map_add' G H := by
       apply Subtype.ext
       funext j
       apply StrongCoupling.Analysis.Sobolev.weakSpace_zeroth_injective 1
       change (residualElectronGraphCoordinates b (G+H) j).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)=
         (residualElectronGraphCoordinates b G j).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)+
         (residualElectronGraphCoordinates b H j).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)
       rw [residualElectronGraphCoordinates_coordinate,residualElectronGraphCoordinates_coordinate,
         residualElectronGraphCoordinates_coordinate]
       exact (residualElectronBasisCoefficient (b j)).map_add _ _
     map_smul' c G := by
       apply Subtype.ext
       funext j
       apply StrongCoupling.Analysis.Sobolev.weakSpace_zeroth_injective 1
       change (residualElectronGraphCoordinates b (c • G) j).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)=
         c • (residualElectronGraphCoordinates b G j).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)
       rw [residualElectronGraphCoordinates_coordinate,residualElectronGraphCoordinates_coordinate]
       exact (residualElectronBasisCoefficient (b j)).map_smul c _ } :
    ResidualElectronSobolevSpace R →ₗ[ℂ] lp (fun _ : J => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2).mkContinuous 1
      (fun G => by
        change ‖residualElectronGraphCoordinates b G‖ ≤ 1*‖G‖
        rw [one_mul]
        exact (residualElectronGraphCoordinates_norm b G).le)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- The same original form state with its genuine vector-valued weak H1
coordinates; existence and radial kinetic identity were already proved. -/
def fullFormElectronSobolev (u : FreeFormDomain) : ResidualElectronSobolevSpace BosonicFockSpace :=
  (exists_freeForm_electronGradient u).choose

lemma fullFormElectronSobolev_value (u : FreeFormDomain) :
    (fullFormElectronSobolev u).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)=u.val :=
  (exists_freeForm_electronGradient u).choose_spec.1

lemma fullFormElectronSobolev_norm_le (u : FreeFormDomain) : ‖fullFormElectronSobolev u‖ ≤ ‖u‖ := by
  have hd := (exists_freeForm_electronGradient u).choose_spec.2
  change residualElectronGradientNorm (fullFormElectronSobolev u)=_ at hd
  have hs := congrArg (fun r : ℝ => r^2) hd
  unfold residualElectronGradientNorm at hs
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun j _ => sq_nonneg _))] at hs
  have hn := residualElectronSobolevSpace_norm_sq (fullFormElectronSobolev u)
  rw [StrongCoupling.Analysis.Sobolev.sum_firstOrderIndex,fullFormElectronSobolev_value,hs] at hn
  have hf := freeForm_norm_identity u
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [hn]
  nlinarith [sq_nonneg ‖freeRootNumber ⟨u.val,freeForm_rootNumber_mem (show freeFormOperator.domain from u)⟩‖]

/-- Continuous complex-linear passage from the original joint form graph
to its electron H1 graph. The original physical value is unchanged. -/
def fullFormElectronSobolevMap {J : Type*} [Countable J] (b : HilbertBasis J ℂ BosonicFockSpace) :
    FreeFormDomain →L[ℂ] ResidualElectronSobolevSpace BosonicFockSpace :=
  ({ toFun := fullFormElectronSobolev
     map_add' u v := by
       apply residualElectronSobolev_zeroth_injective b
       change (fullFormElectronSobolev (u+v)).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)=
         (fullFormElectronSobolev u).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)+
         (fullFormElectronSobolev v).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)
       rw [fullFormElectronSobolev_value,fullFormElectronSobolev_value,fullFormElectronSobolev_value]
       rfl
     map_smul' c u := by
       apply residualElectronSobolev_zeroth_injective b
       change (fullFormElectronSobolev (c • u)).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)=
         c • (fullFormElectronSobolev u).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)
       rw [fullFormElectronSobolev_value,fullFormElectronSobolev_value]
       rfl } : FreeFormDomain →ₗ[ℂ] ResidualElectronSobolevSpace BosonicFockSpace).mkContinuous 1
    (fun u => by
      change ‖fullFormElectronSobolev u‖ ≤ 1*‖u‖
      rw [one_mul]
      exact fullFormElectronSobolev_norm_le u)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons
local notation "E" => StrongCoupling.Pekar.electronOrthogonal StrongCoupling.Pekar.centeredMinimizer

private local instance energyCoordinateMapNormedAddCommGroup : NormedAddCommGroup E := chosenElectronEnergyNorm
private local instance energyCoordinateMapSeminormedAddCommGroup : SeminormedAddCommGroup E := chosenElectronEnergyNorm.toSeminormedAddCommGroup
private local instance energyCoordinateMapNorm : Norm E := chosenElectronEnergyNorm.toNorm
private local instance energyCoordinateMapUniformSpace : UniformSpace E := chosenElectronEnergyNorm.toMetricSpace.toUniformSpace
private local instance energyCoordinateMapInner : Inner ℂ E := chosenElectronEnergyInner.toInner
private local instance energyCoordinateMapInnerProductSpace : InnerProductSpace ℂ E := chosenElectronEnergyInner
private local instance energyCoordinateMapCompleteSpace : CompleteSpace E :=
  StrongCoupling.Pekar.electronEnergy_complete StrongCoupling.Pekar.centeredMinimizer StrongCoupling.Pekar.centeredMinimizer_mass
    StrongCoupling.Pekar.centeredMinimizer_energy StrongCoupling.Pekar.hessianRealProfile StrongCoupling.Pekar.hessianRealProfile_contDiff
    StrongCoupling.Pekar.hessianRealProfile_pos StrongCoupling.Pekar.hessianRealProfile_ae

/-- Continuous original Q-energy coefficient extraction on the actual
original weak H1 graph, using the fixed coefficient construction. -/
def pekarResidualElectronEnergyCoordinatesMap {J : Type*} [Countable J]
    (b : HilbertBasis J ℂ BosonicFockSpace) :
    ResidualElectronSobolevSpace BosonicFockSpace →L[ℂ] PekarElectronFockEnergySpace J :=
  (hilbertSumMap pekarElectronEnergyProjection).comp (residualElectronGraphCoordinatesMap b)

/-- The source energy representative of the original joint form state
is graph-continuous; no original number-domain condition is discarded. -/
def fullFormElectronEnergyCoordinates {J : Type*} [Countable J]
    (b : HilbertBasis J ℂ BosonicFockSpace) : FreeFormDomain →L[ℂ] PekarElectronFockEnergySpace J :=
  (pekarResidualElectronEnergyCoordinatesMap b).comp (fullFormElectronSobolevMap b)

lemma fullFormElectronEnergyCoordinates_value {J : Type*} [Countable J]
    (b : HilbertBasis J ℂ BosonicFockSpace) (u : FreeFormDomain) :
    pekarElectronFockEnergyInclusion b (fullFormElectronEnergyCoordinates b u)=
      physicalElectronExcitationProjection (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) u.val := by
  change pekarElectronFockEnergyInclusion b
    (pekarResidualElectronEnergyCoordinates b (fullFormElectronSobolev u))=_
  rw [pekarResidualElectronEnergyCoordinates_value,fullFormElectronSobolev_value]

end Spatial.Analysis

end
end
