import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Energy.SmoothCompactProductCore
import StrongCoupling.Spatial.Energy.WeightedFiberSingularFormBounds
import StrongCoupling.Spatial.Fourier.EnergyDensity
import StrongCoupling.Spatial.Fourier.FieldInvariance

/-!
# Energy Window Bounds
-/

section

/-! The original fiber graph embeds densely in the original physical Fock
space. The existing bounded-momentum core supplies the density witnesses. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Bosons
open Spatial.Analysis Spatial.Operators
variable {J : Type*}

private theorem inverseFourierCore_mem_alphaMomentumNumber
    (b : HilbertBasis J ℂ OneBoson) (α : ℝ) (hα : 1 ≤ α)
    (u : SpatialInteraction.boundedMomentumCore) :
    (fockPhysicalFourier b).symm u.val ∈ (alphaJointMomentumNumber b α).domain := by
  apply (alphaJointMomentumNumber_domain b α (by linarith) _).mpr
  apply (jointMomentumNumber_domain b _).mpr
  constructor
  · apply (Submodule.mem_iInf _).mpr
    intro j
    apply (phononMomentum_domain b j _).mpr
    rw [LinearIsometryEquiv.apply_symm_apply]
    obtain ⟨v,_hv,hg⟩ := SpatialInteraction.core_multiplier_graph_exists
      (fun n K => SpatialInteraction.totalMomentum n K j)
      (fun n => (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 => ℝ) j).measurable.comp (SpatialInteraction.totalMomentum_measurable n))
      (fun n τ K => congrArg (fun x : Spatial.EuclideanSpace3 => x j) (SpatialInteraction.totalMomentum_permutation n τ K))
      (fun M R => ⟨(M:ℝ)*R,by positivity,fun n hn K hK =>
        (show |SpatialInteraction.totalMomentum n K j| ≤ ‖SpatialInteraction.totalMomentum n K‖ by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (SpatialInteraction.totalMomentum n K) j).trans
            (SpatialInteraction.totalMomentum_bound_on_configuration M R n hn K hK)⟩) u
    exact (SpatialInteraction.fockRealMultiplier _).mem_domain_of_mem_graph hg
  · obtain ⟨M,R,_hM,_hR,hfinite,_hsupport⟩ := SpatialInteraction.boundedMomentumCore_support u
    have hcut : cutoff Sector M u.val = u.val := by
      apply lp.ext
      funext n
      rw [cutoff_apply]
      by_cases hn : n ≤ M
      · simp [hn]
      · simp [hn,hfinite n (lt_of_not_ge hn)]
    have hinv : cutoff Sector M ((fockPhysicalFourier b).symm u.val) = (fockPhysicalFourier b).symm u.val := by
      apply (fockPhysicalFourier b).injective
      rw [fockPhysicalFourier_cutoff,LinearIsometryEquiv.apply_symm_apply,hcut]
    rw [← hinv]
    exact scalarDiagonal_cutoff_mem Sector (numberPowerCoefficient (1/2)) M _

theorem alphaFiberAmbient_injective (b : HilbertBasis J ℂ OneBoson) (α : ℝ) :
    Function.Injective (alphaFiberAmbient b α) := by
  intro u v h
  obtain ⟨s,rfl⟩ := (graphLift_bijective (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α)).2 u
  obtain ⟨t,rfl⟩ := (graphLift_bijective (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α)).2 v
  apply congrArg (graphLift (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α))
  apply Subtype.ext
  exact h

theorem alphaFiberAmbient_dense (b : HilbertBasis J ℂ OneBoson) (α : ℝ) (hα : 1 ≤ α) :
    DenseRange (alphaFiberAmbient b α) := by
  intro x
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp (SpatialInteraction.boundedMomentumCore_dense (fockPhysicalFourier b x))
  have hlim := ((fockPhysicalFourier b).symm.continuous.tendsto (fockPhysicalFourier b x)).comp ht
  rw [LinearIsometryEquiv.symm_apply_apply] at hlim
  apply mem_closure_of_tendsto hlim
  apply Eventually.of_forall
  intro n
  refine ⟨graphLift (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α)
    ⟨(fockPhysicalFourier b).symm (v n), inverseFourierCore_mem_alphaMomentumNumber b α hα ⟨v n,hv n⟩⟩,?_⟩
  rfl

variable (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
  {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
    m n (coordinatePermutation (n+1) (extendSpectator n τ) K) = m n K)
  (b : HilbertBasis J ℂ OneBoson)
  (hinv : ∀ n a K, m n (configurationShift (n+1) a K) = m n K)
  (α : ℝ) (hα : 1 ≤ α) (c : ℝ)

def weightedFiberHamiltonianForm : AlgebraicForm (AlphaMomentumNumberGraph b α) := by
  with_reducible exact embeddingForm (graphAction (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α)) +
    boundedFormAlgebraic (Q := AlphaMomentumNumberGraph b α) (weightedFiberSingularHermitianForm m hm hr hb hp b hinv α hα c)

theorem weightedFiberHamiltonianForm_apply (u v : AlphaMomentumNumberGraph b α) :
    weightedFiberHamiltonianForm m hm hr hb hp b hinv α hα c u v =
      ⟪graphAction (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α) u,
        graphAction (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α) v⟫_ℂ +
      weightedFiberSingularHermitianForm m hm hr hb hp b hinv α hα c u v := rfl

theorem weightedFiberHamiltonianForm_hermitian (u v : AlphaMomentumNumberGraph b α) :
    weightedFiberHamiltonianForm m hm hr hb hp b hinv α hα c u v =
      star (weightedFiberHamiltonianForm m hm hr hb hp b hinv α hα c v u) := by
  rw [weightedFiberHamiltonianForm_apply,weightedFiberHamiltonianForm_apply,star_add,
    ← weightedFiberSingularHermitianForm_hermitian m hm hr hb hp b hinv α hα c u v]
  exact congrArg (fun z : ℂ => z + weightedFiberSingularHermitianForm m hm hr hb hp b hinv α hα c u v)
    (inner_conj_symm (𝕜 := ℂ) _ _).symm

theorem weightedFiberHamiltonianForm_continuous :
    Continuous (fun p : AlphaMomentumNumberGraph b α × AlphaMomentumNumberGraph b α =>
      weightedFiberHamiltonianForm m hm hr hb hp b hinv α hα c p.1 p.2) := by
  let K := graphAction (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α)
  let V := weightedFiberSingularHermitianForm m hm hr hb hp b hinv α hα c
  have hK := (K.continuous.comp continuous_fst).inner (𝕜 := ℂ) (K.continuous.comp continuous_snd)
  have hV := (V.continuous.comp continuous_fst).clm_apply continuous_snd
  exact hK.add hV

/-- The bound is chosen once for all alpha>=1. -/
def weightedFiberInteractionRemainder : ℝ :=
  (weightedFiberSingularHermitianForm_infinitesimal_graph_bound m hm hr hb hp b hinv c (1/2) (by norm_num)).choose

theorem weightedFiberInteractionRemainder_nonneg : 0 ≤ weightedFiberInteractionRemainder m hm hr hb hp b hinv c :=
  (weightedFiberSingularHermitianForm_infinitesimal_graph_bound m hm hr hb hp b hinv c (1/2) (by norm_num)).choose_spec.1

theorem weightedFiberInteractionRemainder_bound (u : AlphaMomentumNumberGraph b α) :
    ‖weightedFiberSingularHermitianForm m hm hr hb hp b hinv α hα c u u‖ ≤
      (1/2)*‖u‖^2+weightedFiberInteractionRemainder m hm hr hb hp b hinv c*‖alphaFiberAmbient b α u‖^2 :=
  (weightedFiberSingularHermitianForm_infinitesimal_graph_bound m hm hr hb hp b hinv c (1/2) (by norm_num)).choose_spec.2 α hα u

theorem weightedFiberHamiltonianForm_shift_bounds (u : AlphaMomentumNumberGraph b α) :
    (1/2)*‖u‖^2 ≤ (weightedFiberHamiltonianForm m hm hr hb hp b hinv α hα c u u).re +
      (weightedFiberInteractionRemainder m hm hr hb hp b hinv c+1)*‖alphaFiberAmbient b α u‖^2 ∧
    (weightedFiberHamiltonianForm m hm hr hb hp b hinv α hα c u u).re +
      (weightedFiberInteractionRemainder m hm hr hb hp b hinv c+1)*‖alphaFiberAmbient b α u‖^2 ≤
      (3/2+2*weightedFiberInteractionRemainder m hm hr hb hp b hinv c)*‖u‖^2 := by
  let C := weightedFiberInteractionRemainder m hm hr hb hp b hinv c
  let V := weightedFiberSingularHermitianForm m hm hr hb hp b hinv α hα c
  have hC : 0 ≤ C := weightedFiberInteractionRemainder_nonneg m hm hr hb hp b hinv c
  have hV : |(V u u).re| ≤ (1/2)*‖u‖^2+C*‖alphaFiberAmbient b α u‖^2 :=
    (Complex.abs_re_le_norm (V u u)).trans (weightedFiberInteractionRemainder_bound m hm hr hb hp b hinv α hα c u)
  have hsq := graphDomain_norm_sq (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α) u
  change ‖u‖^2 = ‖alphaFiberAmbient b α u‖^2+_ at hsq
  have hnon := sq_nonneg ‖graphAction (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α) u‖
  have hi : (⟪graphAction (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α) u,
      graphAction (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α) u⟫_ℂ).re =
      ‖graphAction (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α) u‖^2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ)
      (graphAction (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α) u)).symm
  rw [weightedFiberHamiltonianForm_apply,Complex.add_re,hi]
  change (1/2)*‖u‖^2 ≤ _+(C+1)*‖alphaFiberAmbient b α u‖^2 ∧
    _+(C+1)*‖alphaFiberAmbient b α u‖^2 ≤ (3/2+2*C)*‖u‖^2
  have hlo := neg_le_of_abs_le hV
  have hup := le_of_abs_le hV
  have hc := mul_nonneg hC hnon
  constructor <;> nlinarith

/-- Direct shifted positive form on the original complete graph; no ambient
self-adjoint representation is required for this closed-form construction. -/
def weightedFiberClosedData : CoerciveFormData (AlphaMomentumNumberGraph b α) BosonicFockSpace where
  embedding := alphaFiberAmbient b α
  embedding_injective := alphaFiberAmbient_injective b α
  embedding_dense := alphaFiberAmbient_dense b α hα
  form := weightedFiberHamiltonianForm m hm hr hb hp b hinv α hα c
  hermitian := weightedFiberHamiltonianForm_hermitian m hm hr hb hp b hinv α hα c
  continuous_form := weightedFiberHamiltonianForm_continuous m hm hr hb hp b hinv α hα c
  shift := weightedFiberInteractionRemainder m hm hr hb hp b hinv c+1
  lower := 1/2
  upper := 3/2+2*weightedFiberInteractionRemainder m hm hr hb hp b hinv c
  lower_pos := by norm_num
  lower_le_upper := by linarith [weightedFiberInteractionRemainder_nonneg m hm hr hb hp b hinv c]
  lower_bound := fun u => (weightedFiberHamiltonianForm_shift_bounds m hm hr hb hp b hinv α hα c u).1
  upper_bound := fun u => (weightedFiberHamiltonianForm_shift_bounds m hm hr hb hp b hinv α hα c u).2

theorem weightedFiberHamiltonianForm_closed :
    CompleteSpace (EnergySpace (weightedFiberClosedData m hm hr hb hp b hinv α hα c)) := inferInstance

/-- The same smooth compact full-sector core remains dense in the shifted
form norm, since the proved energy norm is equivalent to the graph norm. -/
theorem weightedFiberHamiltonianForm_core :
    Dense {u : EnergySpace (weightedFiberClosedData m hm hr hb hp b hinv α hα c) |
      HasSmoothCompactFiniteSectors (alphaFiberAmbient b α
        (energyCoordinates (weightedFiberClosedData m hm hr hb hp b hinv α hα c) u))} := by
  let d := weightedFiberClosedData m hm hr hb hp b hinv α hα c
  let e := energyEquiv d
  intro u
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp (dense_smoothCompactMomentumNumber b α (e u))
  have hlim := (e.symm.continuous.tendsto (e u)).comp ht
  rw [e.symm_apply_apply] at hlim
  apply mem_closure_of_tendsto hlim
  apply Eventually.of_forall
  intro n
  change HasSmoothCompactFiniteSectors (alphaFiberAmbient b α (e (e.symm (v n))))
  rw [e.apply_symm_apply]
  exact hv n

theorem weightedFiberHamiltonianForm_bounded_below (u : AlphaMomentumNumberGraph b α) :
    -(weightedFiberInteractionRemainder m hm hr hb hp b hinv c+1)*‖alphaFiberAmbient b α u‖^2 ≤
      (weightedFiberHamiltonianForm m hm hr hb hp b hinv α hα c u u).re := by
  have h := (weightedFiberHamiltonianForm_shift_bounds m hm hr hb hp b hinv α hα c u).1
  nlinarith [sq_nonneg ‖u‖]

end Spatial.Bosons

end
end

section

/-! The infinitesimal bounds in the original kinetic and unscaled
number norms. Only the proved exact graph norm identities are used. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Bosons
open Spatial.Analysis Spatial.Operators
variable {J : Type*}

/-- Exact graph energy in the original common momentum/number domain. -/
theorem alphaMomentumNumberGraph_norm_sq_eq (b : HilbertBasis J ℂ OneBoson)
    (α : ℝ) (hα : 1 ≤ α) (u : AlphaMomentumNumberGraph b α) :
    let v : (jointMomentumNumber b).domain :=
      ⟨(alphaFiberInput b α u).val,
        (alphaJointMomentumNumber_domain b α (by linarith) _).mp (alphaFiberInput b α u).property⟩
    ‖u‖^2 = ‖alphaFiberAmbient b α u‖^2 +
      (∑ j : Fin 3, ‖jointMomentumNumber b v (.inl j)‖^2) +
      α⁻¹^2*‖jointMomentumNumber b v (.inr ())‖^2 := by
  let v : (jointMomentumNumber b).domain :=
    ⟨(alphaFiberInput b α u).val,
      (alphaJointMomentumNumber_domain b α (by linarith) _).mp (alphaFiberInput b α u).property⟩
  have hv : alphaMomentumNumberInput b α (by linarith) v = alphaFiberInput b α u := Subtype.ext rfl
  have hl : graphLift (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α)
      (alphaMomentumNumberInput b α (by linarith) v) = u := by
    rw [hv]
    exact (graphDomainEquiv (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α)).apply_symm_apply u
  have h := alphaMomentumNumberGraph_norm_sq b α (by linarith) v
  rw [hl] at h
  have he : v.val = alphaFiberAmbient b α u := alphaFiberInput_val b α u
  rw [he] at h
  exact h

variable (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
  {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
    m n (coordinatePermutation (n+1) (extendSpectator n τ) K) = m n K)

/-- Constants precede alpha and the state; N remains the original number. -/
theorem weightedFullSingularForm_infinitesimal_relative_bound (c η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : ℝ) (hα : 1 ≤ α) (u : AlphaFullFormDomain α),
      let v : freeFormOperator.domain := alphaFullToFreeForm α hα u
      ‖weightedFullAlphaSingularHermitianForm m hm hr hb hp α hα c u u‖ ≤
        η*(‖freeMomentumModulus ⟨v.val,freeForm_momentum_mem v⟩‖^2+
          α⁻¹^2*‖freeRootNumber ⟨v.val,freeForm_rootNumber_mem v⟩‖^2)+
          C*‖alphaFullPhysicalInclusion α u‖^2 := by
  obtain ⟨C,hC,hbound⟩ := weightedFullAlphaSingularHermitianForm_infinitesimal_graph_bound m hm hr hb hp c η hη
  refine ⟨C+η,by linarith,?_⟩
  intro α hα u
  let v : freeFormOperator.domain := alphaFullToFreeForm α hα u
  have hsq := alphaFullToFreeForm_norm_sq α hα u
  have he : ‖v.val‖ = ‖alphaFullPhysicalInclusion α u‖ := by
    have h := alphaFullToFreeForm_ambient α hα u
    rw [freeFormDomainInclusion_apply] at h
    exact congrArg norm h
  dsimp only at hsq
  rw [he] at hsq
  calc
    _ ≤ η*‖u‖^2+C*‖alphaFullPhysicalInclusion α u‖^2 := hbound α hα u
    _ = _ := by rw [hsq]; ring

theorem weightedFiberSingularForm_infinitesimal_relative_bound
    (b : HilbertBasis J ℂ OneBoson)
    (hinv : ∀ n a K, m n (configurationShift (n+1) a K) = m n K)
    (c η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : ℝ) (hα : 1 ≤ α) (u : AlphaMomentumNumberGraph b α),
      let v : (jointMomentumNumber b).domain :=
        ⟨(alphaFiberInput b α u).val,
          (alphaJointMomentumNumber_domain b α (by linarith) _).mp (alphaFiberInput b α u).property⟩
      ‖weightedFiberSingularHermitianForm m hm hr hb hp b hinv α hα c u u‖ ≤
        η*((∑ j : Fin 3, ‖jointMomentumNumber b v (.inl j)‖^2)+
          α⁻¹^2*‖jointMomentumNumber b v (.inr ())‖^2)+C*‖alphaFiberAmbient b α u‖^2 := by
  obtain ⟨C,hC,hbound⟩ := weightedFiberSingularHermitianForm_infinitesimal_graph_bound m hm hr hb hp b hinv c η hη
  refine ⟨C+η,by linarith,?_⟩
  intro α hα u
  have hsq := alphaMomentumNumberGraph_norm_sq_eq b α hα u
  calc
    _ ≤ η*‖u‖^2+C*‖alphaFiberAmbient b α u‖^2 := hbound α hα u
    _ = _ := by rw [hsq]; ring

end Spatial.Bosons

end
end

section

/-! Energy-window coercivity for the literal unit-weight full/fiber forms.
The original Fock carrier, physical Fourier coefficient and unscaled number
operator are retained; no separate Hamiltonian backend is identified here. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Bosons
open Spatial.Analysis Spatial.Operators

def unitConfigurationWeight (n : ℕ) : Coordinates (n+1) → ℂ := fun _ => 1

theorem unitConfigurationWeight_measurable (n : ℕ) : Measurable (unitConfigurationWeight n) := measurable_const

theorem unitConfigurationWeight_bound (n : ℕ) :
    ∀ᵐ K ∂sectorMeasure (n+1), ‖unitConfigurationWeight n K‖ ≤ (1:ℝ) :=
  Eventually.of_forall (fun _ => by simp [unitConfigurationWeight])

theorem unitConfigurationWeight_permutation (n : ℕ) (τ : Equiv.Perm (Fin n)) (K : Coordinates (n+1)) :
    unitConfigurationWeight n (coordinatePermutation (n+1) (extendSpectator n τ) K) = unitConfigurationWeight n K := rfl

theorem unitConfigurationWeight_covariance (n : ℕ) (a : Spatial.EuclideanSpace3) (K : Coordinates (n+1)) :
    unitConfigurationWeight n (configurationShift (n+1) a K) = unitConfigurationWeight n K := rfl

variable {J : Type*} (b : HilbertBasis J ℂ OneBoson) (c : ℝ)
local notation "cv" => dilationAmplitude (2*Real.pi)
local notation "qFull" => weightedFullAlphaHamiltonianForm unitConfigurationWeight unitConfigurationWeight_measurable
  (r := 1) (by norm_num) unitConfigurationWeight_bound unitConfigurationWeight_permutation
local notation "qFiber" => weightedFiberHamiltonianForm unitConfigurationWeight unitConfigurationWeight_measurable
  (r := 1) (by norm_num) unitConfigurationWeight_bound unitConfigurationWeight_permutation b unitConfigurationWeight_covariance
local notation "CF" => weightedFullInteractionRemainder unitConfigurationWeight unitConfigurationWeight_measurable
  (r := 1) (by norm_num) unitConfigurationWeight_bound unitConfigurationWeight_permutation c
local notation "CB" => weightedFiberInteractionRemainder unitConfigurationWeight unitConfigurationWeight_measurable
  (r := 1) (by norm_num) unitConfigurationWeight_bound unitConfigurationWeight_permutation b unitConfigurationWeight_covariance c

/-- The source coefficient c_* may be chosen as 1/2, with one positive C_*
for both models and every alpha>=1. All number actions below are unscaled. -/
theorem unit_weight_energy_window_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) (hα : 1 ≤ α),
      (∀ u : AlphaFullFormDomain α,
        let v : freeFormOperator.domain := alphaFullToFreeForm α hα u
        (1/2)*(‖freeMomentumModulus ⟨v.val,freeForm_momentum_mem v⟩‖^2+
          α⁻¹^2*‖freeRootNumber ⟨v.val,freeForm_rootNumber_mem v⟩‖^2)-
          C*‖alphaFullPhysicalInclusion α u‖^2 ≤ (qFull α hα c u u).re) ∧
      (∀ u : AlphaMomentumNumberGraph b α,
        let v : (jointMomentumNumber b).domain :=
          ⟨(alphaFiberInput b α u).val,
            (alphaJointMomentumNumber_domain b α (by linarith) _).mp (alphaFiberInput b α u).property⟩
        (1/2)*((∑ j : Fin 3, ‖jointMomentumNumber b v (.inl j)‖^2)+
          α⁻¹^2*‖jointMomentumNumber b v (.inr ())‖^2)-
          C*‖alphaFiberAmbient b α u‖^2 ≤ (qFiber α hα c u u).re) := by
  have hF : 0 ≤ CF := weightedFullInteractionRemainder_nonneg unitConfigurationWeight unitConfigurationWeight_measurable
    (r := 1) (by norm_num) unitConfigurationWeight_bound unitConfigurationWeight_permutation c
  have hB : 0 ≤ CB := weightedFiberInteractionRemainder_nonneg unitConfigurationWeight unitConfigurationWeight_measurable
    (r := 1) (by norm_num) unitConfigurationWeight_bound unitConfigurationWeight_permutation b unitConfigurationWeight_covariance c
  refine ⟨CF+CB+2,by linarith,?_⟩
  intro α hα
  constructor
  · intro u
    have h := (weightedFullAlphaHamiltonianForm_shift_bounds unitConfigurationWeight unitConfigurationWeight_measurable
      (r := 1) (by norm_num) unitConfigurationWeight_bound unitConfigurationWeight_permutation α hα c u).1
    have hsq := alphaFullToFreeForm_norm_sq α hα u
    have he : ‖(show freeFormOperator.domain from alphaFullToFreeForm α hα u).val‖ =
        ‖alphaFullPhysicalInclusion α u‖ := by
      have hh := alphaFullToFreeForm_ambient α hα u
      rw [freeFormDomainInclusion_apply] at hh
      exact congrArg norm hh
    dsimp only at hsq ⊢
    rw [he] at hsq
    have hpos := mul_nonneg (show 0 ≤ CB+3/2 by linarith) (sq_nonneg ‖alphaFullPhysicalInclusion α u‖)
    nlinarith only [h,hsq,hpos]
  · intro u
    have h := (weightedFiberHamiltonianForm_shift_bounds unitConfigurationWeight unitConfigurationWeight_measurable
      (r := 1) (by norm_num) unitConfigurationWeight_bound unitConfigurationWeight_permutation b unitConfigurationWeight_covariance α hα c u).1
    have hsq := alphaMomentumNumberGraph_norm_sq_eq b α hα u
    dsimp only at hsq ⊢
    have hpos := mul_nonneg (show 0 ≤ CF+3/2 by linarith) (sq_nonneg ‖alphaFiberAmbient b α u‖)
    nlinarith only [h,hsq,hpos]

/-- The physical interaction is minus the field with positive coefficient c_v. -/
theorem physical_energy_window_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) (hα : 1 ≤ α),
      (∀ u : AlphaFullFormDomain α,
        let v : freeFormOperator.domain := alphaFullToFreeForm α hα u
        (1/2)*(‖freeMomentumModulus ⟨v.val,freeForm_momentum_mem v⟩‖^2+
          α⁻¹^2*‖freeRootNumber ⟨v.val,freeForm_rootNumber_mem v⟩‖^2)-
          C*‖alphaFullPhysicalInclusion α u‖^2 ≤ (qFull α hα (-cv) u u).re) ∧
      (∀ u : AlphaMomentumNumberGraph b α,
        let v : (jointMomentumNumber b).domain :=
          ⟨(alphaFiberInput b α u).val,
            (alphaJointMomentumNumber_domain b α (by linarith) _).mp (alphaFiberInput b α u).property⟩
        (1/2)*((∑ j : Fin 3, ‖jointMomentumNumber b v (.inl j)‖^2)+
          α⁻¹^2*‖jointMomentumNumber b v (.inr ())‖^2)-
          C*‖alphaFiberAmbient b α u‖^2 ≤ (qFiber α hα (-cv) u u).re) := by
  exact unit_weight_energy_window_bounds b (-cv)

end Spatial.Bosons

end
end
