import Mathlib.Data.Finsupp.Encodable
import ExcitationLowerBound.Coherent.Measure.CoherentBudgetNumberEnergy
import ExcitationLowerBound.Coherent.Measure.CoherentNumberIntegrability
import ExcitationLowerBound.Coherent.Measure.CoherentProjectedPotentialResolution
import ExcitationLowerBound.Coherent.Measure.MomentumCubeCoherentBasis
import StrongCoupling.Analysis.Sobolev.Embedding
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Spatial.Basic

/-!
# Coherent Joint Law
-/

section

/-! The retained complementary number energy and exact ordering correction.
Selected-mode number energy cancels before any separate estimate is taken. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Topology
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*} {d : ℕ}

def localizedComplementNumberEnergy (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (L : ℝ) (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (y : Spatial.EuclideanSpace3) : ℝ :=
  ‖numberHalfMap.compLpL 2 volume (inverseFrameLocalizedElectronNumberGraph b L U y)‖^2 -
    ∑ j : Fin d, ‖(ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume
      (inverseFrameLocalizedElectronNumberGraph b L U y)‖^2

theorem localizedComplementNumberEnergy_nonneg
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L : ℝ) (N : ℕ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (hU : (cutoff Sector N).compLpL 2 volume
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) =
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U)
    (y : Spatial.EuclideanSpace3) : 0 ≤ localizedComplementNumberEnergy b L U y := by
  have hcut : (cutoff Sector N).compLpL 2 volume
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume
        (inverseFrameLocalizedElectronNumberGraph b L U y)) =
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume
        (inverseFrameLocalizedElectronNumberGraph b L U y) := by
    rw [inverseFrameLocalizedElectronNumberGraph_embedding]
    exact inverseFrameLocalizedElectronState_cutoff b L N _ hU y
  unfold localizedComplementNumberEnergy
  rw [finiteModeElectronComplementNumberEnergy_eq_finite b N _ hcut]
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem localizedComplementNumberEnergy_integrable
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (hU : (cutoff Sector N).compLpL 2 volume
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) =
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) :
    Integrable (localizedComplementNumberEnergy b L U) := by
  have hc : Continuous (localizedComplementNumberEnergy b L U) := by
    unfold localizedComplementNumberEnergy
    exact (((numberHalfMap.compLpL 2 volume).continuous.comp
      (continuous_inverseFrameLocalizedElectronNumberGraph b L U)).norm.pow 2).sub
      (continuous_finsetSum _ (fun j _ =>
        (((ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume).continuous.comp
          (continuous_inverseFrameLocalizedElectronNumberGraph b L U)).norm.pow 2))
  apply (inverseFrameLocalizedElectronNumberGraph_number_resolution b L hL U).1.mono' hc.aestronglyMeasurable
  exact Eventually.of_forall (fun y => by
    rw [Real.norm_of_nonneg (localizedComplementNumberEnergy_nonneg b L N U hU y)]
    exact sub_le_self _ (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

private theorem ordering_add_complement (a n p r m D : ℝ)
    (hr : r = a*(p+D*m)) : a*(n-p)+r = a*n+D*a*m := by
  rw [hr]
  ring

/-- The exact joint field-plus-complement energy. This is the retained
number term in the manuscript, with the literal d/alpha² correction. -/
theorem unshiftedLocalizedCoherentSection_complement_field_resolution
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α : ℝ) (hL : 0 < L) (hα : 0 < α) (N : ℕ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hUG : (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U =
      G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
    (hG : (cutoff Sector N).compLp (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) :
    (α^2)⁻¹*(∫ y, localizedComplementNumberEnergy b L U y) +
      (α^2/Real.pi)^d * (∫ p : Spatial.EuclideanSpace3 × (Fin d → ℂ),
        ‖coherentClassicalField b p‖^2 *
        ‖unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) p.1 p.2‖^2
          ∂((volume : Measure Spatial.EuclideanSpace3).prod volume)) =
    (α^2)⁻¹*‖numberHalfMap.compLpL 2 volume U‖^2 +
      (d:ℝ)*(α^2)⁻¹*‖G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2 := by
  let C : ℝ := (α^2/Real.pi)^d
  let f (p : Spatial.EuclideanSpace3 × (Fin d → ℂ)) := ‖coherentClassicalField b p‖^2 *
    ‖unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) p.1 p.2‖^2
  have hU : (cutoff Sector N).compLpL 2 volume
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) =
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U := by rw [hUG]; exact hG
  have hi : Integrable f ((volume : Measure Spatial.EuclideanSpace3).prod volume) :=
    (unshiftedLocalizedCoherentSection_joint_field_moment b L α hL hα N G hG).1
  have hQ := localizedComplementNumberEnergy_integrable b L hL N U hU
  have hN := inverseFrameLocalizedElectronNumberGraph_number_resolution b L hL U
  have hM := electronLocalization_mass_resolution L hL (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
  have hp (y : Spatial.EuclideanSpace3) : (α^2)⁻¹*localizedComplementNumberEnergy b L U y +
      C*(∫ z : Fin d → ℂ, f (y,z)) =
      (α^2)⁻¹*‖numberHalfMap.compLpL 2 volume (inverseFrameLocalizedElectronNumberGraph b L U y)‖^2 +
        (d:ℝ)*(α^2)⁻¹*‖electronLocalization L y (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))‖^2 := by
    have hr := (unshiftedLocalizedCoherentSection_exact_field_moment b L α hα N U hU y).2
    rw [hUG] at hr
    exact ordering_add_complement _ _ _ _ _ _ hr
  change (α^2)⁻¹*(∫ y, localizedComplementNumberEnergy b L U y) + C*(∫ p, f p ∂((volume : Measure Spatial.EuclideanSpace3).prod volume)) = _
  rw [integral_prod _ hi]
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add (hQ.const_mul _) (hi.integral_prod_left.const_mul _)]
  rw [integral_congr_ae (Eventually.of_forall hp)]
  rw [integral_add (hN.1.const_mul _) (hM.1.const_mul _),
    integral_const_mul,integral_const_mul,hN.2,hM.2]

end Spatial.Analysis

end
end

section

/-! Joint coherent law on actual original cutoff form states. Auxiliary H¹
and number-graph representatives are derived, not assumed. -/
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace Topology ENNReal
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*} {d : ℕ}
private local instance : MeasurableSpace Spatial.OnePhonon := borel _
private local instance : BorelSpace Spatial.OnePhonon := ⟨rfl⟩

/-- Countability follows from the given orthonormal modes in the separable
physical one-boson space, so it is not an additional hypothesis. -/
private theorem coherentComplementIndex_countable (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) : Countable J := by
  let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let : IsSeparable (volume : Measure Spatial.EuclideanSpace3) := inferInstance
  let : SecondCountableTopology OneBoson := inferInstance
  let v : J → OneBoson := fun j => b (Sum.inr j)
  have hv : Orthonormal ℂ v := b.orthonormal.comp (fun j : J => Sum.inr j) Sum.inr_injective
  have hd : Set.univ.PairwiseDisjoint (fun j : J => Metric.ball (v j) (1/2:ℝ)) := by
    intro i hi j hj hij
    apply Metric.ball_disjoint_ball
    have hs : ‖v i-v j‖^2 = 2 := by
      rw [@norm_sub_sq ℂ,hv.norm_eq_one i,hv.norm_eq_one j,hv.inner_eq_zero hij]
      norm_num
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (v i-v j)]
  have hc := hd.countable_of_isOpen (fun _ _ => Metric.isOpen_ball)
    (fun j _ => Metric.nonempty_ball.mpr (by norm_num : (0:ℝ) < 1/2))
  exact Set.countable_univ_iff.mp hc

/-- The literal residual occupation coordinates supply the scalar testing
basis. Countability of its index is an indexing convention, not a state hypothesis. -/
def coherentResidualHilbertBasis (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) :
    HilbertBasis (J →₀ ℕ) ℂ (complementOccupationFock b) :=
  HilbertBasis.ofRepr (complementOccupationCoordinates b)

/-- Physical mass, kinetic and number graphs, probability, and all nonlinear
energy-integrability assertions, derived from the original finite-energy state. -/
theorem jointCoherentProbabilityLaw
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α : ℝ) (hL : 0 < L) (hα : 0 < α) (N : ℕ)
    (u : FreeFormDomain) (hcut : (cutoff Sector N).compLp (u.val : ElectronPhononSpace) = u.val)
    (hunit : ‖(u.val : ElectronPhononSpace)‖^2 = 1) :
    ∃ G : ResidualElectronSobolevSpace BosonicFockSpace,
    ∃ U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3),
      G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) = (u.val : ElectronPhononSpace) ∧
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U = (u.val : ElectronPhononSpace) ∧
      StronglyMeasurable (finiteLocalizedCoherentGraphSection b L α N G) ∧
      Continuous (localizedFiniteCoherentElectronNumberSection b L α N U) ∧
      (∀ p : Spatial.EuclideanSpace3 × (Fin d → ℂ),
        (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume
          (localizedFiniteCoherentElectronNumberSection b L α N U p) =
        (complementOccupationFock b).toSubmodule.subtypeL.compLpL 2 volume
          (unshiftedLocalizedCoherentSection b L α (u.val : ElectronPhononSpace) p.1 p.2)) ∧
      IsProbabilityMeasure (localizedCoherentFieldLaw b L α (u.val : ElectronPhononSpace)) ∧
      (α^2/Real.pi)^d * (∫ p : Spatial.EuclideanSpace3 × (Fin d → ℂ),
        ‖unshiftedLocalizedCoherentSection b L α (u.val : ElectronPhononSpace) p.1 p.2‖^2
          ∂((volume : Measure Spatial.EuclideanSpace3).prod volume)) = 1 ∧
      Integrable (fun p : Spatial.EuclideanSpace3 × (Fin d → ℂ) => ∑ j : Fin 3,
        ‖(finiteLocalizedCoherentGraphSection b L α N G p).val (StrongCoupling.Analysis.Sobolev.firstIndex j)‖^2)
          ((volume : Measure Spatial.EuclideanSpace3).prod volume) ∧
      (α^2/Real.pi)^d * (∫ p : Spatial.EuclideanSpace3 × (Fin d → ℂ), ∑ j : Fin 3,
        ‖(finiteLocalizedCoherentGraphSection b L α N G p).val (StrongCoupling.Analysis.Sobolev.firstIndex j)‖^2
          ∂((volume : Measure Spatial.EuclideanSpace3).prod volume)) =
        ∫ y : Spatial.EuclideanSpace3, ∑ j : Fin 3,
          ‖(localizedElectronSobolevGraph L G y).val (StrongCoupling.Analysis.Sobolev.firstIndex j)‖^2 ∧
      Integrable (fun p : Spatial.EuclideanSpace3 × (Fin d → ℂ) => ‖numberHalfMap.compLpL 2 volume
        (localizedFiniteCoherentElectronNumberSection b L α N U p)‖^2)
          ((volume : Measure Spatial.EuclideanSpace3).prod volume) ∧
      (α^2/Real.pi)^d * (∫ p : Spatial.EuclideanSpace3 × (Fin d → ℂ), ‖numberHalfMap.compLpL 2 volume
        (localizedFiniteCoherentElectronNumberSection b L α N U p)‖^2
          ∂((volume : Measure Spatial.EuclideanSpace3).prod volume)) =
        ∫ y : Spatial.EuclideanSpace3, ‖numberHalfMap.compLpL 2 volume (inverseFrameLocalizedElectronNumberGraph b L U y)‖^2 -
          ∑ j : Fin d, ‖(ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume
            (inverseFrameLocalizedElectronNumberGraph b L U y)‖^2 ∧
      Integrable (fun p : Spatial.EuclideanSpace3 × (Fin d → ℂ) =>
        sInf ((fun v : StrongCoupling.Analysis.Sobolev.WeakSpace 1 => StrongCoupling.Pekar.jointEnergy v (coherentClassicalField b p)) '' pekarNormalizedSet) *
          ‖unshiftedLocalizedCoherentSection b L α (u.val : ElectronPhononSpace) p.1 p.2‖^2)
            ((volume : Measure Spatial.EuclideanSpace3).prod volume) ∧
      Integrable (coherentPotentialPairing b (coherentResidualHilbertBasis b) L α N G)
        ((volume : Measure Spatial.EuclideanSpace3).prod volume) := by
  let : Countable J := coherentComplementIndex_countable b
  obtain ⟨G,hG,hD⟩ := exists_freeForm_electronSobolevGraph u
  have hr : (u.val : ElectronPhononSpace) ∈ (physicalNumberPower (1/2 : ℝ)).domain := by
    rw [← freeRootNumber_eq]
    exact freeForm_rootNumber_mem (show freeFormOperator.domain from u)
  obtain ⟨U,hU⟩ := exists_electronNumberGraph_lift (u.val : ElectronPhononSpace) hr
  have hGcut : (cutoff Sector N).compLp (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) := by
    rw [hG]
    exact hcut
  have hUcut : (cutoff Sector N).compLpL 2 volume
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) =
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U := by
    rw [hU]
    exact hcut
  have hmass := (unshiftedLocalizedCoherentSection_joint_mass_resolution b L α hL hα N G hGcut).2
  have hkin := finiteLocalizedCoherentGraphSection_joint_kinetic_resolution b L α hL hα N u hcut G hG
  have hnum := localizedFiniteCoherentElectronNumberSection_joint_resolution b L α hL hα N U
  refine ⟨G,U,hG,hU,stronglyMeasurable_finiteLocalizedCoherentGraphSection b L α N G,
    continuous_localizedFiniteCoherentElectronNumberSection b L α N U,?_,?_,?_,hkin.1,hkin.2,hnum.1,?_,?_,?_⟩
  · intro p
    simpa only [hU] using localizedFiniteCoherentElectronNumberSection_embedding b L α N U hUcut p.1 p.2
  · have hGunit : ‖G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2 = 1 := by
      simpa only [hG] using hunit
    have hp := localizedCoherentFieldLaw_isProbability b L α hL hα N G hGcut hGunit
    simpa only [hG] using hp
  · simpa only [hG,hunit] using hmass
  · exact localizedFiniteCoherentElectronNumberSection_physical_resolution b L α hL hα N U hUcut
  · simpa only [hG] using unshiftedLocalizedCoherentSection_pekarEnergy_integrable b L α hL hα N G hGcut
  · exact coherentPotentialPairing_integrable b (coherentResidualHilbertBasis b) L α hL hα N u hcut G hG

/-- Reuse the proved physical index countability when assembling later
coherent-energy identities, without an additional indexing hypothesis. -/
theorem countable_coherentComplementIndex (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) : Countable J :=
  coherentComplementIndex_countable b

end Spatial.Analysis

end
end
