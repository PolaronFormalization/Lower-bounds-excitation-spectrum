import ExcitationLowerBound.Coherent.Measure.CoherentBudgetNumberEnergy
import ExcitationLowerBound.Coherent.Measure.PhysicalElectronSobolevGraph
import ExcitationLowerBound.Electron.Localization.FullSpaceFourierDomains
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Fock.FiberWeyl
import StrongCoupling.Spatial.Fock.WeylGraphContinuity
import StrongCoupling.Spatial.Occupation.FiniteModeDiagonalForm

/-!
# Constant Weyl Number Energy
-/

section

/-! Exact number-form displacement on the original full Nhalf graph.
The strong-domain identity is extended through the existing dense exponential
core and existing continuous graph maps; no number-domain hypothesis is added. -/
noncomputable section
open Set
open scoped InnerProductSpace Topology
namespace Spatial.Bosons

theorem numberHalfExtended_energy (f : OneBoson) (u : PhononNumberFormGraph) :
    ‖numberHalfExtended f u‖^2 = ‖numberHalfMap u‖^2 +
      2*(⟪numberDomainEmbedding (1/2) (by norm_num) u,ordinaryAnnihilationHalfMap f u⟫_ℂ).re +
      ‖f‖^2*‖numberDomainEmbedding (1/2) (by norm_num) u‖^2 := by
  let i := numberDomainEmbedding (1/2) (by norm_num)
  let a := ordinaryAnnihilationHalfMap f
  let S : Set PhononNumberFormGraph := {v | ‖numberHalfExtended f v‖^2 =
    ‖numberHalfMap v‖^2+2*(⟪i v,a v⟫_ℂ).re+‖f‖^2*‖i v‖^2}
  have hp : Continuous (fun v : PhononNumberFormGraph => (⟪i v,a v⟫_ℂ).re) :=
    Complex.continuous_re.comp (i.continuous.inner (𝕜 := ℂ) a.continuous)
  have hr : Continuous (fun v : PhononNumberFormGraph =>
      ‖numberHalfMap v‖^2+2*(⟪i v,a v⟫_ℂ).re+‖f‖^2*‖i v‖^2) :=
    ((numberHalfMap.continuous.norm.pow 2).add (continuous_const.mul hp)).add
      (continuous_const.mul (i.continuous.norm.pow 2))
  have hclosed : IsClosed S := isClosed_eq ((numberHalfExtended f).continuous.norm.pow 2) hr
  have hdense : Dense S := numberHalfCore_dense.mono (by
    intro v hv
    let c : numberHalfCore := ⟨v,hv⟩
    let U : numberOperator.domain := ⟨i v,numberHalfCore_mem c⟩
    have he := weyl_half_square_on_number f U
    have hL : numberHalfExtended f v =
        numberPower Sector (1/2) (numberConjugationHalfInput (weylNumberInput f U)) :=
      numberHalfExtended_core f c
    have hN : numberConjugationHalfInput U = numberHalfWeightedInput v := by
      apply Subtype.ext
      rfl
    have hA : ordinaryAnnihilationRootInput f
        (numberConjugationFieldInput f (numberConjugationGraphInput U)) =
        ordinaryAnnihilationRootInput f (numberHalfWeightedInput v) := by
      apply Subtype.ext
      rfl
    rw [← hL,hN,hA] at he
    exact he)
  have hS : S = Set.univ := hclosed.closure_eq.symm.trans hdense.closure_eq
  exact show u ∈ S from hS.symm ▸ Set.mem_univ u

/-- The graph transport has precisely the original Weyl-transformed physical
vector and the original unscaled number-half action. -/
theorem weylWeightedMap_numberHalfMap (f : OneBoson) (u : PhononNumberFormGraph) :
    numberHalfMap (weylWeightedMap (1/2) (by norm_num) (by norm_num) f u) = numberHalfExtended f u := by
  have hi : numberDomainEmbedding (1/2) (by norm_num)
      (weylWeightedMap (1/2) (by norm_num) (by norm_num) f u) =
      weylUnitary f (numberDomainEmbedding (1/2) (by norm_num) u) :=
    weylWeightedInput_embedding (1/2) (by norm_num) (by norm_num) f u
  have hg := (numberPower Sector (1/2)).mem_graph
    (numberHalfWeightedInput (weylWeightedMap (1/2) (by norm_num) (by norm_num) f u))
  change (numberDomainEmbedding (1/2) (by norm_num)
    (weylWeightedMap (1/2) (by norm_num) (by norm_num) f u),
    numberHalfMap (weylWeightedMap (1/2) (by norm_num) (by norm_num) f u)) ∈
      (numberPower Sector (1/2)).graph at hg
  rw [hi] at hg
  exact (numberPower Sector (1/2)).mem_graph_snd_inj hg (numberHalfExtended_graph f u) rfl

theorem weylWeightedMap_numberHalf_energy (f : OneBoson) (u : PhononNumberFormGraph) :
    ‖numberHalfMap (weylWeightedMap (1/2) (by norm_num) (by norm_num) f u)‖^2 =
      ‖numberHalfMap u‖^2 +
      2*(⟪numberDomainEmbedding (1/2) (by norm_num) u,ordinaryAnnihilationHalfMap f u⟫_ℂ).re +
      ‖f‖^2*‖numberDomainEmbedding (1/2) (by norm_num) u‖^2 := by
  rw [weylWeightedMap_numberHalfMap]
  exact numberHalfExtended_energy f u

/-- The full unshifted operator-domain statement, with no D(N) restriction. -/
theorem weyl_numberHalf_energy (f : OneBoson) (u : (numberPower Sector (1/2)).domain) :
    ‖numberPower Sector (1/2) (weylHalfInput f u)‖^2 =
      ‖numberPower Sector (1/2) u‖^2+
      2*(⟪u.val,ordinaryAnnihilation f (ordinaryAnnihilationRootInput f u)⟫_ℂ).re+
      ‖f‖^2*‖u.val‖^2 := by
  have h := numberHalfExtended_energy f (numberHalfGraphInput u)
  have hA : ordinaryAnnihilationHalfMap f (numberHalfGraphInput u) =
      ordinaryAnnihilation f (ordinaryAnnihilationRootInput f u) := by
    rw [ordinaryAnnihilationHalfMap_apply]
    apply congrArg (ordinaryAnnihilation f)
    apply Subtype.ext
    exact numberHalfGraphInput_embedding u
  rw [numberHalfGraphInput_value,numberHalfGraphInput_embedding,hA] at h
  rw [weylHalf_action]
  exact h

private theorem annihilationHalf_coherent (h g : OneBoson) :
    ordinaryAnnihilationHalfMap h (coherentExponentialWeighted (1/2) (by norm_num) g) =
      ⟪h,g⟫_ℂ • exponentialVector g := by
  rw [ordinaryAnnihilationHalfMap_apply]
  have hi : ordinaryAnnihilationRootInput h (numberHalfWeightedInput
      (coherentExponentialWeighted (1/2) (by norm_num) g)) =
      ordinaryAnnihilationAllInput h (coherentExponentialAll g) := by
    apply Subtype.ext
    change numberDomainEmbedding (1/2) (by norm_num)
      (coherentExponentialWeighted (1/2) (by norm_num) g) = exponentialVector g
    rw [numberDomainEmbedding_apply,coherentExponentialWeighted_ambient]
  rw [hi]
  exact exponentialVector_annihilation h g

/-- The existing coherent-vector intertwining extends by the EXISTING dense
number-form core through the original bounded graph maps. -/
theorem weylWeightedMap_annihilation_intertwine (f h : OneBoson) (u : PhononNumberFormGraph) :
    ordinaryAnnihilationHalfMap h (weylWeightedMap (1/2) (by norm_num) (by norm_num) f u) =
      weylUnitary f (ordinaryAnnihilationHalfMap h u+
        ⟪h,f⟫_ℂ • numberDomainEmbedding (1/2) (by norm_num) u) := by
  have heq : (ordinaryAnnihilationHalfMap h).comp (weylWeightedMap (1/2) (by norm_num) (by norm_num) f) =
      (weylUnitary f : BosonicFockSpace →L[ℂ] BosonicFockSpace).comp
        (ordinaryAnnihilationHalfMap h+⟪h,f⟫_ℂ • numberDomainEmbedding (1/2) (show (0:ℝ) ≤ 1/2 from by norm_num)) := by
    apply ContinuousLinearMap.ext_on numberHalfCore_dense
    rintro v ⟨g,rfl⟩
    change ordinaryAnnihilationHalfMap h (weylWeightedMap (1/2) (by norm_num) (by norm_num) f
      (coherentExponentialWeighted (1/2) (by norm_num) g)) =
      weylUnitary f (ordinaryAnnihilationHalfMap h (coherentExponentialWeighted (1/2) (by norm_num) g)+
        ⟪h,f⟫_ℂ • numberDomainEmbedding (1/2) (by norm_num)
          (coherentExponentialWeighted (1/2) (by norm_num) g))
    have hi : ordinaryAnnihilationRootInput h (numberHalfWeightedInput
        (weylWeightedMap (1/2) (by norm_num) (by norm_num) f
          (coherentExponentialWeighted (1/2) (by norm_num) g))) =
        weylCoherentAnnihilationInput f h g := by
      apply Subtype.ext
      change numberDomainEmbedding (1/2) (by norm_num)
        (weylWeightedMap (1/2) (by norm_num) (by norm_num) f
          (coherentExponentialWeighted (1/2) (by norm_num) g)) = weylUnitary f (exponentialVector g)
      have hb := weylWeightedInput_embedding (1/2) (by norm_num) (by norm_num) f
        (coherentExponentialWeighted (1/2) (by norm_num) g)
      exact hb.trans (congrArg (weylUnitary f) (by
        rw [numberDomainEmbedding_apply,coherentExponentialWeighted_ambient]))
    rw [ordinaryAnnihilationHalfMap_apply,hi,weyl_annihilation_coherent_intertwine,
      annihilationHalf_coherent,numberDomainEmbedding_apply,coherentExponentialWeighted_ambient,← add_smul]
  exact congrArg (fun T : PhononNumberFormGraph →L[ℂ] BosonicFockSpace => T u) heq

theorem weylWeightedMap_annihilation_conjugation (f h : OneBoson) (u : PhononNumberFormGraph) :
    (weylUnitary f).symm
      (ordinaryAnnihilationHalfMap h (weylWeightedMap (1/2) (by norm_num) (by norm_num) f u)) =
      ordinaryAnnihilationHalfMap h u+⟪h,f⟫_ℂ • numberDomainEmbedding (1/2) (by norm_num) u := by
  rw [weylWeightedMap_annihilation_intertwine,LinearIsometryEquiv.symm_apply_apply]

/-- Literal annihilation covariance on the full original Nhalf domain. -/
theorem weyl_annihilation_numberHalf_conjugation (f h : OneBoson)
    (u : (numberPower Sector (1/2)).domain) :
    (weylUnitary f).symm
      (ordinaryAnnihilation h (ordinaryAnnihilationRootInput h (weylHalfInput f u))) =
      ordinaryAnnihilation h (ordinaryAnnihilationRootInput h u)+⟪h,f⟫_ℂ • u.val := by
  have hc := weylWeightedMap_annihilation_conjugation f h (numberHalfGraphInput u)
  have hW : numberDomainEmbedding (1/2) (by norm_num)
      (weylWeightedMap (1/2) (by norm_num) (by norm_num) f (numberHalfGraphInput u)) =
      (weylHalfInput f u).val := by
    have he := weylWeightedInput_embedding (1/2) (by norm_num) (by norm_num) f (numberHalfGraphInput u)
    exact he.trans (congrArg (weylUnitary f) (numberHalfGraphInput_embedding u))
  have hA : ordinaryAnnihilationHalfMap h
      (weylWeightedMap (1/2) (by norm_num) (by norm_num) f (numberHalfGraphInput u)) =
      ordinaryAnnihilation h (ordinaryAnnihilationRootInput h (weylHalfInput f u)) := by
    rw [ordinaryAnnihilationHalfMap_apply]
    apply congrArg (ordinaryAnnihilation h)
    apply Subtype.ext
    exact hW
  have hB : ordinaryAnnihilationHalfMap h (numberHalfGraphInput u) =
      ordinaryAnnihilation h (ordinaryAnnihilationRootInput h u) := by
    rw [ordinaryAnnihilationHalfMap_apply]
    apply congrArg (ordinaryAnnihilation h)
    apply Subtype.ext
    exact numberHalfGraphInput_embedding u
  rw [hA,hB,numberHalfGraphInput_embedding] at hc
  exact hc

end Spatial.Bosons

end
end

section

/-! The EXISTING fiberwise Weyl unitary with a constant phonon parameter
preserves the original full form domain and commutes with actual weak electron
derivatives. No momentum regularity of the phonon parameter is required. -/
noncomputable section
open MeasureTheory Filter Set
open scoped InnerProductSpace Topology ENNReal
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators SpatialInteraction.GrossTransform

theorem fiberWeyl_const_eq_amplify (f : OneBoson) (u : ElectronPhononSpace) :
    fiberWeylUnitary (fun _ => f) stronglyMeasurable_const u =
      amplify volume (weylUnitary f : BosonicFockSpace →L[ℂ] BosonicFockSpace) u := by
  apply Lp.ext
  filter_upwards [fiberWeylUnitary_ae (fun _ => f) stronglyMeasurable_const u,
    amplify_ae volume (weylUnitary f : BosonicFockSpace →L[ℂ] BosonicFockSpace) u] with x hw ha
  exact hw.trans ha.symm

theorem fiberWeyl_const_electronFourier (f : OneBoson) (u : ElectronPhononSpace) :
    physicalFourierUnitary (fiberWeylUnitary (fun _ => f) stronglyMeasurable_const u) =
      fiberWeylUnitary (fun _ => f) stronglyMeasurable_const (physicalFourierUnitary u) := by
  simp_rw [fiberWeyl_const_eq_amplify]
  exact smoothProduct_fourier_postcomp (weylUnitary f : BosonicFockSpace →L[ℂ] BosonicFockSpace) u

/-- This single original multiplier-graph identity covers radial momentum and
all three coordinate momenta. -/
theorem fiberWeyl_const_fourierMultiplier_graph (f : OneBoson)
    (m : Spatial.EuclideanSpace3 → ℝ) (u v : ElectronPhononSpace)
    (hu : (u,v) ∈ (fourierMultiplier m).graph) :
    (fiberWeylUnitary (fun _ => f) stronglyMeasurable_const u,
      fiberWeylUnitary (fun _ => f) stronglyMeasurable_const v) ∈ (fourierMultiplier m).graph := by
  apply (fourierMultiplier_graph_iff_ae m _ _).mpr
  have h := (fourierMultiplier_graph_iff_ae m u v).mp hu
  rw [fiberWeyl_const_electronFourier,fiberWeyl_const_electronFourier]
  filter_upwards [h,fiberWeylUnitary_ae (fun _ => f) stronglyMeasurable_const (physicalFourierUnitary u),
    fiberWeylUnitary_ae (fun _ => f) stronglyMeasurable_const (physicalFourierUnitary v)] with p hp hx hy
  rw [hx,hy,← hp,map_smul]

theorem fiberWeyl_const_radial_graph (f : OneBoson) (u : freeMomentumModulus.domain) :
    (fiberWeylUnitary (fun _ => f) stronglyMeasurable_const u.val,
      fiberWeylUnitary (fun _ => f) stronglyMeasurable_const (freeMomentumModulus u)) ∈
      freeMomentumModulus.graph := by
  have hs := freeMomentumModulus.mem_graph u
  have he := congrArg (fun A : ElectronPhononSpace →ₗ.[ℂ] ElectronPhononSpace => A.graph)
    freeMomentumModulus_eq_absoluteMomentumPower
  rw [he] at hs ⊢
  exact fiberWeyl_const_fourierMultiplier_graph f (fun p => ‖p‖^(1:ℝ)) _ _ hs

theorem fiberWeyl_const_freeForm_mem (f : OneBoson) (u : FreeFormDomain) :
    fiberWeylUnitary (fun _ => f) stronglyMeasurable_const u.val ∈ freeFormOperator.domain := by
  rw [freeForm_domain_intersection]
  refine ⟨freeMomentumModulus.mem_domain_of_mem_graph
    (fiberWeyl_const_radial_graph f ⟨u.val,freeForm_momentum_mem (show freeFormOperator.domain from u)⟩),?_⟩
  have hb : eLpNormEssSup (fun _ : Spatial.EuclideanSpace3 => f) volume ≤ ENNReal.ofReal ‖f‖ :=
    eLpNormEssSup_le_of_ae_bound (Eventually.of_forall (fun _ => le_rfl))
  exact (fiberWeyl_number_domain_iff (1/2) (by norm_num) (by norm_num)
    (fun _ => f) stronglyMeasurable_const (hb.trans_lt ENNReal.ofReal_lt_top) u.val).mpr (uniformRootInput u).property

/-- The preserved original weak H¹ graph records commutation for every weak
component, including the zeroth component and all first electron derivatives. -/
theorem fiberWeyl_const_weak_electron_graph (f : OneBoson)
    (G : ResidualElectronSobolevSpace BosonicFockSpace) :
    ∃ H : ResidualElectronSobolevSpace BosonicFockSpace,
      ∀ β : StrongCoupling.Analysis.Sobolev.MultiIndex 1, H.val β =
        fiberWeylUnitary (fun _ => f) stronglyMeasurable_const (G.val β) := by
  refine ⟨residualElectronSobolevFrame (weylUnitary f) G,?_⟩
  intro β
  change amplify volume (weylUnitary f : BosonicFockSpace →L[ℂ] BosonicFockSpace) (G.val β) = _
  exact (fiberWeyl_const_eq_amplify f (G.val β)).symm

/-- Domain equality, using the EXISTING inverse Weyl unitary, not a separate
operator constructed for the proof. -/
theorem fiberWeyl_const_freeFormDomain_iff (f : OneBoson) (u : ElectronPhononSpace) :
    fiberWeylUnitary (fun _ => f) stronglyMeasurable_const u ∈ freeFormOperator.domain ↔
      u ∈ freeFormOperator.domain := by
  constructor
  · intro hu
    have hb := fiberWeyl_const_freeForm_mem (-f)
      (⟨fiberWeylUnitary (fun _ => f) stronglyMeasurable_const u,hu⟩ : FreeFormDomain)
    have he : fiberWeylUnitary (fun _ => -f) stronglyMeasurable_const
        (fiberWeylUnitary (fun _ => f) stronglyMeasurable_const u) = u := by
      calc
        _ = (fiberWeylUnitary (fun _ => f) stronglyMeasurable_const).symm
            (fiberWeylUnitary (fun _ => f) stronglyMeasurable_const u) :=
          (fiberWeylUnitary_symm_apply (fun _ => f) stronglyMeasurable_const _).symm
        _ = u := LinearIsometryEquiv.symm_apply_apply _ _
    exact he ▸ hb
  · intro hu
    exact fiberWeyl_const_freeForm_mem f ⟨u,hu⟩

end Spatial.Analysis

end
end

section

/-! Exact original number-form energy for a constant fiber Weyl map. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace Topology
namespace Spatial.Analysis
open Spatial.Bosons

theorem electronNumberGraph_weyl_embedding (f : OneBoson)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
    (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume
      ((weylWeightedMap (1/2) (by norm_num) (by norm_num) f).compLpL 2 volume U) =
    fiberWeylUnitary (fun _ => f) stronglyMeasurable_const
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) := by
  apply Lp.ext
  filter_upwards [(numberDomainEmbedding (1/2) (by norm_num)).coeFn_compLpL
      ((weylWeightedMap (1/2) (by norm_num) (by norm_num) f).compLpL 2 volume U),
    (weylWeightedMap (1/2) (by norm_num) (by norm_num) f).coeFn_compLpL U,
    fiberWeylUnitary_ae (fun _ => f) stronglyMeasurable_const
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U),
    (numberDomainEmbedding (1/2) (by norm_num)).coeFn_compLpL U] with x hi hw hf hu
  rw [hi,hw,hf,hu]
  exact weylWeightedInput_embedding (1/2) (by norm_num) (by norm_num) f (U x)

theorem electronNumberGraph_weyl_energy (f : OneBoson)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
    ‖numberHalfMap.compLpL 2 volume
      ((weylWeightedMap (1/2) (by norm_num) (by norm_num) f).compLpL 2 volume U)‖^2 =
    ‖numberHalfMap.compLpL 2 volume U‖^2 +
      2*(⟪(numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U,
        (ordinaryAnnihilationHalfMap f).compLpL 2 volume U⟫_ℂ).re +
      ‖f‖^2*‖(numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U‖^2 := by
  let i := (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U
  let a := (ordinaryAnnihilationHalfMap f).compLpL 2 volume U
  let n := numberHalfMap.compLpL 2 volume U
  let w := numberHalfMap.compLpL 2 volume
    ((weylWeightedMap (1/2) (by norm_num) (by norm_num) f).compLpL 2 volume U)
  have he : (fun x : Spatial.EuclideanSpace3 => ‖w x‖^2) =ᵐ[volume]
      (fun x => ‖n x‖^2 + 2*(⟪i x,a x⟫_ℂ).re + ‖f‖^2*‖i x‖^2) := by
    filter_upwards [numberHalfMap.coeFn_compLpL
        ((weylWeightedMap (1/2) (by norm_num) (by norm_num) f).compLpL 2 volume U),
      (weylWeightedMap (1/2) (by norm_num) (by norm_num) f).coeFn_compLpL U,
      numberHalfMap.coeFn_compLpL U,
      (numberDomainEmbedding (1/2) (by norm_num)).coeFn_compLpL U,
      (ordinaryAnnihilationHalfMap f).coeFn_compLpL U] with x hw hv hn hi ha
    change ‖w x‖^2 = _
    change ‖(numberHalfMap.compLpL 2 volume
      ((weylWeightedMap (1/2) (by norm_num) (by norm_num) f).compLpL 2 volume U)) x‖^2 = _
    simp only [hw,hv]
    simpa only [←hn,←hi,←ha] using weylWeightedMap_numberHalf_energy f (U x)
  have hn : Integrable (fun x => ‖n x‖^2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp n).aestronglyMeasurable).mp (Lp.memLp n)
  have hi : Integrable (fun x => ‖i x‖^2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp i).aestronglyMeasurable).mp (Lp.memLp i)
  have ha := (L2.integrable_inner (𝕜 := ℂ) i a).re
  have hr : (∫ x, (⟪i x,a x⟫_ℂ).re) = (⟪i,a⟫_ℂ).re := by
    exact integral_re (L2.integrable_inner (𝕜 := ℂ) i a)
  change ‖w‖^2 = ‖n‖^2 + 2*(⟪i,a⟫_ℂ).re + ‖f‖^2*‖i‖^2
  calc
    ‖w‖^2 = ∫ x, (‖n x‖^2 + 2*(⟪i x,a x⟫_ℂ).re) + ‖f‖^2*‖i x‖^2 :=
      (l2_norm_sq (𝕜 := ℂ) w).trans (integral_congr_ae he)
    _ = (∫ x, ‖n x‖^2 + 2*(⟪i x,a x⟫_ℂ).re) +
        ∫ x, ‖f‖^2*‖i x‖^2 := integral_add (hn.add (ha.const_mul 2)) (hi.const_mul _)
    _ = ((∫ x, ‖n x‖^2) + ∫ x, 2*(⟪i x,a x⟫_ℂ).re) +
        ∫ x, ‖f‖^2*‖i x‖^2 := congrArg (fun r : ℝ => r + ∫ x, ‖f‖^2*‖i x‖^2)
          (integral_add hn (ha.const_mul 2))
    _ = _ := by
      rw [integral_const_mul,integral_const_mul,hr,
        ←l2_norm_sq (𝕜 := ℂ),←l2_norm_sq (𝕜 := ℂ)]

/-- Identify the full-space graph formula with the original physical Nhalf,
for any original-domain representative of the actual Weyl-transformed state. -/
theorem fiberWeyl_const_physicalNumber_energy (f : OneBoson)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (u v : (physicalNumberPower (1/2)).domain)
    (hu : (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U = u.val)
    (hv : v.val = fiberWeylUnitary (fun _ => f) stronglyMeasurable_const u.val) :
    ‖physicalNumberPower (1/2) v‖^2 = ‖physicalNumberPower (1/2) u‖^2 +
      2*(⟪u.val,(ordinaryAnnihilationHalfMap f).compLpL 2 volume U⟫_ℂ).re +
      ‖f‖^2*‖u.val‖^2 := by
  have hw : (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume
      ((weylWeightedMap (1/2) (by norm_num) (by norm_num) f).compLpL 2 volume U) = v.val := by
    rw [electronNumberGraph_weyl_embedding,hu,hv]
  have h := electronNumberGraph_weyl_energy f U
  rw [electronNumberGraph_numberHalf_physical _ v hw,
    electronNumberGraph_numberHalf_physical U u hu,hu] at h
  exact h

end Spatial.Analysis

end
end
