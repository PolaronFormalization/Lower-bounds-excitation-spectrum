import ExcitationLowerBound.Coherent.Measure.CoherentJointResolutions
import StrongCoupling.Analysis.Sobolev.Embedding
import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Spatial.Analysis.SmoothTestDensity

/-!
# Coherent Law Expectations
-/

section

/-! Finite-cutoff Parseval in the actual physical electron graph. Weak-derivative
uniqueness propagates its zeroth cutoff support to all three derivatives. -/
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace Topology ENNReal
namespace Spatial.Analysis
variable {I R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]

theorem residualElectronSobolev_zero_of_zeroth_zero (b : HilbertBasis I ℂ R)
    (G : ResidualElectronSobolevSpace R) (h0 : G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) = 0) : G = 0 := by
  obtain ⟨u,hu⟩ := (residualElectronWeakGraph_iff_coordinates b (fun β => G.val β)).mp
    ((mem_residualElectronSobolevGraph G.val).mp G.property)
  have hzero (i : I) : (u i).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) = 0 := by
    have h := residualElectronBasisCoefficient_coordinateIsometry b
      (pekarResidualSobolevCoordinates u (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) i
    change residualElectronBasisCoefficient (b i)
      (pekarResidualGraphComponent b.orthonormal u (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) =
        (u i).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) at h
    rw [hu (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1),h0,map_zero] at h
    exact h.symm
  have huz : u = 0 := by
    apply lp.ext
    funext i
    exact StrongCoupling.Analysis.Sobolev.weakSpace_zero_of_zeroth_zero (u i) (hzero i)
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  funext β
  change G.val β = 0
  rw [← hu β,huz]
  change residualElectronCoordinateIsometry b.orthonormal (pekarResidualSobolevCoordinates 0 β) = 0
  have hc : pekarResidualSobolevCoordinates (0 : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) β = 0 := by
    apply lp.ext
    funext i
    rfl
  rw [hc,map_zero]

theorem residualElectronSobolev_zeroth_injective (b : HilbertBasis I ℂ R) :
    Function.Injective (fun G : ResidualElectronSobolevSpace R => G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) := by
  intro G H h
  apply sub_eq_zero.mp
  apply residualElectronSobolev_zero_of_zeroth_zero b (G-H)
  change G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)-H.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)=0
  exact sub_eq_zero.mpr h

open Spatial.Bosons
variable {J : Type*} {d : ℕ}

/-- A physical cutoff on the electron vector holds on all weak derivatives. -/
theorem residualElectronSobolev_cutoff_components (b : HilbertBasis J ℂ OneBoson) (N : ℕ)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hG : (cutoff Sector N).compLpL 2 volume (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) =
      G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) (β : StrongCoupling.Analysis.Sobolev.MultiIndex 1) :
    (cutoff Sector N).compLpL 2 volume (G.val β) = G.val β := by
  have he : residualElectronSobolevMap (cutoff Sector N) G = G := by
    apply residualElectronSobolev_zeroth_injective (occupationFockHilbertBasis b)
    exact hG
  exact congrArg (fun H : ResidualElectronSobolevSpace BosonicFockSpace => H.val β) he

theorem finiteModeFockFactorization_cutoff_norm_sq (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (N : ℕ) (u : BosonicFockSpace) (hu : cutoff Sector N u = u) :
    (∑ h ∈ finiteModeHardOccupations d N, ‖finiteModeFockFactorization b u h‖^2) = ‖u‖^2 := by
  have hn := lp.norm_rpow_eq_tsum (show 0 < (2 : ℝ≥0∞).toReal by norm_num)
    (finiteModeFockFactorization b u)
  simp only [ENNReal.toReal_ofNat,Real.rpow_two,LinearIsometryEquiv.norm_map] at hn
  rw [hn]
  symm
  apply tsum_eq_sum
  intro h hh
  rw [finiteModeFockFactorization_eq_zero_of_cutoff b N u hu h hh,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]

/-- Finite Parseval after electron integration uses only the original
factorization and its genuine hard-number support. -/
theorem finiteModeElectronCoefficient_cutoff_norm_sq (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (N : ℕ) (Y : ElectronPhononSpace) (hY : (cutoff Sector N).compLpL 2 volume Y = Y) :
    (∑ h ∈ finiteModeHardOccupations d N,
      ‖(finiteModeElectronCoefficientCLM b h).compLpL 2 volume Y‖^2) = ‖Y‖^2 := by
  have hi (h : Fin d → ℕ) : Integrable (fun x =>
      ‖(finiteModeElectronCoefficientCLM b h).compLpL 2 volume Y x‖^2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp _).aestronglyMeasurable).mp (Lp.memLp _)
  have hc : ∀ᵐ x ∂volume, ∀ h : Fin d → ℕ,
      (finiteModeElectronCoefficientCLM b h).compLpL 2 volume Y x = finiteModeFockFactorization b (Y x) h :=
    ae_all_iff.mpr (fun h => (finiteModeElectronCoefficientCLM b h).coeFn_compLpL Y)
  have hs := (cutoff Sector N).coeFn_compLpL Y
  change (cutoff Sector N).compLpL 2 volume Y =ᵐ[volume] (fun x => cutoff Sector N (Y x)) at hs
  rw [hY] at hs
  simp_rw [l2_norm_sq (𝕜 := ℂ)]
  rw [← integral_finsetSum _ (fun h _ => hi h)]
  apply integral_congr_ae
  filter_upwards [hc,hs] with x hx hcut
  simp_rw [hx]
  exact finiteModeFockFactorization_cutoff_norm_sq b N (Y x) hcut.symm

/-- The inverse frame preserves each physical derivative's L² norm. -/
theorem inverseFrameLocalizedElectronGraph_component_norm
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L : ℝ)
    (G : ResidualElectronSobolevSpace BosonicFockSpace) (y : Spatial.EuclideanSpace3)
    (β : StrongCoupling.Analysis.Sobolev.MultiIndex 1) :
    ‖(inverseFrameLocalizedElectronGraph b L G y).val β‖ = ‖(localizedElectronSobolevGraph L G y).val β‖ :=
  electron_compLp_unitary_norm (secondQuantization b (oneBosonModulation y)).symm _

end Spatial.Analysis

end
end

section

/-! Exact physical mass and kinetic resolutions: finite Gaussian integration
and cutoff Parseval, followed by the original electron localization identity. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Topology
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*} {d : ℕ}

theorem finiteLocalizedCoherentGraphSection_physical_component_resolution
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α : ℝ) (hα : 0 < α) (N : ℕ)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hG : (cutoff Sector N).compLp (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
    (y : Spatial.EuclideanSpace3) (β : StrongCoupling.Analysis.Sobolev.MultiIndex 1) :
    Integrable (fun z : Fin d → ℂ => ‖(finiteLocalizedCoherentGraphSection b L α N G (y,z)).val β‖^2) ∧
      (α^2/Real.pi)^d * (∫ z : Fin d → ℂ,
        ‖(finiteLocalizedCoherentGraphSection b L α N G (y,z)).val β‖^2) =
        ‖(localizedElectronSobolevGraph L G y).val β‖^2 := by
  have hbase := finiteLocalizedCoherentGraphSection_component_resolution b L α hα N G y β
  have hzero : (cutoff Sector N).compLpL 2 volume
      ((inverseFrameLocalizedElectronGraph b L G y).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) =
      (inverseFrameLocalizedElectronGraph b L G y).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) := by
    rw [inverseFrameLocalizedElectronGraph_zero]
    exact inverseFrameLocalizedElectronState_cutoff b L N _ hG y
  have hβ := residualElectronSobolev_cutoff_components b N (inverseFrameLocalizedElectronGraph b L G y) hzero β
  refine ⟨hbase.1,hbase.2.trans ?_⟩
  change (∑ h ∈ finiteModeHardOccupations d N, ‖(finiteModeElectronCoefficientCLM b h).compLpL 2 volume
    ((inverseFrameLocalizedElectronGraph b L G y).val β)‖^2) = _
  rw [finiteModeElectronCoefficient_cutoff_norm_sq b N _ hβ,
    inverseFrameLocalizedElectronGraph_component_norm]

theorem unshiftedLocalizedCoherentSection_resolution
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α : ℝ) (hα : 0 < α) (N : ℕ)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hG : (cutoff Sector N).compLp (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
    (y : Spatial.EuclideanSpace3) :
    Integrable (fun z : Fin d → ℂ => ‖unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) y z‖^2) ∧
      (α^2/Real.pi)^d * (∫ z : Fin d → ℂ,
        ‖unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) y z‖^2) =
        ‖electronLocalization L y (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))‖^2 := by
  have h := finiteLocalizedCoherentGraphSection_physical_component_resolution b L α hα N G hG y (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)
  simpa only [finiteLocalizedCoherentGraphSection_zero_eq_original b L α N G hG y,
    localizedElectronSobolevGraph_zero] using h

theorem finiteLocalizedCoherentGraphSection_kinetic_resolution
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α : ℝ) (hα : 0 < α) (N : ℕ)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hG : (cutoff Sector N).compLp (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
    (y : Spatial.EuclideanSpace3) :
    Integrable (fun z : Fin d → ℂ => ∑ j : Fin 3,
      ‖(finiteLocalizedCoherentGraphSection b L α N G (y,z)).val (StrongCoupling.Analysis.Sobolev.firstIndex j)‖^2) ∧
      (α^2/Real.pi)^d * (∫ z : Fin d → ℂ, ∑ j : Fin 3,
        ‖(finiteLocalizedCoherentGraphSection b L α N G (y,z)).val (StrongCoupling.Analysis.Sobolev.firstIndex j)‖^2) =
        ∑ j : Fin 3, ‖(localizedElectronSobolevGraph L G y).val (StrongCoupling.Analysis.Sobolev.firstIndex j)‖^2 := by
  have h (j : Fin 3) := finiteLocalizedCoherentGraphSection_physical_component_resolution b L α hα N G hG y (StrongCoupling.Analysis.Sobolev.firstIndex j)
  refine ⟨integrable_finsetSum _ (fun j _ => (h j).1),?_⟩
  rw [integral_finsetSum _ (fun j _ => (h j).1),Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => (h j).2)

theorem continuous_unshiftedLocalizedCoherentSection_on_cutoff
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α : ℝ) (N : ℕ)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hG : (cutoff Sector N).compLp (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) :
    Continuous (fun p : Spatial.EuclideanSpace3 × (Fin d → ℂ) =>
      unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) p.1 p.2) := by
  have hc := (residualElectronComponentCLM (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)).continuous.comp
    (continuous_finiteLocalizedCoherentGraphSection b L α N G)
  exact hc.congr (fun p => by
    change (finiteLocalizedCoherentGraphSection b L α N G p).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) = _
    exact finiteLocalizedCoherentGraphSection_zero_eq_original b L α N G hG p.1 p.2)

/-- The original two-parameter coherent mass is genuinely integrable, and its
normalized integral is the original physical electron–phonon mass. -/
theorem unshiftedLocalizedCoherentSection_joint_mass_resolution
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α : ℝ) (hL : 0 < L) (hα : 0 < α) (N : ℕ)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hG : (cutoff Sector N).compLp (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) :
    Integrable (fun p : Spatial.EuclideanSpace3 × (Fin d → ℂ) =>
      ‖unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) p.1 p.2‖^2)
      ((volume : Measure Spatial.EuclideanSpace3).prod volume) ∧
      (α^2/Real.pi)^d * (∫ p : Spatial.EuclideanSpace3 × (Fin d → ℂ),
        ‖unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) p.1 p.2‖^2
          ∂((volume : Measure Spatial.EuclideanSpace3).prod volume)) = ‖G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2 := by
  let C : ℝ := (α^2/Real.pi)^d
  let f (p : Spatial.EuclideanSpace3 × (Fin d → ℂ)) : ℝ :=
    ‖unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) p.1 p.2‖^2
  have hC : 0 < C := by dsimp [C]; positivity
  have hg (y) := unshiftedLocalizedCoherentSection_resolution b L α hα N G hG y
  have hinner (y : Spatial.EuclideanSpace3) : (∫ z : Fin d → ℂ, f (y,z)) =
      C⁻¹ * ‖electronLocalization L y (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))‖^2 :=
    ((inv_mul_eq_iff_eq_mul₀ hC.ne').mpr (hg y).2.symm).symm
  have hnorm (y : Spatial.EuclideanSpace3) : (∫ z : Fin d → ℂ, ‖f (y,z)‖) =
      C⁻¹ * ‖electronLocalization L y (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))‖^2 := by
    simpa only [f,Real.norm_eq_abs,abs_pow,abs_norm] using hinner y
  have hmass := electronLocalization_mass_resolution L hL (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
  have hfc : Continuous f := (continuous_unshiftedLocalizedCoherentSection_on_cutoff b L α N G hG).norm.pow 2
  have hi : Integrable f ((volume : Measure Spatial.EuclideanSpace3).prod volume) := by
    apply (integrable_prod_iff hfc.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall (fun y => (hg y).1),?_⟩
    simp_rw [hnorm]
    exact hmass.1.const_mul _
  refine ⟨hi,?_⟩
  change C * (∫ p, f p ∂((volume : Measure Spatial.EuclideanSpace3).prod volume)) = _
  rw [integral_prod _ hi]
  simp_rw [hinner]
  rw [integral_const_mul,← mul_assoc,mul_inv_cancel₀ hC.ne',one_mul,hmass.2]

end Spatial.Analysis

end
end

section

/-! The coherent parameter law and its physical-field pushforward.
The parameter reference measure is exactly dy dν_α, with the original alpha factor. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Topology ENNReal
namespace Spatial.Analysis
open Spatial.Bosons
private local instance : MeasurableSpace Spatial.OnePhonon := borel _
private local instance : BorelSpace Spatial.OnePhonon := ⟨rfl⟩
variable {J : Type*} {d : ℕ}

def coherentParameterMeasure (m : ℕ) (α : ℝ) : Measure (Fin m → ℂ) :=
  ENNReal.ofReal ((α^2/Real.pi)^m) • volume

def localizedCoherentParameterLaw (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (L α : ℝ) (u : ElectronPhononSpace) : Measure (Spatial.EuclideanSpace3 × (Fin d → ℂ)) :=
  ((volume : Measure Spatial.EuclideanSpace3).prod (coherentParameterMeasure d α)).withDensity
    (fun p => ENNReal.ofReal (‖unshiftedLocalizedCoherentSection b L α u p.1 p.2‖^2))

theorem localizedCoherentParameterLaw_isProbability
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α : ℝ) (hL : 0 < L) (hα : 0 < α) (N : ℕ)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hG : (cutoff Sector N).compLp (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
    (hunit : ‖G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2 = 1) :
    IsProbabilityMeasure (localizedCoherentParameterLaw b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))) := by
  have hm := unshiftedLocalizedCoherentSection_joint_mass_resolution b L α hL hα N G hG
  constructor
  unfold localizedCoherentParameterLaw coherentParameterMeasure
  rw [withDensity_apply _ MeasurableSet.univ]
  simp only [Measure.restrict_univ]
  rw [Measure.prod_smul_right,lintegral_smul_measure,smul_eq_mul,
    ← ofReal_integral_eq_lintegral_ofReal hm.1 (Eventually.of_forall (fun _ => sq_nonneg _)),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (α^2/Real.pi)^d),hm.2,hunit,ENNReal.ofReal_one]

/-- Physical classical field: the original Fourier-side frame is transported
back through the fixed physical Fourier unitary. No alpha is hidden in f. -/
def coherentClassicalField (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (p : Spatial.EuclideanSpace3 × (Fin d → ℂ)) : Spatial.OnePhonon :=
  (physicalFourierUnitary (H := ℂ)).symm
    (∑ j : Fin d, p.2 j • oneBosonModulation p.1 (b (Sum.inl j)))

private theorem continuous_oneBosonModulation_orbit (f : OneBoson) :
    Continuous (fun y : Spatial.EuclideanSpace3 => oneBosonModulation y f) := by
  change Continuous (fun y : Spatial.EuclideanSpace3 => physicalFourierUnitary
    (StrongCoupling.Analysis.Sobolev.lpTranslation 2 y ((physicalFourierUnitary (H := ℂ)).symm f)))
  exact physicalFourierUnitary.continuous.comp (StrongCoupling.Analysis.Sobolev.continuous_lpTranslation_orbit 2 (by norm_num) _)

theorem continuous_coherentClassicalField (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) :
    Continuous (coherentClassicalField b) := by
  apply (physicalFourierUnitary (H := ℂ)).symm.continuous.comp
  exact continuous_finsetSum _ (fun j _ =>
    ((continuous_apply j).comp continuous_snd).smul
      ((continuous_oneBosonModulation_orbit (b (Sum.inl j))).comp continuous_fst))

theorem coherentClassicalField_norm_sq (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (y : Spatial.EuclideanSpace3) (z : Fin d → ℂ) :
    ‖coherentClassicalField b (y,z)‖^2 = ∑ j : Fin d, ‖z j‖^2 := by
  unfold coherentClassicalField
  rw [LinearIsometryEquiv.norm_map]
  have he : (∑ j : Fin d, z j • oneBosonModulation y (b (Sum.inl j))) =
      oneBosonModulation y (∑ j : Fin d, z j • b (Sum.inl j)) := by
    simp only [map_sum,map_smul]
  rw [he,LinearIsometryEquiv.norm_map]
  have hb := b.orthonormal.comp (fun j : Fin d => Sum.inl j) Sum.inl_injective
  exact hb.orthogonalFamily.norm_sum z Finset.univ

def localizedCoherentFieldLaw (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (L α : ℝ) (u : ElectronPhononSpace) : Measure Spatial.OnePhonon :=
  (localizedCoherentParameterLaw b L α u).map (coherentClassicalField b)

/-- The actual field pushforward is a Borel probability measure. -/
theorem localizedCoherentFieldLaw_isProbability
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α : ℝ) (hL : 0 < L) (hα : 0 < α) (N : ℕ)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hG : (cutoff Sector N).compLp (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
    (hunit : ‖G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2 = 1) :
    IsProbabilityMeasure (localizedCoherentFieldLaw b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))) := by
  let := localizedCoherentParameterLaw_isProbability b L α hL hα N G hG hunit
  exact (Measure.isProbabilityMeasure_map_iff (continuous_coherentClassicalField b).measurable.aemeasurable).mpr inferInstance

end Spatial.Analysis

end
end

section

/-! Exact expectations and integrability for the actual physical-field law.
These are direct applications of mathlib map/withDensity/measure-scaling APIs. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Topology ENNReal
namespace Spatial.Analysis
open Spatial.Bosons
private local instance : MeasurableSpace Spatial.OnePhonon := borel _
private local instance : BorelSpace Spatial.OnePhonon := ⟨rfl⟩
variable {J : Type*} {d : ℕ}

theorem localizedCoherentFieldLaw_integral
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α : ℝ) (N : ℕ)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hG : (cutoff Sector N).compLp (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
    (F : Spatial.OnePhonon → ℝ) (hF : Measurable F) :
    (∫ f : Spatial.OnePhonon, F f ∂localizedCoherentFieldLaw b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))) =
      (α^2/Real.pi)^d * (∫ p : Spatial.EuclideanSpace3 × (Fin d → ℂ),
        F (coherentClassicalField b p) *
          ‖unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) p.1 p.2‖^2
            ∂((volume : Measure Spatial.EuclideanSpace3).prod volume)) := by
  have hρ : Measurable (fun p : Spatial.EuclideanSpace3 × (Fin d → ℂ) =>
      ENNReal.ofReal (‖unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) p.1 p.2‖^2)) :=
    ((continuous_unshiftedLocalizedCoherentSection_on_cutoff b L α N G hG).norm.pow 2).measurable.ennreal_ofReal
  unfold localizedCoherentFieldLaw
  rw [integral_map (continuous_coherentClassicalField b).measurable.aemeasurable hF.aestronglyMeasurable]
  unfold localizedCoherentParameterLaw coherentParameterMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hρ
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]
  rw [Measure.prod_smul_right,integral_smul_measure]
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ (α^2/Real.pi)^d),smul_eq_mul]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall (fun _ => mul_comm _ _)

theorem localizedCoherentFieldLaw_integrable_iff
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α : ℝ) (hα : 0 < α) (N : ℕ)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hG : (cutoff Sector N).compLp (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
    (F : Spatial.OnePhonon → ℝ) (hF : Measurable F) :
    Integrable F (localizedCoherentFieldLaw b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))) ↔
      Integrable (fun p : Spatial.EuclideanSpace3 × (Fin d → ℂ) => F (coherentClassicalField b p) *
        ‖unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) p.1 p.2‖^2)
          ((volume : Measure Spatial.EuclideanSpace3).prod volume) := by
  have hρ : Measurable (fun p : Spatial.EuclideanSpace3 × (Fin d → ℂ) =>
      ENNReal.ofReal (‖unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) p.1 p.2‖^2)) :=
    ((continuous_unshiftedLocalizedCoherentSection_on_cutoff b L α N G hG).norm.pow 2).measurable.ennreal_ofReal
  unfold localizedCoherentFieldLaw
  rw [integrable_map_measure hF.aestronglyMeasurable
    (continuous_coherentClassicalField b).measurable.aemeasurable]
  unfold localizedCoherentParameterLaw coherentParameterMeasure
  rw [integrable_withDensity_iff_integrable_smul' hρ
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]
  rw [Measure.prod_smul_right,integrable_smul_measure
    (by positivity : ENNReal.ofReal ((α^2/Real.pi)^d) ≠ 0) ENNReal.ofReal_ne_top]
  simp only [Function.comp_def,mul_comm]

end Spatial.Analysis

end
end
