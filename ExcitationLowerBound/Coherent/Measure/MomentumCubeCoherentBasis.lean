import ExcitationLowerBound.Coherent.Measure.CoherentFieldEnergyStability
import ExcitationLowerBound.Coherent.Measure.CoherentLawExpectations
import ExcitationLowerBound.Coherent.Measure.PekarPhysicalResidualDensityField
import ExcitationLowerBound.Electron.Localization.ElectronLocalizationCoordinates
import ExcitationLowerBound.Electron.Localization.ElectronLocalizationProjectedField
import ExcitationLowerBound.Electron.Localization.MomentumCubePartition
import StrongCoupling.Analysis.Riesz.Polarization
import StrongCoupling.Analysis.Sobolev.Embedding
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Classical.Functional.Coercivity
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Fourier.RealMultiplierPhase

/-!
# Momentum Cube Coherent Basis
-/

section

/-! The original kinetic IMS supplies the outer integral of the actual localized
weak derivatives; Gaussian resolution then gives the joint coherent kinetic law. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Topology
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*} {d : ℕ}

/-- Identification with the already verified original momentum-domain IMS,
using uniqueness of physical weak derivatives at almost every center. -/
theorem localizedElectronSobolevGraph_kinetic_resolution
    (b : HilbertBasis J ℂ OneBoson) (L : ℝ) (hL : 0 < L) (u : FreeFormDomain)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hG : G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) = (u.val : ElectronPhononSpace)) :
    Integrable (fun y : Spatial.EuclideanSpace3 => ∑ j : Fin 3,
      ‖(localizedElectronSobolevGraph L G y).val (StrongCoupling.Analysis.Sobolev.firstIndex j)‖^2) volume ∧
      (∫ y : Spatial.EuclideanSpace3, ∑ j : Fin 3,
        ‖(localizedElectronSobolevGraph L G y).val (StrongCoupling.Analysis.Sobolev.firstIndex j)‖^2) =
        (∑ j : Fin 3, ‖momentumOperator (H := BosonicFockSpace) j
          ⟨u.val,(electronLocalization_form_momentum_domination j u).choose⟩‖^2) +
          (L⁻¹^2 * ∑ j : Fin 3, ∫ z, electronLocalizationProfileDerivative j z^2 ∂volume) * ‖u.val‖^2 := by
  obtain ⟨D,hD,hIMS⟩ := electronLocalization_form_center_kinetic_coordinates L hL u
  have he : ∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3), ∀ j : Fin 3,
      (localizedElectronSobolevGraph L G y).val (StrongCoupling.Analysis.Sobolev.firstIndex j) = D j y := by
    filter_upwards [hD] with y hy
    let H := residualElectronSobolevOfMomentum (electronLocalization L y u.val) (fun j => D j y) hy
    have hH : localizedElectronSobolevGraph L G y = H := by
      apply residualElectronSobolev_zeroth_injective (occupationFockHilbertBasis b)
      change (localizedElectronSobolevGraph L G y).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) = H.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)
      rw [localizedElectronSobolevGraph_zero,hG]
      exact (residualElectronFirstCoordinates_zero _ _).symm
    intro j
    exact (congrArg (fun K : ResidualElectronSobolevSpace BosonicFockSpace => K.val (StrongCoupling.Analysis.Sobolev.firstIndex j)) hH).trans
      (residualElectronFirstCoordinates_first _ _ j)
  have hi (j : Fin 3) : Integrable (fun y : Spatial.EuclideanSpace3 => ‖D j y‖^2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp (D j)).aestronglyMeasurable).mp (Lp.memLp (D j))
  have hsum : (fun y : Spatial.EuclideanSpace3 => ∑ j : Fin 3,
      ‖(localizedElectronSobolevGraph L G y).val (StrongCoupling.Analysis.Sobolev.firstIndex j)‖^2) =ᵐ[volume]
      (fun y => ∑ j : Fin 3, ‖D j y‖^2) := by
    filter_upwards [he] with y hy
    simp_rw [hy]
  refine ⟨(integrable_finsetSum _ (fun j _ => hi j)).congr (Filter.EventuallyEq.symm hsum),?_⟩
  rw [integral_congr_ae hsum,integral_finsetSum _ (fun j _ => hi j)]
  simp_rw [← l2_norm_sq (𝕜 := ℂ)]
  exact hIMS

/-- Exact joint coherent kinetic resolution on the original cutoff form states.
The outer derivative integral is finite by the original IMS, not an added premise. -/
theorem finiteLocalizedCoherentGraphSection_joint_kinetic_resolution
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α : ℝ) (hL : 0 < L) (hα : 0 < α) (N : ℕ)
    (u : FreeFormDomain) (hcut : (cutoff Sector N).compLp (u.val : ElectronPhononSpace) = u.val)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hG : G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) = (u.val : ElectronPhononSpace)) :
    Integrable (fun p : Spatial.EuclideanSpace3 × (Fin d → ℂ) => ∑ j : Fin 3,
      ‖(finiteLocalizedCoherentGraphSection b L α N G p).val (StrongCoupling.Analysis.Sobolev.firstIndex j)‖^2)
        ((volume : Measure Spatial.EuclideanSpace3).prod volume) ∧
      (α^2/Real.pi)^d * (∫ p : Spatial.EuclideanSpace3 × (Fin d → ℂ), ∑ j : Fin 3,
        ‖(finiteLocalizedCoherentGraphSection b L α N G p).val (StrongCoupling.Analysis.Sobolev.firstIndex j)‖^2
          ∂((volume : Measure Spatial.EuclideanSpace3).prod volume)) =
        ∫ y : Spatial.EuclideanSpace3, ∑ j : Fin 3,
          ‖(localizedElectronSobolevGraph L G y).val (StrongCoupling.Analysis.Sobolev.firstIndex j)‖^2 := by
  let C : ℝ := (α^2/Real.pi)^d
  let f (p : Spatial.EuclideanSpace3 × (Fin d → ℂ)) : ℝ := ∑ j : Fin 3,
    ‖(finiteLocalizedCoherentGraphSection b L α N G p).val (StrongCoupling.Analysis.Sobolev.firstIndex j)‖^2
  have hC : 0 < C := by dsimp [C]; positivity
  have hGcut : (cutoff Sector N).compLp (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) := by
    rw [hG]
    exact hcut
  have hk (y) := finiteLocalizedCoherentGraphSection_kinetic_resolution b L α hα N G hGcut y
  have hinner (y : Spatial.EuclideanSpace3) : (∫ z : Fin d → ℂ, f (y,z)) = C⁻¹ *
      ∑ j : Fin 3, ‖(localizedElectronSobolevGraph L G y).val (StrongCoupling.Analysis.Sobolev.firstIndex j)‖^2 :=
    ((inv_mul_eq_iff_eq_mul₀ hC.ne').mpr (hk y).2.symm).symm
  have hnorm (y : Spatial.EuclideanSpace3) : (∫ z : Fin d → ℂ, ‖f (y,z)‖) = C⁻¹ *
      ∑ j : Fin 3, ‖(localizedElectronSobolevGraph L G y).val (StrongCoupling.Analysis.Sobolev.firstIndex j)‖^2 := by
    have hn (z : Fin d → ℂ) : ‖f (y,z)‖ = f (y,z) := Real.norm_of_nonneg
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    simp_rw [hn]
    exact hinner y
  have houter := localizedElectronSobolevGraph_kinetic_resolution b L hL u G hG
  have hfc : Continuous f := by
    exact continuous_finsetSum _ (fun j _ =>
      ((residualElectronComponentCLM (StrongCoupling.Analysis.Sobolev.firstIndex j)).continuous.comp
        (continuous_finiteLocalizedCoherentGraphSection b L α N G)).norm.pow 2)
  have hi : Integrable f ((volume : Measure Spatial.EuclideanSpace3).prod volume) := by
    apply (integrable_prod_iff hfc.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall (fun y => (hk y).1),?_⟩
    simp_rw [hnorm]
    exact houter.1.const_mul _
  refine ⟨hi,?_⟩
  change C * (∫ p, f p ∂((volume : Measure Spatial.EuclideanSpace3).prod volume)) = _
  rw [integral_prod _ hi]
  simp_rw [hinner]
  rw [integral_const_mul,← mul_assoc,mul_inv_cancel₀ hC.ne',one_mul]

end Spatial.Analysis

end
end

section

/-! The actual coherent potential pairing: continuity, absolute integrability,
and the physical pointwise variational inequality before parameter integration. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Topology
namespace Spatial.Analysis
open Spatial.Bosons
variable {I R : Type*} [Countable I] [NormedAddCommGroup R]
  [InnerProductSpace ℂ R] [CompleteSpace R]

theorem pekarPhysicalResidualDensityField_variational (e : HilbertBasis I ℂ R)
    (G : ResidualElectronSobolevSpace R) (η : Spatial.OnePhonon) :
    sInf ((fun v : StrongCoupling.Analysis.Sobolev.WeakSpace 1 => StrongCoupling.Pekar.jointEnergy v η) '' pekarNormalizedSet) *
        ‖G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2 ≤
      (∑ j : Fin 3, ‖G.val (StrongCoupling.Analysis.Sobolev.firstIndex j)‖^2) -
        2*(⟪η,pekarPhysicalResidualDensityField e G⟫_ℂ).re +
        ‖η‖^2*‖G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2 ∧
    2*‖⟪η,pekarPhysicalResidualDensityField e G⟫_ℂ‖ ≤
      ‖η‖^2*‖G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2 + StrongCoupling.Pekar.coercivityConstant/2 *
        (‖G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2+∑ j : Fin 3, ‖G.val (StrongCoupling.Analysis.Sobolev.firstIndex j)‖^2) := by
  obtain ⟨h1,h3,hfield⟩ := pekarPhysicalResidualDensityField_eq_riesz e G
  obtain ⟨k1,k3,hvar,hbound⟩ := pekarVector_variational_inequalities e (fun β => G.val β)
    ((mem_residualElectronSobolevGraph G.val).mp G.property) η
  have he : StrongCoupling.Analysis.Riesz.densityValue (residualElectronDensity (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))) k1 k3 =
      pekarPhysicalResidualDensityField e G := hfield.symm
  rw [he] at hvar hbound
  exact ⟨hvar,hbound⟩

variable {J : Type*} {d : ℕ}

def coherentPotentialPairing (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (e : HilbertBasis I ℂ (complementOccupationFock b)) (L α : ℝ) (N : ℕ)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (p : Spatial.EuclideanSpace3 × (Fin d → ℂ)) : ℝ :=
  -2*(⟪coherentClassicalField b p,
    pekarPhysicalResidualDensityField e (finiteLocalizedCoherentGraphSection b L α N G p)⟫_ℂ).re

theorem continuous_coherentPotentialPairing (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (e : HilbertBasis I ℂ (complementOccupationFock b)) (L α : ℝ) (N : ℕ)
    (G : ResidualElectronSobolevSpace BosonicFockSpace) :
    Continuous (coherentPotentialPairing b e L α N G) :=
  continuous_const.mul (Complex.continuous_re.comp
    ((continuous_coherentClassicalField b).inner
      ((continuous_pekarPhysicalResidualDensityField e).comp
        (continuous_finiteLocalizedCoherentGraphSection b L α N G))))

theorem coherentPotentialPairing_norm_le (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (e : HilbertBasis I ℂ (complementOccupationFock b)) (L α : ℝ) (N : ℕ)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (p : Spatial.EuclideanSpace3 × (Fin d → ℂ)) :
    ‖coherentPotentialPairing b e L α N G p‖ ≤
      ‖coherentClassicalField b p‖^2 * ‖(finiteLocalizedCoherentGraphSection b L α N G p).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2 +
      StrongCoupling.Pekar.coercivityConstant/2 *
        (‖(finiteLocalizedCoherentGraphSection b L α N G p).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2 +
          ∑ j : Fin 3, ‖(finiteLocalizedCoherentGraphSection b L α N G p).val (StrongCoupling.Analysis.Sobolev.firstIndex j)‖^2) := by
  have h := (pekarPhysicalResidualDensityField_variational e
    (finiteLocalizedCoherentGraphSection b L α N G p) (coherentClassicalField b p)).2
  unfold coherentPotentialPairing
  rw [norm_mul,Real.norm_eq_abs]
  norm_num only [norm_neg,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num : (0:ℝ) ≤ 2)).trans h

theorem coherentPotentialPairing_integrable (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (e : HilbertBasis I ℂ (complementOccupationFock b)) (L α : ℝ) (hL : 0 < L) (hα : 0 < α) (N : ℕ)
    (u : FreeFormDomain) (hcut : (cutoff Sector N).compLp (u.val : ElectronPhononSpace) = u.val)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hG : G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) = (u.val : ElectronPhononSpace)) :
    Integrable (coherentPotentialPairing b e L α N G)
      ((volume : Measure Spatial.EuclideanSpace3).prod volume) := by
  have hGcut : (cutoff Sector N).compLp (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) := by
    rw [hG]
    exact hcut
  have hm := (unshiftedLocalizedCoherentSection_joint_mass_resolution b L α hL hα N G hGcut).1
  have hf := (unshiftedLocalizedCoherentSection_joint_field_moment b L α hL hα N G hGcut).1
  have hk := (finiteLocalizedCoherentGraphSection_joint_kinetic_resolution b L α hL hα N u hcut G hG).1
  have hb := hf.add ((hm.add hk).const_mul (StrongCoupling.Pekar.coercivityConstant/2))
  apply hb.mono' (continuous_coherentPotentialPairing b e L α N G).aestronglyMeasurable
  exact Eventually.of_forall (fun p => by
    have h := coherentPotentialPairing_norm_le b e L α N G p
    rw [finiteLocalizedCoherentGraphSection_zero_eq_original b L α N G hGcut p.1 p.2] at h
    exact h)

/-- Apply the scalar variational infimum to each actual residual H¹ section,
before any parameter integration. -/
theorem unshiftedLocalizedCoherentSection_pointwise_variational
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (e : HilbertBasis I ℂ (complementOccupationFock b)) (L α : ℝ) (N : ℕ)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hG : (cutoff Sector N).compLp (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
    (p : Spatial.EuclideanSpace3 × (Fin d → ℂ)) :
    sInf ((fun v : StrongCoupling.Analysis.Sobolev.WeakSpace 1 => StrongCoupling.Pekar.jointEnergy v (coherentClassicalField b p)) '' pekarNormalizedSet) *
        ‖unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) p.1 p.2‖^2 ≤
      (∑ j : Fin 3, ‖(finiteLocalizedCoherentGraphSection b L α N G p).val (StrongCoupling.Analysis.Sobolev.firstIndex j)‖^2) +
        coherentPotentialPairing b e L α N G p + ‖coherentClassicalField b p‖^2 *
          ‖unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) p.1 p.2‖^2 := by
  have h := (pekarPhysicalResidualDensityField_variational e
    (finiteLocalizedCoherentGraphSection b L α N G p) (coherentClassicalField b p)).1
  rw [finiteLocalizedCoherentGraphSection_zero_eq_original b L α N G hG p.1 p.2] at h
  unfold coherentPotentialPairing
  linarith

/-- Integration is justified by the proved absolute integrability of all
three energy terms and the actual scalar-infimum term. -/
theorem unshiftedLocalizedCoherentSection_integrated_variational
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (e : HilbertBasis I ℂ (complementOccupationFock b)) (L α : ℝ) (hL : 0 < L) (hα : 0 < α) (N : ℕ)
    (u : FreeFormDomain) (hcut : (cutoff Sector N).compLp (u.val : ElectronPhononSpace) = u.val)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hG : G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) = (u.val : ElectronPhononSpace)) :
    (∫ p : Spatial.EuclideanSpace3 × (Fin d → ℂ),
      sInf ((fun v : StrongCoupling.Analysis.Sobolev.WeakSpace 1 => StrongCoupling.Pekar.jointEnergy v (coherentClassicalField b p)) '' pekarNormalizedSet) *
        ‖unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) p.1 p.2‖^2
          ∂((volume : Measure Spatial.EuclideanSpace3).prod volume)) ≤
    (∫ p : Spatial.EuclideanSpace3 × (Fin d → ℂ), ∑ j : Fin 3,
      ‖(finiteLocalizedCoherentGraphSection b L α N G p).val (StrongCoupling.Analysis.Sobolev.firstIndex j)‖^2
        ∂((volume : Measure Spatial.EuclideanSpace3).prod volume)) +
    (∫ p : Spatial.EuclideanSpace3 × (Fin d → ℂ), coherentPotentialPairing b e L α N G p
        ∂((volume : Measure Spatial.EuclideanSpace3).prod volume)) +
    (∫ p : Spatial.EuclideanSpace3 × (Fin d → ℂ), ‖coherentClassicalField b p‖^2 *
      ‖unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) p.1 p.2‖^2
        ∂((volume : Measure Spatial.EuclideanSpace3).prod volume)) := by
  have hGcut : (cutoff Sector N).compLp (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) := by
    rw [hG]
    exact hcut
  have he := unshiftedLocalizedCoherentSection_pekarEnergy_integrable b L α hL hα N G hGcut
  have hk := (finiteLocalizedCoherentGraphSection_joint_kinetic_resolution b L α hL hα N u hcut G hG).1
  have hp := coherentPotentialPairing_integrable b e L α hL hα N u hcut G hG
  have hf := (unshiftedLocalizedCoherentSection_joint_field_moment b L α hL hα N G hGcut).1
  have h := integral_mono he ((hk.add hp).add hf)
    (fun p => unshiftedLocalizedCoherentSection_pointwise_variational b e L α N G hGcut p)
  apply h.trans_eq
  exact (integral_add (hk.add hp) hf).trans
    (congrArg (fun r : ℝ => r + ∫ p : Spatial.EuclideanSpace3 × (Fin d → ℂ),
      ‖coherentClassicalField b p‖^2 *
        ‖unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) p.1 p.2‖^2
          ∂((volume : Measure Spatial.EuclideanSpace3).prod volume)) (integral_add hk hp))

end Spatial.Analysis

end
end

section

/-! The actual retained cube modes placed in the finite-left index convention
used by the verified coherent Fock splitting. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Topology
namespace Spatial.Analysis
open Spatial.Bosons

/-- Only the finite-family extension needed for the physical cube modes. -/
private theorem finiteModes_extend_physicalBasis {d : ℕ} (v : Fin d → OneBoson)
    (hv : Orthonormal ℂ v) :
    ∃ (J : Type) (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson), ∀ j, b (Sum.inl j) = v j := by
  classical
  let S : Set OneBoson := Set.range v
  let e : Fin d ≃ S := Equiv.ofInjective v hv.linearIndependent.injective
  have he (x : S) : v (e.symm x) = x.val := by
    exact congrArg Subtype.val (e.apply_symm_apply x)
  have hS : Orthonormal ℂ ((↑) : S → OneBoson) := by
    simpa only [Function.comp_def,he] using hv.comp e.symm e.symm.injective
  obtain ⟨w,b,hSw,hb⟩ := hS.exists_hilbertBasis_extension
  let f (j : Fin d) : w := ⟨v j,hSw ⟨j,rfl⟩⟩
  have hf : Function.Injective f := by
    intro i j h
    exact hv.linearIndependent.injective (congrArg Subtype.val h)
  let T : Set w := Set.range f
  let eL : Fin d ≃ T := Equiv.ofInjective f hf
  let J := (Tᶜ : Set w)
  let q : (Fin d ⊕ J) ≃ w :=
    (eL.sumCongr (Equiv.refl J)).trans (Equiv.Set.sumCompl T)
  have hspan : ⊤ ≤ (Submodule.span ℂ (Set.range (fun i : Fin d ⊕ J => b (q i)))).topologicalClosure := by
    have hr : Set.range (fun i : Fin d ⊕ J => b (q i)) = Set.range b := by
      ext x
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨q i,rfl⟩
      · rintro ⟨i,rfl⟩
        obtain ⟨j,rfl⟩ := q.surjective i
        exact ⟨j,rfl⟩
    rw [hr]
    exact le_of_eq b.dense_span.symm
  let B := HilbertBasis.mk (b.orthonormal.comp q q.injective) hspan
  refine ⟨J,B,fun j => ?_⟩
  have hB : (B : (Fin d ⊕ J) → OneBoson) = fun i => b (q i) := HilbertBasis.coe_mk _ _
  rw [hB,hb]
  rfl

/-- Place a finite orthonormal family in the existing finite-left Fock convention. -/
theorem exists_finiteLeft_physicalBasis {d : ℕ} (v : Fin d → OneBoson)
    (hv : Orthonormal ℂ v) :
    ∃ (J : Type) (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson), ∀ j, b (Sum.inl j) = v j :=
  finiteModes_extend_physicalBasis v hv

abbrev momentumCubeModeCount (Λ h : ℝ) (hΛ : 0 < Λ) : ℕ := Fintype.card ↥(momentumCubeActive Λ h hΛ)

def momentumCubeFiniteModes (Λ h : ℝ) (hΛ : 0 < Λ) :
    Fin (momentumCubeModeCount Λ h hΛ) → OneBoson :=
  fun j => momentumCubePhasedWeight Λ h hΛ 0
    (((Fintype.equivFin ↥(momentumCubeActive Λ h hΛ)).symm j).val)

theorem momentumCubeFiniteModes_orthonormal (Λ h : ℝ) (hΛ : 0 < Λ) (hh : 0 < h) :
    Orthonormal ℂ (momentumCubeFiniteModes Λ h hΛ) :=
  (momentumCubePhasedWeight_orthonormal Λ h hΛ hh 0).comp
    (Fintype.equivFin ↥(momentumCubeActive Λ h hΛ)).symm
    (Fintype.equivFin ↥(momentumCubeActive Λ h hΛ)).symm.injective

theorem exists_momentumCubeCoherentBasis (Λ h : ℝ) (hΛ : 0 < Λ) (hh : 0 < h) :
    ∃ (J : Type) (b : HilbertBasis (Fin (momentumCubeModeCount Λ h hΛ) ⊕ J) ℂ OneBoson),
      ∀ j, b (Sum.inl j) = momentumCubeFiniteModes Λ h hΛ j :=
  finiteModes_extend_physicalBasis _ (momentumCubeFiniteModes_orthonormal Λ h hΛ hh)

theorem momentumCubeModeCount_le (Λ h : ℝ) (hΛ : 0 < Λ) (hh : 0 < h) :
    (momentumCubeModeCount Λ h hΛ : ℝ) ≤ (2*Λ/h+3)^3 := by
  simpa only [momentumCubeModeCount,Fintype.card_coe] using momentumCubeActive_card_le Λ h hΛ hh

/-- The abstract coherent moving modes are the literal retained cube modes. -/
theorem momentumCubeFiniteModes_modulation (Λ h : ℝ) (hΛ : 0 < Λ)
    (y : Spatial.EuclideanSpace3) (j : Fin (momentumCubeModeCount Λ h hΛ)) :
    oneBosonModulation y (momentumCubeFiniteModes Λ h hΛ j) = momentumCubePhasedWeight Λ h hΛ y
      (((Fintype.equivFin ↥(momentumCubeActive Λ h hΛ)).symm j).val) := by
  unfold momentumCubeFiniteModes momentumCubePhasedWeight
  rw [oneBosonModulation_apply]
  apply congrArg (modulation y)
  apply MeasureTheory.Lp.ext
  filter_upwards [modulation_ae 0 (momentumCubeUnitWeight Λ h hΛ
    (((Fintype.equivFin ↥(momentumCubeActive Λ h hΛ)).symm j).val))] with x hx
  simpa [physicalPhase] using hx

/-- Exact equality of the projection range with the selected coherent modes. -/
theorem momentumCubeSpan_eq_coherentModes {J : Type*}
    (Λ h : ℝ) (hΛ : 0 < Λ)
    (b : HilbertBasis (Fin (momentumCubeModeCount Λ h hΛ) ⊕ J) ℂ OneBoson)
    (hb : ∀ j, b (Sum.inl j) = momentumCubeFiniteModes Λ h hΛ j)
    (y : Spatial.EuclideanSpace3) :
    momentumCubeSpan Λ h hΛ y = Submodule.span ℂ
      (Set.range (fun j : Fin (momentumCubeModeCount Λ h hΛ) => oneBosonModulation y (b (Sum.inl j)))) := by
  unfold momentumCubeSpan
  congr 1
  ext f
  constructor
  · rintro ⟨a,rfl⟩
    refine ⟨(Fintype.equivFin ↥(momentumCubeActive Λ h hΛ)) a,?_⟩
    dsimp only
    rw [hb,momentumCubeFiniteModes_modulation,Equiv.symm_apply_apply]
  · rintro ⟨j,rfl⟩
    refine ⟨(Fintype.equivFin ↥(momentumCubeActive Λ h hΛ)).symm j,?_⟩
    dsimp only
    rw [hb,momentumCubeFiniteModes_modulation]

/-- The actual retained orthogonal projection, as the finite sum used in
annihilation and coherent first-moment calculations. -/
theorem momentumCubeProjection_eq_coherent_sum {J : Type*}
    (Λ h : ℝ) (hΛ : 0 < Λ)
    (b : HilbertBasis (Fin (momentumCubeModeCount Λ h hΛ) ⊕ J) ℂ OneBoson)
    (hb : ∀ j, b (Sum.inl j) = momentumCubeFiniteModes Λ h hΛ j)
    (y : Spatial.EuclideanSpace3) (u : OneBoson) :
    momentumCubeProjection Λ h hΛ y u = ∑ j : Fin (momentumCubeModeCount Λ h hΛ),
      ⟪oneBosonModulation y (b (Sum.inl j)),u⟫_ℂ • oneBosonModulation y (b (Sum.inl j)) := by
  classical
  let v (j : Fin (momentumCubeModeCount Λ h hΛ)) := oneBosonModulation y (b (Sum.inl j))
  have hv : Orthonormal ℂ v := ((b.orthonormal.comp (fun j : Fin (momentumCubeModeCount Λ h hΛ) => Sum.inl j)
    Sum.inl_injective).comp_linearIsometryEquiv (oneBosonModulation y))
  have hi := orthonormal_iff_ite.mp hv
  have hspan := momentumCubeSpan_eq_coherentModes Λ h hΛ b hb y
  change (momentumCubeSpan Λ h hΛ y).starProjection u = ∑ j, ⟪v j,u⟫_ℂ • v j
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [hspan]
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩))
  · intro w hw
    have hzero (j : Fin (momentumCubeModeCount Λ h hΛ)) :
        ⟪u-∑ i, ⟪v i,u⟫_ℂ • v i,v j⟫_ℂ = 0 := by
      rw [inner_sub_left,sum_inner]
      simp [inner_smul_left,hi]
    have hker : Submodule.span ℂ (Set.range v) ≤
        (innerSL ℂ (u-∑ i, ⟪v i,u⟫_ℂ • v i)).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact hzero j
    rw [hspan] at hw
    exact hker hw

/-- Literal bounded coefficient of the projected packet in a selected mode.
The conjugation is the original annihilator's conjugate-linearity convention. -/
def coherentCubeModeCoefficient {d : ℕ} {J : Type*}
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (Λ h : ℝ) (hΛ : 0 < Λ)
    (y : Spatial.EuclideanSpace3) (j : Fin d) (x : Spatial.EuclideanSpace3) : ℂ :=
  starRingEnd ℂ (⟪oneBosonModulation y (b (Sum.inl j)),momentumCubeFourierProjectedPacket Λ h hΛ y x⟫_ℂ)

theorem continuous_coherentCubeModeCoefficient {d : ℕ} {J : Type*}
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (Λ h : ℝ) (hΛ : 0 < Λ)
    (y : Spatial.EuclideanSpace3) (j : Fin d) :
    Continuous (coherentCubeModeCoefficient b Λ h hΛ y j) := by
  have hi : Continuous (fun x : Spatial.EuclideanSpace3 =>
      ⟪oneBosonModulation y (b (Sum.inl j)),momentumCubeFourierProjectedPacket Λ h hΛ y x⟫_ℂ) :=
    Continuous.inner (𝕜 := ℂ) continuous_const (momentumCubeFourierProjectedPacket_continuous Λ h hΛ y)
  exact Complex.continuous_conj.comp hi

theorem coherentCubeModeCoefficient_norm_le {d : ℕ} {J : Type*}
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (Λ h : ℝ) (hΛ : 0 < Λ)
    (y : Spatial.EuclideanSpace3) (j : Fin d) (x : Spatial.EuclideanSpace3) :
    ‖coherentCubeModeCoefficient b Λ h hΛ y j x‖ ≤ ‖SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ‖ := by
  unfold coherentCubeModeCoefficient
  rw [RCLike.norm_conj]
  have hi := norm_inner_le_norm (𝕜 := ℂ) (oneBosonModulation y (b (Sum.inl j)))
    (momentumCubeFourierProjectedPacket Λ h hΛ y x)
  rw [LinearIsometryEquiv.norm_map,b.orthonormal.norm_eq_one,one_mul] at hi
  exact hi.trans (momentumCubeFourierProjectedPacket_norm_le Λ h hΛ y x)

/-- Existing scalar multiplication on the actual residual electron L² space. -/
def coherentCubeModeMultiplier {d : ℕ} {J : Type*}
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (Λ h : ℝ) (hΛ : 0 < Λ)
    (y : Spatial.EuclideanSpace3) (j : Fin d) :
    Lp (complementOccupationFock b) 2 (volume : Measure Spatial.EuclideanSpace3) →L[ℂ]
      Lp (complementOccupationFock b) 2 (volume : Measure Spatial.EuclideanSpace3) :=
  boundedMultiplier (coherentCubeModeCoefficient b Λ h hΛ y j)
    (continuous_coherentCubeModeCoefficient b Λ h hΛ y j).measurable
    (Eventually.of_forall (coherentCubeModeCoefficient_norm_le b Λ h hΛ y j))

end Spatial.Analysis

end
end
