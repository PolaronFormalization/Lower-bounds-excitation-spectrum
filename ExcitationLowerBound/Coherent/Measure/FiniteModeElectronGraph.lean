import ExcitationLowerBound.Coherent.Measure.PekarResidualReconstruction
import ExcitationLowerBound.Coherent.Measure.PekarResidualWeakGraph
import StrongCoupling.Analysis.Riesz.Duality
import StrongCoupling.Analysis.Riesz.Interpolation
import StrongCoupling.Analysis.Riesz.Polarization
import StrongCoupling.Analysis.Sobolev.Embedding
import StrongCoupling.Analysis.Sobolev.FirstOrder
import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Classical.Functional.Coercivity
import StrongCoupling.Classical.Functional.Continuity
import StrongCoupling.Spatial.Coherent.CoherentResolution
import StrongCoupling.Spatial.Coherent.FiniteModeHardSupport

/-!
# Finite Mode Electron Graph
-/

section

/-! The exact residual density-map continuity estimate, by scalar estimates
and discrete Cauchy–Schwarz, retaining the L² difference norm. -/
noncomputable section
open MeasureTheory
open scoped BigOperators Topology ENNReal
namespace Spatial.Analysis
variable {I : Type*}

def pekarResidualMassCoordinates (u : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) :
    lp (fun _ : I => ℝ) 2 :=
  ⟨fun j => ‖(u j).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖, by
    apply (memℓp_gen_iff (show 0 < (2 : ℝ≥0∞).toReal by norm_num)).mpr
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _)] using pekarResidualMass_summable u⟩

theorem pekarResidualMassCoordinates_norm_sq
    (u : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) :
    ‖pekarResidualMassCoordinates u‖^2 = pekarResidualMassSq u := by
  have h := lp.norm_rpow_eq_tsum (show 0 < (2 : ℝ≥0∞).toReal by norm_num)
    (pekarResidualMassCoordinates u)
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,pekarResidualMassCoordinates,
    Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),pekarResidualMassSq] using h

theorem pekarResidualDensityField_sub_norm_le
    (u v : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) :
    ‖pekarResidualDensityField u - pekarResidualDensityField v‖ ≤
      StrongCoupling.Pekar.densityMapConstant * (‖u‖ + ‖v‖) * ‖pekarResidualMassCoordinates (u-v)‖ := by
  let a : lp (fun _ : I => ℝ) 2 := lp.toNorm u + lp.toNorm v
  let b := pekarResidualMassCoordinates (u-v)
  have hp : ((2 : ℝ≥0∞).toReal).HolderConjugate (2 : ℝ≥0∞).toReal := by
    norm_num
    exact ⟨by norm_num, by norm_num, by norm_num⟩
  have ha (j : I) : ‖a j‖ = ‖u j‖+‖v j‖ := by
    change ‖‖u j‖+‖v j‖‖ = _
    rw [Real.norm_eq_abs,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hb (j : I) : ‖b j‖ = ‖(u j).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) -
      (v j).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖ := by
    change ‖‖((u-v) j).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖‖ = _
    rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    rfl
  have hs := (pekarResidualDensityField_summable_norm u).of_norm.sub
    (pekarResidualDensityField_summable_norm v).of_norm
  have hmajor := ((lp.summable_mul hp a b).mul_left StrongCoupling.Pekar.densityMapConstant)
  have hle (j : I) : ‖StrongCoupling.Pekar.optimalField (u j)-StrongCoupling.Pekar.optimalField (v j)‖ ≤
      StrongCoupling.Pekar.densityMapConstant*(‖a j‖*‖b j‖) := by
    rw [ha,hb,← mul_assoc]
    exact StrongCoupling.Pekar.norm_optimalField_sub_le_l2 (u j) (v j)
  have hnorm : Summable (fun j => ‖StrongCoupling.Pekar.optimalField (u j)-StrongCoupling.Pekar.optimalField (v j)‖) :=
    hmajor.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  calc
    _ = ‖∑' j, (StrongCoupling.Pekar.optimalField (u j)-StrongCoupling.Pekar.optimalField (v j))‖ := by
      unfold pekarResidualDensityField
      rw [((pekarResidualDensityField_summable_norm u).of_norm).tsum_sub
        (pekarResidualDensityField_summable_norm v).of_norm]
    _ ≤ ∑' j, ‖StrongCoupling.Pekar.optimalField (u j)-StrongCoupling.Pekar.optimalField (v j)‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' j, StrongCoupling.Pekar.densityMapConstant*(‖a j‖*‖b j‖) := hnorm.tsum_le_tsum hle hmajor
    _ = StrongCoupling.Pekar.densityMapConstant*(∑' j, ‖a j‖*‖b j‖) := tsum_mul_left
    _ ≤ StrongCoupling.Pekar.densityMapConstant*(‖a‖*‖b‖) :=
      mul_le_mul_of_nonneg_left (lp.tsum_mul_le_mul_norm' hp a b) StrongCoupling.Pekar.densityMapConstant_pos.le
    _ ≤ StrongCoupling.Pekar.densityMapConstant*((‖u‖+‖v‖)*‖b‖) := by
      apply mul_le_mul_of_nonneg_left _ StrongCoupling.Pekar.densityMapConstant_pos.le
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg b)
      simpa only [a,lp.norm_toNorm] using norm_add_le (lp.toNorm u) (lp.toNorm v)
    _ = _ := by ring

end Spatial.Analysis

end
end

section

/-! The vector-valued electron inequalities on the actual distributional H¹
graph, with the physical Bochner L² mass and all three derivative norms. -/
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace Topology ENNReal
namespace Spatial.Analysis
variable {I R : Type*} [Countable I] [NormedAddCommGroup R]
  [InnerProductSpace ℂ R] [CompleteSpace R]

def residualElectronDensity (U : Lp R 2 (volume : Measure Spatial.EuclideanSpace3))
    (x : Spatial.EuclideanSpace3) : ℝ := ‖U x‖^2

/-- The source vector inequalities for every physical weak H¹ graph, with
no preassigned scalar coordinate decomposition as an additional premise. -/
theorem pekarVector_variational_inequalities (b : HilbertBasis I ℂ R)
    (G : StrongCoupling.Analysis.Sobolev.MultiIndex 1 → Lp R 2 (volume : Measure Spatial.EuclideanSpace3))
    (hG : ResidualElectronWeakGraph G) (η : Spatial.OnePhonon) :
    ∃ h1 : MemLp (residualElectronDensity (G (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))) 1 volume,
    ∃ h3 : MemLp (residualElectronDensity (G (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))) 3 volume,
      sInf ((fun v : StrongCoupling.Analysis.Sobolev.WeakSpace 1 => StrongCoupling.Pekar.jointEnergy v η) '' pekarNormalizedSet) *
          ‖G (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2 ≤
        (∑ k : Fin 3, ‖G (StrongCoupling.Analysis.Sobolev.firstIndex k)‖^2) -
          2*(⟪η,StrongCoupling.Analysis.Riesz.densityValue (residualElectronDensity (G (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))) h1 h3⟫_ℂ).re +
          ‖η‖^2*‖G (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2 ∧
      2*‖⟪η,StrongCoupling.Analysis.Riesz.densityValue (residualElectronDensity (G (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))) h1 h3⟫_ℂ‖ ≤
        ‖η‖^2*‖G (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2 + StrongCoupling.Pekar.coercivityConstant/2 *
          (‖G (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2 + ∑ k : Fin 3, ‖G (StrongCoupling.Analysis.Sobolev.firstIndex k)‖^2) := by
  obtain ⟨u,hu⟩ := (residualElectronWeakGraph_iff_coordinates b G).mp hG
  have hd : residualElectronDensity (G (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) =ᵐ[volume]
      pekarResidualDensity u := by
    filter_upwards [pekarResidualGraphComponent_zero_ae b u,
      pekarResidualVector_norm_sq_ae b.orthonormal u] with x hz hn
    unfold residualElectronDensity
    rw [← hu (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1),hz,hn]
  have h1 := MemLp.ae_eq hd.symm (pekarResidualDensity_memLp_one u)
  have h3 := MemLp.ae_eq hd.symm (pekarResidualDensity_memLp_three u)
  refine ⟨h1,h3,?_⟩
  have hfield : StrongCoupling.Analysis.Riesz.densityValue
      (residualElectronDensity (G (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))) h1 h3 = pekarResidualDensityField u := by
    rw [← pekarResidualDensityField_eq_riesz u]
    unfold StrongCoupling.Analysis.Riesz.densityValue
    apply congrArg StrongCoupling.Analysis.Riesz.dualSobolevOperator
    apply Lp.ext
    filter_upwards [((StrongCoupling.Analysis.Riesz.memLp_sixFifths_of_one_three h1 h3).ofReal (K := ℂ)).coeFn_toLp,
      ((StrongCoupling.Analysis.Riesz.memLp_sixFifths_of_one_three (pekarResidualDensity_memLp_one u)
        (pekarResidualDensity_memLp_three u)).ofReal (K := ℂ)).coeFn_toLp,hd] with x hp hq hx
    exact hp.trans ((congrArg (fun r : ℝ => (r:ℂ)) hx).trans hq.symm)
  have hm : pekarResidualMassSq u = ‖G (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2 := by
    rw [← hu (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)]
    exact (pekarResidualGraphComponent_mass b.orthonormal u).symm
  have hk : pekarResidualKineticEnergy u = ∑ k : Fin 3, ‖G (StrongCoupling.Analysis.Sobolev.firstIndex k)‖^2 := by
    simp_rw [← hu]
    exact (pekarResidualGraphComponent_kinetic b.orthonormal u).symm
  constructor
  · simpa only [hfield,← hm,← hk] using pekarResidual_variational_lower_bound u η
  · simpa only [hfield,← hm,← hk] using pekarResidual_absolute_interaction u η

/-- Exact graph norm: the coordinate H¹ norm is the physical mass plus kinetic energy. -/
theorem pekarResidualSobolev_norm_sq (u : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) :
    ‖u‖^2 = pekarResidualMassSq u + pekarResidualKineticEnergy u := by
  have h := lp.norm_rpow_eq_tsum (show 0 < (2 : ℝ≥0∞).toReal by norm_num) u
  simp only [ENNReal.toReal_ofNat,Real.rpow_two] at h
  rw [h]
  simp_rw [StrongCoupling.Analysis.Sobolev.firstOrder_norm_sq]
  exact (pekarResidualMass_summable u).tsum_add (pekarResidualKinetic_summable u)

/-- The continuity bound retains the actual physical L² difference norm. -/
theorem pekarResidualDensityField_sub_norm_le_physical (b : HilbertBasis I ℂ R)
    (u v : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) :
    ‖pekarResidualDensityField u - pekarResidualDensityField v‖ ≤
      StrongCoupling.Pekar.densityMapConstant*(‖u‖+‖v‖)*
        ‖pekarResidualGraphComponent b.orthonormal u (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) -
          pekarResidualGraphComponent b.orthonormal v (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖ := by
  have hsub (β : StrongCoupling.Analysis.Sobolev.MultiIndex 1) : pekarResidualGraphComponent b.orthonormal (u-v) β =
      pekarResidualGraphComponent b.orthonormal u β - pekarResidualGraphComponent b.orthonormal v β := by
    have hc : pekarResidualSobolevCoordinates (u-v) β =
        pekarResidualSobolevCoordinates u β - pekarResidualSobolevCoordinates v β := by
      apply lp.ext
      funext j
      rfl
    unfold pekarResidualGraphComponent
    rw [hc,map_sub]
  have hm : ‖pekarResidualMassCoordinates (u-v)‖ =
      ‖pekarResidualGraphComponent b.orthonormal u (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) -
        pekarResidualGraphComponent b.orthonormal v (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [pekarResidualMassCoordinates_norm_sq,← pekarResidualGraphComponent_mass b.orthonormal (u-v),hsub]
  simpa only [hm] using pekarResidualDensityField_sub_norm_le u v

end Spatial.Analysis

end
end

section

/-! The finite coherent section and each of its four physical electron graph
components. These are the source's finite formulas, without infinite exchanges. -/
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace Topology ENNReal
namespace Spatial.Analysis
variable {I R : Type*} [Countable I] [NormedAddCommGroup R]
  [InnerProductSpace ℂ R] [CompleteSpace R]

private def residualSobolevCoordinateLinear (β : StrongCoupling.Analysis.Sobolev.MultiIndex 1) :
    lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2 →ₗ[ℂ] lp (fun _ : I => Spatial.OnePhonon) 2 where
  toFun u := pekarResidualSobolevCoordinates u β
  map_add' u v := by apply lp.ext; funext j; rfl
  map_smul' c u := by apply lp.ext; funext j; rfl

def residualSobolevComponentCLM {e : I → R} (he : Orthonormal ℂ e) (β : StrongCoupling.Analysis.Sobolev.MultiIndex 1) :
    lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2 →L[ℂ]
      Lp R 2 (volume : Measure Spatial.EuclideanSpace3) :=
  (residualElectronCoordinateIsometry he).toContinuousLinearMap.comp
    ((residualSobolevCoordinateLinear β).mkContinuous 1 (fun u => by
      change ‖pekarResidualSobolevCoordinates u β‖ ≤ 1*‖u‖
      simpa only [one_mul] using lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (x := pekarResidualSobolevCoordinates u β) (y := u) (fun j => PiLp.norm_apply_le (u j).val β)))

@[simp] theorem residualSobolevComponentCLM_apply {e : I → R} (he : Orthonormal ℂ e)
    (β : StrongCoupling.Analysis.Sobolev.MultiIndex 1) (u : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) :
    residualSobolevComponentCLM he β u = pekarResidualGraphComponent he u β := rfl

/-- The finite graph-valued formula at the alpha scaling. -/
def finiteCoherentSobolevSection {d : ℕ} (α : ℝ) (F : Finset (Fin d → ℕ))
    (U : Spatial.EuclideanSpace3 → (Fin d → ℕ) → lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2)
    (p : Spatial.EuclideanSpace3 × (Fin d → ℂ)) : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2 :=
  finiteCoherentExpansion F (U p.1) (α • p.2)

private theorem continuous_finiteCoherentSection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {d : ℕ} (α : ℝ) (F : Finset (Fin d → ℕ))
    (U : Spatial.EuclideanSpace3 → (Fin d → ℕ) → E)
    (hU : ∀ h, Continuous (fun y => U y h)) :
    Continuous (fun p : Spatial.EuclideanSpace3 × (Fin d → ℂ) =>
      finiteCoherentExpansion F (U p.1) (α • p.2)) := by
  unfold finiteCoherentExpansion
  have hscale : Continuous (fun p : Spatial.EuclideanSpace3 × (Fin d → ℂ) => α • p.2) :=
    by fun_prop
  have ha (h : Fin d → ℕ) : Continuous (fun p : Spatial.EuclideanSpace3 × (Fin d → ℂ) =>
      finiteGaussianOccupationAmplitude h (α • p.2)) :=
    (continuous_finiteGaussianOccupationAmplitude h).comp hscale
  have hv (h : Fin d → ℕ) : Continuous (fun p : Spatial.EuclideanSpace3 × (Fin d → ℂ) => U p.1 h) :=
    (hU h).comp continuous_fst
  exact continuous_finsetSum F (fun h _ => (ha h).smul (hv h))

theorem continuous_finiteCoherentSobolevSection {d : ℕ} (α : ℝ) (F : Finset (Fin d → ℕ))
    (U : Spatial.EuclideanSpace3 → (Fin d → ℕ) → lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2)
    (hU : ∀ h, Continuous (fun y => U y h)) :
    Continuous (finiteCoherentSobolevSection α F U) :=
  continuous_finiteCoherentSection α F U hU

theorem stronglyMeasurable_finiteCoherentSobolevSection {d : ℕ} (α : ℝ) (F : Finset (Fin d → ℕ))
    (U : Spatial.EuclideanSpace3 → (Fin d → ℕ) → lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2)
    (hU : ∀ h, Continuous (fun y => U y h)) :
    StronglyMeasurable (finiteCoherentSobolevSection α F U) :=
  (continuous_finiteCoherentSobolevSection α F U hU).stronglyMeasurable

/-- Each genuine weak derivative is obtained by differentiating only the
coefficient vectors; the coherent variables are parameters. -/
theorem finiteCoherentExpansion_graphComponent {d : ℕ} {e : I → R} (he : Orthonormal ℂ e)
    (β : StrongCoupling.Analysis.Sobolev.MultiIndex 1) (F : Finset (Fin d → ℕ))
    (v : (Fin d → ℕ) → lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) (w : Fin d → ℂ) :
    pekarResidualGraphComponent he (finiteCoherentExpansion F v w) β =
      finiteCoherentExpansion F (fun h => pekarResidualGraphComponent he (v h) β) w := by
  change residualSobolevComponentCLM he β (finiteCoherentExpansion F v w) = _
  simp only [finiteCoherentExpansion,map_sum,map_smul,residualSobolevComponentCLM_apply]

/-- Exact Gaussian resolution for the value or any of the three derivatives. -/
theorem finiteCoherentExpansion_graphComponent_resolution {d : ℕ} {e : I → R} (he : Orthonormal ℂ e)
    (β : StrongCoupling.Analysis.Sobolev.MultiIndex 1) (F : Finset (Fin d → ℕ))
    (v : (Fin d → ℕ) → lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) :
    Integrable (fun w : Fin d → ℂ => ‖pekarResidualGraphComponent he (finiteCoherentExpansion F v w) β‖^2) ∧
      (∫ w : Fin d → ℂ, ‖pekarResidualGraphComponent he (finiteCoherentExpansion F v w) β‖^2) =
        Real.pi^d * ∑ h ∈ F, ‖pekarResidualGraphComponent he (v h) β‖^2 := by
  simp_rw [finiteCoherentExpansion_graphComponent]
  simpa only [pow_zero,one_mul,Finset.range_zero,Finset.prod_empty] using
    finiteCoherentExpansion_radial_moments 0 F (fun h => pekarResidualGraphComponent he (v h) β)

/-- The exact alpha-normalized Gaussian resolution for every physical component,
including the zero-dimensional vacuum case. -/
theorem finiteCoherentExpansion_graphComponent_resolution_scaled {d : ℕ} {e : I → R}
    (he : Orthonormal ℂ e) (β : StrongCoupling.Analysis.Sobolev.MultiIndex 1)
    (α : ℝ) (hα : 0 < α) (F : Finset (Fin d → ℕ))
    (v : (Fin d → ℕ) → lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) :
    Integrable (fun z : Fin d → ℂ =>
      ‖pekarResidualGraphComponent he (finiteCoherentExpansion F v (α • z)) β‖^2) ∧
      (α^2/Real.pi)^d * (∫ z : Fin d → ℂ,
        ‖pekarResidualGraphComponent he (finiteCoherentExpansion F v (α • z)) β‖^2) =
        ∑ h ∈ F, ‖pekarResidualGraphComponent he (v h) β‖^2 := by
  let f : (Fin d → ℂ) → ℝ := fun w =>
    ‖pekarResidualGraphComponent he (finiteCoherentExpansion F v w) β‖^2
  have hb := finiteCoherentExpansion_graphComponent_resolution he β F v
  refine ⟨(integrable_comp_smul_iff volume f hα.ne').mpr hb.1,?_⟩
  have hd : Module.finrank ℝ (Fin d → ℂ) = 2*d := by
    simp [Module.finrank_pi_fintype,Complex.finrank_real_complex,Nat.mul_comm]
  have hdil := Measure.integral_comp_smul_of_nonneg
    (volume : Measure (Fin d → ℂ)) f α (hR := hα.le)
  rw [hd,smul_eq_mul] at hdil
  change (α^2/Real.pi)^d * (∫ z : Fin d → ℂ, f (α • z)) = _
  rw [hdil,hb.2,div_pow,pow_mul]
  have hπ : Real.pi^d ≠ 0 := pow_ne_zero d Real.pi_ne_zero
  have ha : (α^2)^d ≠ 0 := pow_ne_zero d (pow_ne_zero 2 hα.ne')
  field_simp

/-- Joint continuity of the finite source polynomial in any residual Hilbert graph. -/
theorem continuous_finiteCoherentExpansion_parameters {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {d : ℕ} (α : ℝ) (F : Finset (Fin d → ℕ))
    (U : Spatial.EuclideanSpace3 → (Fin d → ℕ) → E)
    (hU : ∀ h, Continuous (fun y => U y h)) :
    Continuous (fun p : Spatial.EuclideanSpace3 × (Fin d → ℂ) =>
      finiteCoherentExpansion F (U p.1) (α • p.2)) :=
  continuous_finiteCoherentSection α F U hU

end Spatial.Analysis

end
end

section

/-! Actual finite-mode coefficients preserve the physical electron weak graph.
The adjoint test identity is the source's pairing of vector derivatives. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace Topology
namespace Spatial.Analysis
variable {R S : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [CompleteSpace S]

private theorem residualElectronBasisLift_pairing_compLp (T : R →L[ℂ] S) (r : S)
    (φ : Spatial.OnePhonon) (U : Lp R 2 (volume : Measure Spatial.EuclideanSpace3)) :
    ⟪residualElectronBasisLift r φ,T.compLpL 2 volume U⟫_ℂ =
      ⟪residualElectronBasisLift (T.adjoint r) φ,U⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [residualElectronBasisLift_ae r φ,T.coeFn_compLpL U,
    residualElectronBasisLift_ae (T.adjoint r) φ] with x hr hT ha
  rw [hr,hT,ha,inner_smul_left,inner_smul_left,T.adjoint_inner_left]

/-- A bounded residual operator acts on the value and the three derivatives,
with no additional regularity hypothesis. -/
theorem residualElectronWeakGraph_map (T : R →L[ℂ] S)
    (G : StrongCoupling.Analysis.Sobolev.MultiIndex 1 → Lp R 2 (volume : Measure Spatial.EuclideanSpace3))
    (hG : ResidualElectronWeakGraph G) :
    ResidualElectronWeakGraph (fun β => T.compLpL 2 volume (G β)) := by
  intro β φ r
  simp_rw [residualElectronBasisLift_pairing_compLp]
  exact hG β φ (T.adjoint r)

open Spatial.Bosons
variable {J : Type*} {d : ℕ}

/-- The actual coefficient of the original finite-mode Fock splitting. -/
def finiteModeElectronCoefficientCLM (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (p : Fin d → ℕ) : BosonicFockSpace →L[ℂ] complementOccupationFock b :=
  (lp.evalCLM ℂ (fun _ : Fin d → ℕ => complementOccupationFock b) 2 p).comp
    (finiteModeFockFactorization b).toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem finiteModeElectronCoefficientCLM_apply
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (p : Fin d → ℕ) (u : BosonicFockSpace) :
    finiteModeElectronCoefficientCLM b p u = finiteModeFockFactorization b u p := rfl

/-- Every physical finite-mode coefficient has the electron weak derivatives
obtained from the original vector graph components. -/
theorem finiteModeElectronCoefficient_weakGraph
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (p : Fin d → ℕ)
    (G : StrongCoupling.Analysis.Sobolev.MultiIndex 1 → Lp BosonicFockSpace 2 (volume : Measure Spatial.EuclideanSpace3))
    (hG : ResidualElectronWeakGraph G) :
    ResidualElectronWeakGraph
      (fun β => (finiteModeElectronCoefficientCLM b p).compLpL 2 volume (G β)) :=
  residualElectronWeakGraph_map (finiteModeElectronCoefficientCLM b p) G hG

/-- The residual coordinate basis is the existing complementary occupation unitary. -/
def complementElectronHilbertBasis (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) :
    HilbertBasis (J →₀ ℕ) ℂ (complementOccupationFock b) :=
  HilbertBasis.ofRepr (complementOccupationCoordinates b)

/-- Each actual finite-mode electron coefficient admits the source's scalar H¹
coordinates. Their existence is proved, not made a premise of later estimates. -/
theorem finiteModeElectronCoefficient_exists_sobolevCoordinates
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (p : Fin d → ℕ)
    (G : StrongCoupling.Analysis.Sobolev.MultiIndex 1 → Lp BosonicFockSpace 2 (volume : Measure Spatial.EuclideanSpace3))
    (hG : ResidualElectronWeakGraph G) :
    ∃ u : lp (fun _ : J →₀ ℕ => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2, ∀ β,
      pekarResidualGraphComponent (complementElectronHilbertBasis b).orthonormal u β =
        (finiteModeElectronCoefficientCLM b p).compLpL 2 volume (G β) :=
  (residualElectronWeakGraph_iff_coordinates (complementElectronHilbertBasis b) _).mp
    (finiteModeElectronCoefficient_weakGraph b p G hG)

/-- Only the four physical L² components of the vector electron graph. -/
abbrev ResidualElectronSobolevAmbient (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] :=
  PiLp 2 (fun _ : StrongCoupling.Analysis.Sobolev.MultiIndex 1 => Lp H 2 (volume : Measure Spatial.EuclideanSpace3))

def residualElectronSobolevFunctional (β : StrongCoupling.Analysis.Sobolev.MultiIndex 1) (φ : StrongCoupling.Analysis.Sobolev.Test) (r : R) :
    ResidualElectronSobolevAmbient R →L[ℂ] ℂ :=
  (innerSL ℂ (residualElectronBasisLift r (StrongCoupling.Analysis.Sobolev.Test.toLp 2 φ))).comp
      (PiLp.proj 2 (fun _ : StrongCoupling.Analysis.Sobolev.MultiIndex 1 => Lp R 2 (volume : Measure Spatial.EuclideanSpace3)) β) -
    ((-1:ℂ)^β.degree) •
      (innerSL ℂ (residualElectronBasisLift r (StrongCoupling.Analysis.Sobolev.Test.toLp 2 (StrongCoupling.Analysis.Sobolev.testDerivative β φ)))).comp
        (PiLp.proj 2 (fun _ : StrongCoupling.Analysis.Sobolev.MultiIndex 1 => Lp R 2 (volume : Measure Spatial.EuclideanSpace3))
          (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))

def residualElectronSobolevGraph (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] : Submodule ℂ (ResidualElectronSobolevAmbient H) :=
  ⨅ β : StrongCoupling.Analysis.Sobolev.MultiIndex 1, ⨅ φ : StrongCoupling.Analysis.Sobolev.Test, ⨅ r : H,
    (residualElectronSobolevFunctional β φ r).ker

/-- Membership is precisely the already verified distributional weak identity. -/
theorem mem_residualElectronSobolevGraph (G : ResidualElectronSobolevAmbient R) :
    G ∈ residualElectronSobolevGraph R ↔ ResidualElectronWeakGraph (fun β => G β) := by
  simp [residualElectronSobolevGraph,residualElectronSobolevFunctional,
    ResidualElectronWeakGraph,sub_eq_zero]

theorem isClosed_residualElectronSobolevGraph :
    IsClosed (residualElectronSobolevGraph R : Set (ResidualElectronSobolevAmbient R)) := by
  simp only [residualElectronSobolevGraph,Submodule.coe_iInf]
  exact isClosed_iInter (fun β => isClosed_iInter (fun φ => isClosed_iInter (fun r =>
    (residualElectronSobolevFunctional β φ r).isClosed_ker)))

/-- The actual complete vector H¹ graph; the residual Hilbert carrier is unchanged. -/
abbrev ResidualElectronSobolevSpace (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] := residualElectronSobolevGraph H

instance : CompleteSpace (ResidualElectronSobolevSpace R) :=
  isClosed_residualElectronSobolevGraph.completeSpace_coe

def residualElectronComponentCLM (β : StrongCoupling.Analysis.Sobolev.MultiIndex 1) :
    ResidualElectronSobolevSpace R →L[ℂ] Lp R 2 (volume : Measure Spatial.EuclideanSpace3) :=
  (PiLp.proj 2 (fun _ : StrongCoupling.Analysis.Sobolev.MultiIndex 1 => Lp R 2 (volume : Measure Spatial.EuclideanSpace3)) β).comp
    (residualElectronSobolevGraph R).subtypeL

theorem residualElectronSobolevSpace_norm_sq (G : ResidualElectronSobolevSpace R) :
    ‖G‖^2 = ∑ β : StrongCoupling.Analysis.Sobolev.MultiIndex 1, ‖G.val β‖^2 := PiLp.norm_sq_eq_of_L2 _ G.val

/-- The finite source formula is jointly continuous into the actual complete
physical H¹ graph, with the four-component graph norm. -/
theorem continuous_finiteCoherentPhysicalGraph {m : ℕ} (α : ℝ) (F : Finset (Fin m → ℕ))
    (U : Spatial.EuclideanSpace3 → (Fin m → ℕ) → ResidualElectronSobolevSpace R)
    (hU : ∀ h, Continuous (fun y => U y h)) :
    Continuous (fun p : Spatial.EuclideanSpace3 × (Fin m → ℂ) =>
      finiteCoherentExpansion F (U p.1) (α • p.2)) :=
  continuous_finiteCoherentExpansion_parameters α F U hU

theorem stronglyMeasurable_finiteCoherentPhysicalGraph {m : ℕ} (α : ℝ) (F : Finset (Fin m → ℕ))
    (U : Spatial.EuclideanSpace3 → (Fin m → ℕ) → ResidualElectronSobolevSpace R)
    (hU : ∀ h, Continuous (fun y => U y h)) :
    StronglyMeasurable (fun p : Spatial.EuclideanSpace3 × (Fin m → ℂ) =>
      finiteCoherentExpansion F (U p.1) (α • p.2)) := by
  let : SecondCountableTopologyEither (Spatial.EuclideanSpace3 × (Fin m → ℂ))
      (ResidualElectronSobolevSpace R) := ⟨Or.inl inferInstance⟩
  exact (continuous_finiteCoherentPhysicalGraph α F U hU).stronglyMeasurable

end Spatial.Analysis

end
end
