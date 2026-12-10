import ExcitationLowerBound.Coherent.Measure.CoherentFieldEnergyStability
import ExcitationLowerBound.Coherent.Measure.CoherentNumberIntegrability
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Coherent.CoherentMomentTransport
import StrongCoupling.Spatial.Energy.ConfigurationWeightedFieldDomainsClosure
import StrongCoupling.Spatial.Occupation.FiniteModeQuadraticForm

/-!
# Coherent Budget Number Energy
-/

section

/-! The verified bounded-operator first moment specialized to genuinely
finite coherent coefficients, as required for the projected interaction. -/
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace Topology ENNReal
namespace Spatial.Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private def finiteCoherentOccupationVector {d : ℕ} (F : Finset (Fin d → ℕ))
    (v : (Fin d → ℕ) → E) : lp (fun _ : Fin d → ℕ => E) 2 :=
  ∑ h ∈ F, lp.single (E := fun _ : Fin d → ℕ => E) 2 h (v h)

omit [InnerProductSpace ℂ E] [CompleteSpace E] in
private theorem finiteCoherentOccupationVector_apply {d : ℕ} (F : Finset (Fin d → ℕ))
    (v : (Fin d → ℕ) → E) (h : Fin d → ℕ) :
    finiteCoherentOccupationVector F v h = if h ∈ F then v h else 0 := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [finiteCoherentOccupationVector]
  | @insert i F hi ih =>
    simp only [finiteCoherentOccupationVector,Finset.sum_insert hi] at ⊢
    change (lp.single (E := fun _ : Fin d → ℕ => E) 2 i (v i)) h + finiteCoherentOccupationVector F v h = _
    rw [ih,lp.single_apply]
    by_cases hh : h = i
    · subst h
      simp [hi]
    · by_cases hF : h ∈ F <;> simp [hh,hF]

private theorem finiteCoherentOccupationVector_evaluation {d : ℕ} (F : Finset (Fin d → ℕ))
    (v : (Fin d → ℕ) → E) (w : Fin d → ℂ) :
    coherentOccupationEvaluation w (finiteCoherentOccupationVector F v) = finiteCoherentExpansion F v w := by
  classical
  unfold coherentOccupationEvaluation finiteCoherentExpansion
  rw [tsum_eq_sum (s := F) (fun h hh => by
    rw [finiteCoherentOccupationVector_apply,ite_eq_right hh,smul_zero])]
  apply Finset.sum_congr rfl
  intro h hh
  rw [finiteCoherentOccupationVector_apply,ite_eq_left hh]

/-- Exact finite bounded residual-operator first moment, with integrability,
using the established alpha scaling and the unchanged inner-product convention. -/
theorem finiteCoherentExpansion_operator_first_moment_scaled {d : ℕ}
    (α : ℝ) (hα : 0 < α) (F : Finset (Fin d → ℕ)) (v : (Fin d → ℕ) → E)
    (j : Fin d) (A : E →L[ℂ] E) :
    Integrable (fun z : Fin d → ℂ => z j *
      ⟪finiteCoherentExpansion F v (α • z),A (finiteCoherentExpansion F v (α • z))⟫_ℂ) ∧
    ((α^2/Real.pi)^d:ℂ) * (∫ z : Fin d → ℂ, z j *
      ⟪finiteCoherentExpansion F v (α • z),A (finiteCoherentExpansion F v (α • z))⟫_ℂ) =
      (α:ℂ)⁻¹ * ∑ r ∈ F, if Function.update r j (r j+1) ∈ F then
        (Real.sqrt (r j+1:ℕ):ℂ)*⟪v r,A (v (Function.update r j (r j+1)))⟫_ℂ else 0 := by
  classical
  let U := finiteCoherentOccupationVector F v
  have hu : Summable (fun h : Fin d → ℕ => ((∑ k, h k):ℝ)*‖U h‖^2) := by
    apply (hasSum_sum_of_ne_finset_zero (s := F) ?_).summable
    intro h hh
    change ((∑ k, h k):ℝ)*‖finiteCoherentOccupationVector F v h‖^2 = 0
    rw [finiteCoherentOccupationVector_apply,ite_eq_right hh,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]
  have he := coherentOccupationEvaluation_residual_first_moment_scaled j α hα A U hu
  simp_rw [show U = finiteCoherentOccupationVector F v from rfl,finiteCoherentOccupationVector_evaluation] at he
  refine ⟨he.1,he.2.trans ?_⟩
  congr 1
  calc
    _ = ∑ r ∈ F, (Real.sqrt (r j+1:ℕ):ℂ)*
        ⟪finiteCoherentOccupationVector F v r,A (finiteCoherentOccupationVector F v (Function.update r j (r j+1)))⟫_ℂ := by
      apply tsum_eq_sum
      intro r hr
      rw [finiteCoherentOccupationVector_apply,ite_eq_right hr,inner_zero_left,mul_zero]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [finiteCoherentOccupationVector_apply,ite_eq_left hr,finiteCoherentOccupationVector_apply]
      by_cases hh : Function.update r j (r j+1) ∈ F
      · simp only [ite_eq_left hh]
      · simp only [ite_eq_right hh,map_zero,inner_zero_right,mul_zero]

end Spatial.Analysis

end
end

section

/-! Exact first and second moments on original electron-valued Fock states.
The second moment retains the literal d/alpha² ordering correction. -/
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace Topology ENNReal
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*} {d : ℕ}

theorem finiteModeCoherentEvaluation_electron_second_moment
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (hα : 0 < α) (N : ℕ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (hU : (cutoff Sector N).compLpL 2 volume
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) =
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) :
    Integrable (fun z : Fin d → ℂ => (∑ j, ‖z j‖^2) *
      ‖(finiteModeCoherentEvaluationCLM b α z).compLpL 2 volume
        ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U)‖^2) ∧
    (α^2/Real.pi)^d * (∫ z : Fin d → ℂ, (∑ j, ‖z j‖^2) *
      ‖(finiteModeCoherentEvaluationCLM b α z).compLpL 2 volume
        ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U)‖^2) =
      (α^2)⁻¹ * ((∑ j : Fin d, ‖(ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume U‖^2) +
        (d:ℝ)*‖(numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U‖^2) := by
  let Y := (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U
  let v (p : Fin d → ℕ) := (finiteModeElectronCoefficientCLM b p).compLpL 2 volume Y
  have hr := finiteCoherentExpansion_first_radial_resolution_scaled α hα (finiteModeHardOccupations d N) v
  have he (z : Fin d → ℂ) : (finiteModeCoherentEvaluationCLM b α z).compLpL 2 volume Y =
      finiteCoherentExpansion (finiteModeHardOccupations d N) v (α • z) :=
    finiteModeCoherentEvaluation_electron_eq_finite b N α z Y hU
  simp_rw [← he] at hr
  have hN := finiteModeElectronSelectedNumberEnergy_eq_finite b N U hU
  have hM := finiteModeElectronCoefficient_cutoff_norm_sq b N Y hU
  have hm (p : Fin d → ℕ) : gaussianOccupationMass p = ((∑ j, p j : ℕ):ℝ)+(d:ℝ) := by
    simp [gaussianOccupationMass,Finset.sum_add_distrib,Nat.cast_sum]
  have hw : (∑ p ∈ finiteModeHardOccupations d N, gaussianOccupationMass p*‖v p‖^2) =
      (∑ j : Fin d, ‖(ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume U‖^2)+(d:ℝ)*‖Y‖^2 := by
    simp_rw [hm,add_mul]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← hN,hM]
  exact ⟨hr.1,hr.2.trans (congrArg (fun r : ℝ => (α^2)⁻¹*r) hw)⟩

/-- The bounded residual multiplier can be the literal retained packet mode
multiplier. No partial-number summability hypothesis is imposed on the state. -/
theorem finiteModeCoherentEvaluation_electron_operator_first_moment
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (hα : 0 < α) (N : ℕ)
    (Y : ElectronPhononSpace) (hY : (cutoff Sector N).compLpL 2 volume Y = Y)
    (j : Fin d) (A : Lp (complementOccupationFock b) 2 (volume : Measure Spatial.EuclideanSpace3) →L[ℂ]
      Lp (complementOccupationFock b) 2 (volume : Measure Spatial.EuclideanSpace3)) :
    Integrable (fun z : Fin d → ℂ => z j *
      ⟪(finiteModeCoherentEvaluationCLM b α z).compLpL 2 volume Y,
        A ((finiteModeCoherentEvaluationCLM b α z).compLpL 2 volume Y)⟫_ℂ) ∧
    ((α^2/Real.pi)^d:ℂ) * (∫ z : Fin d → ℂ, z j *
      ⟪(finiteModeCoherentEvaluationCLM b α z).compLpL 2 volume Y,
        A ((finiteModeCoherentEvaluationCLM b α z).compLpL 2 volume Y)⟫_ℂ) =
      (α:ℂ)⁻¹ * ∑ r ∈ finiteModeHardOccupations d N,
        if Function.update r j (r j+1) ∈ finiteModeHardOccupations d N then
          (Real.sqrt (r j+1:ℕ):ℂ) *
            ⟪(finiteModeElectronCoefficientCLM b r).compLpL 2 volume Y,
              A ((finiteModeElectronCoefficientCLM b (Function.update r j (r j+1))).compLpL 2 volume Y)⟫_ℂ else 0 := by
  have h := finiteCoherentExpansion_operator_first_moment_scaled α hα (finiteModeHardOccupations d N)
    (fun r => (finiteModeElectronCoefficientCLM b r).compLpL 2 volume Y) j A
  simp_rw [← finiteModeCoherentEvaluation_electron_eq_finite b N α _ Y hY] at h
  exact h

end Spatial.Analysis

end
end

section

/-! Exact original number energy under localization and the coherent frame.
These identities supply the retained complement in the physical energy budget. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Topology
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*}

/-- The L² graph norm is the original ambient mass plus original number energy. -/
theorem electronNumberGraph_norm_energy
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
    ‖U‖^2 = ‖(numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U‖^2 +
      ‖numberHalfMap.compLpL 2 volume U‖^2 := by
  rw [l2_norm_sq (𝕜 := ℂ),l2_norm_sq (𝕜 := ℂ),l2_norm_sq (𝕜 := ℂ)]
  have he : (fun x : Spatial.EuclideanSpace3 => ‖U x‖^2) =ᵐ[volume]
      (fun x => ‖((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) x‖^2 +
        ‖(numberHalfMap.compLpL 2 volume U) x‖^2) := by
    filter_upwards [(numberDomainEmbedding (1/2) (by norm_num)).coeFn_compLpL U,
      numberHalfMap.coeFn_compLpL U] with x hx hn
    rw [hx,hn]
    exact phononNumberFormGraph_norm_energy (U x)
  rw [integral_congr_ae he,integral_add]
  · exact (memLp_two_iff_integrable_sq_norm (Lp.memLp _).aestronglyMeasurable).mp (Lp.memLp _)
  · exact (memLp_two_iff_integrable_sq_norm (Lp.memLp _).aestronglyMeasurable).mp (Lp.memLp _)

/-- Both graph and ambient frame unitaries preserve the same number energy;
no replacement operator or assumed covariance on an enlarged domain. -/
theorem inverseFrameLocalizedElectronNumberGraph_number_energy {d : ℕ}
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L : ℝ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (y : Spatial.EuclideanSpace3) :
    ‖numberHalfMap.compLpL 2 volume (inverseFrameLocalizedElectronNumberGraph b L U y)‖^2 =
      ‖numberHalfMap.compLpL 2 volume (localizedElectronNumberGraph L U y)‖^2 := by
  have hg := electronNumberGraph_norm_energy (inverseFrameLocalizedElectronNumberGraph b L U y)
  have hl := electronNumberGraph_norm_energy (localizedElectronNumberGraph L U y)
  rw [inverseFrameLocalizedElectronNumberGraph_norm] at hg
  rw [inverseFrameLocalizedElectronNumberGraph_embedding] at hg
  have hm : ‖inverseFrameLocalizedElectronState b L
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) y‖ =
      ‖(numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume (localizedElectronNumberGraph L U y)‖ := by
    rw [localizedElectronNumberGraph_embedding]
    exact electron_compLp_unitary_norm (secondQuantization b (oneBosonModulation y)).symm _
  rw [hm] at hg
  linarith

/-- Scalar electron localization commutes with the original unscaled Nhalf. -/
theorem localizedElectronNumberGraph_numberHalf
    (L : ℝ) (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (y : Spatial.EuclideanSpace3) :
    numberHalfMap.compLpL 2 volume (localizedElectronNumberGraph L U y) =
      electronLocalization L y (numberHalfMap.compLpL 2 volume U) := by
  apply Lp.ext
  filter_upwards [numberHalfMap.coeFn_compLpL (localizedElectronNumberGraph L U y),
    localizedElectronNumberGraph_ae L U y,
    electronLocalization_ae L y (numberHalfMap.compLpL 2 volume U),
    numberHalfMap.coeFn_compLpL U] with x ho hl he hu
  rw [ho,hl,map_smul,he,hu]

theorem inverseFrameLocalizedElectronNumberGraph_number_resolution {d : ℕ}
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L : ℝ) (hL : 0 < L)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
    Integrable (fun y : Spatial.EuclideanSpace3 =>
      ‖numberHalfMap.compLpL 2 volume (inverseFrameLocalizedElectronNumberGraph b L U y)‖^2) ∧
    (∫ y : Spatial.EuclideanSpace3,
      ‖numberHalfMap.compLpL 2 volume (inverseFrameLocalizedElectronNumberGraph b L U y)‖^2) =
      ‖numberHalfMap.compLpL 2 volume U‖^2 := by
  have hm := electronLocalization_mass_resolution L hL (numberHalfMap.compLpL 2 volume U)
  simpa only [inverseFrameLocalizedElectronNumberGraph_number_energy,
    localizedElectronNumberGraph_numberHalf] using hm

/-- Identify the graph representative with the original physical number action
by uniqueness of the existing closed operator graph. -/
theorem electronNumberGraph_numberHalf_physical
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (u : (physicalNumberPower (1/2 : ℝ)).domain)
    (hu : (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U = u.val) :
    numberHalfMap.compLpL 2 volume U = physicalNumberPower (1/2) u := by
  have he : numberGraphIncludeL2 (volume : Measure Spatial.EuclideanSpace3) Sector
      (1/2) (by norm_num) U = u.val := by
    calc
      _ = (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U := by
        apply Lp.ext
        filter_upwards [(numberDomainInclusion Sector (1/2) (by norm_num)).coeFn_compLpL U,
          (numberDomainEmbedding (1/2) (by norm_num)).coeFn_compLpL U] with x hi he
        change (numberDomainInclusion Sector (1/2) (by norm_num)).compLpL 2 volume U x = _
        rw [hi,he,numberDomainInclusion_apply,numberDomainEmbedding_apply]
        rfl
      _ = _ := hu
  have hg := numberGraphInclude_numberHalf_graph U
  rw [he] at hg
  exact ((physicalNumberPower (1/2)).mem_graph_snd_inj
    ((physicalNumberPower (1/2)).mem_graph u) hg rfl).symm

end Spatial.Analysis

end
end
