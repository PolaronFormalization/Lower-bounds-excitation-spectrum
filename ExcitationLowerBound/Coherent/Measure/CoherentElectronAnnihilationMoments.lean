import ExcitationLowerBound.Coherent.Measure.CoherentBudgetNumberEnergy
import ExcitationLowerBound.Coherent.Measure.MomentumCubeCoherentBasis
import ExcitationLowerBound.Coherent.Measure.PekarPhysicalResidualDensityField
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Occupation.FiniteModeQuadraticForm

/-!
# Coherent Electron Annihilation Moments
-/

section

/-! The actual Riesz-density potential is the finite cutoff-packet pairing
used by the coherent quantum first moment, with the physical Fourier constant. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Topology ENNReal
namespace Spatial.Analysis
open Spatial.Bosons
local notation "cv" => dilationAmplitude (2*Real.pi)
variable {J I : Type*} [Countable I]

theorem coherentCubeModeCoefficient_eq_packet
    (Λ h : ℝ) (hΛ : 0 < Λ)
    (b : HilbertBasis (Fin (momentumCubeModeCount Λ h hΛ) ⊕ J) ℂ OneBoson)
    (hb : ∀ j, b (Sum.inl j) = momentumCubeFiniteModes Λ h hΛ j)
    (y x : Spatial.EuclideanSpace3) (j : Fin (momentumCubeModeCount Λ h hΛ)) :
    coherentCubeModeCoefficient b Λ h hΛ y j x =
      ⟪momentumCubeCutoffPacket Λ hΛ x,oneBosonModulation y (b (Sum.inl j))⟫_ℂ := by
  let v := oneBosonModulation y (b (Sum.inl j))
  have hm : v ∈ momentumCubeSpan Λ h hΛ y := by
    rw [momentumCubeSpan_eq_coherentModes Λ h hΛ b hb y]
    exact Submodule.subset_span ⟨j,rfl⟩
  have hp : (momentumCubeSpan Λ h hΛ y).starProjection v = v := Submodule.starProjection_eq_self_iff.mpr hm
  have he := Submodule.inner_starProjection_left_eq_right (momentumCubeSpan Λ h hΛ y)
    (momentumCubeCutoffPacket Λ hΛ x) v
  rw [hp] at he
  calc
    _ = ⟪momentumCubeFourierProjectedPacket Λ h hΛ y x,v⟫_ℂ := inner_conj_symm _ _
    _ = _ := he

theorem coherentCubeMode_riesz_density_pairing
    (Λ h : ℝ) (hΛ : 0 < Λ)
    (b : HilbertBasis (Fin (momentumCubeModeCount Λ h hΛ) ⊕ J) ℂ OneBoson)
    (hb : ∀ j, b (Sum.inl j) = momentumCubeFiniteModes Λ h hΛ j)
    (e : HilbertBasis I ℂ (complementOccupationFock b))
    (H : ResidualElectronSobolevSpace (complementOccupationFock b))
    (y : Spatial.EuclideanSpace3) (j : Fin (momentumCubeModeCount Λ h hΛ)) :
    ⟪pekarPhysicalResidualDensityField e H,
      (physicalFourierUnitary (H := ℂ)).symm (oneBosonModulation y (b (Sum.inl j)))⟫_ℂ =
      (cv:ℂ)*⟪H.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1),
        coherentCubeModeMultiplier b Λ h hΛ y j (H.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))⟫_ℂ := by
  let v := oneBosonModulation y (b (Sum.inl j))
  let u := H.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)
  let ρ := residualElectronDensity u
  obtain ⟨h1,h3,hfield⟩ := pekarPhysicalResidualDensityField_eq_riesz e H
  have hχ : ∀ᵐ k ∂(volume : Measure Spatial.EuclideanSpace3),
      ((‖k‖⁻¹:ℝ):ℂ)*v k = (SpatialInteraction.Model.cutoff 1 Λ k:ℂ)*v k := by
    dsimp only [v]
    rw [hb,momentumCubeFiniteModes_modulation]
    exact momentumCubePhasedWeight_cutoff_pairing_condition Λ h hΛ y _
  have hR := rieszRealDensity_inner_eq_cutoffPacketPotential ρ h1 h3 Λ hΛ v hχ
  rw [← hfield] at hR
  have hpot (x : Spatial.EuclideanSpace3) : cutoffPacketPotential Λ hΛ v x =
      (cv:ℂ)*coherentCubeModeCoefficient b Λ h hΛ y j x := by
    exact congrArg (fun z : ℂ => (cv:ℂ)*z) (coherentCubeModeCoefficient_eq_packet Λ h hΛ b hb y x j).symm
  have hinner : ⟪u,coherentCubeModeMultiplier b Λ h hΛ y j u⟫_ℂ =
      ∫ x : Spatial.EuclideanSpace3, (ρ x:ℂ)*coherentCubeModeCoefficient b Λ h hΛ y j x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [boundedMultiplier_ae (coherentCubeModeCoefficient b Λ h hΛ y j)
      (continuous_coherentCubeModeCoefficient b Λ h hΛ y j).measurable
      (Eventually.of_forall (coherentCubeModeCoefficient_norm_le b Λ h hΛ y j)) u] with x hx
    change coherentCubeModeCoefficient b Λ h hΛ y j x • u x = coherentCubeModeMultiplier b Λ h hΛ y j u x at hx
    rw [← hx,inner_smul_right,inner_self_eq_norm_sq_to_K]
    dsimp only [ρ,residualElectronDensity]
    push_cast
    exact mul_comm _ _
  calc
    _ = ∫ x : Spatial.EuclideanSpace3, (ρ x:ℂ)*cutoffPacketPotential Λ hΛ v x := hR
    _ = (cv:ℂ)*(∫ x : Spatial.EuclideanSpace3, (ρ x:ℂ)*coherentCubeModeCoefficient b Λ h hΛ y j x) := by
      simp_rw [hpot]
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall (fun x => by ring)
    _ = _ := congrArg (fun z : ℂ => (cv:ℂ)*z) hinner.symm

/-- The pointwise classical potential on the original residual electron H¹
graph, exactly as the finite-mode packet interaction. -/
theorem coherentClassicalField_potential_eq_packet_modes
    (Λ h : ℝ) (hΛ : 0 < Λ)
    (b : HilbertBasis (Fin (momentumCubeModeCount Λ h hΛ) ⊕ J) ℂ OneBoson)
    (hb : ∀ j, b (Sum.inl j) = momentumCubeFiniteModes Λ h hΛ j)
    (e : HilbertBasis I ℂ (complementOccupationFock b))
    (H : ResidualElectronSobolevSpace (complementOccupationFock b))
    (y : Spatial.EuclideanSpace3) (z : Fin (momentumCubeModeCount Λ h hΛ) → ℂ) :
    -2*(⟪coherentClassicalField b (y,z),pekarPhysicalResidualDensityField e H⟫_ℂ).re =
      -2*cv*(∑ j : Fin (momentumCubeModeCount Λ h hΛ), z j *
        ⟪H.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1),coherentCubeModeMultiplier b Λ h hΛ y j
          (H.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))⟫_ℂ).re := by
  let D := pekarPhysicalResidualDensityField e H
  have hf : coherentClassicalField b (y,z) = ∑ j : Fin (momentumCubeModeCount Λ h hΛ),
      z j • (physicalFourierUnitary (H := ℂ)).symm (oneBosonModulation y (b (Sum.inl j))) := by
    simp only [coherentClassicalField,map_sum,map_smul]
  have hc : ⟪D,coherentClassicalField b (y,z)⟫_ℂ = (cv:ℂ)*
      ∑ j : Fin (momentumCubeModeCount Λ h hΛ), z j *
        ⟪H.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1),coherentCubeModeMultiplier b Λ h hΛ y j
          (H.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))⟫_ℂ := by
    dsimp only [D]
    rw [hf,inner_sum]
    simp_rw [inner_smul_right,coherentCubeMode_riesz_density_pairing Λ h hΛ b hb e H y]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hr : (⟪coherentClassicalField b (y,z),D⟫_ℂ).re = cv *
      (∑ j : Fin (momentumCubeModeCount Λ h hΛ), z j *
        ⟪H.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1),coherentCubeModeMultiplier b Λ h hΛ y j
          (H.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))⟫_ℂ).re := by
    calc
      _ = (⟪D,coherentClassicalField b (y,z)⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) _ _
      _ = _ := by rw [hc]; simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  change -2*(⟪coherentClassicalField b (y,z),D⟫_ℂ).re = _
  rw [hr]
  ring

end Spatial.Analysis

end
end

section

/-! The original annihilation pairing in actual electron finite-mode
coefficients, used to identify the projected coherent first moment. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Topology ENNReal
namespace Spatial.Bosons
variable {J : Type*} {d : ℕ}

theorem finiteModeNumberGraph_annihilation_coefficient
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (u : PhononNumberFormGraph)
    (j : Fin d) (p : Fin d → ℕ) :
    finiteModeFockFactorization b (ordinaryAnnihilationHalfMap (b (Sum.inl j)) u) p =
      (Real.sqrt (p j+1:ℕ):ℂ) • finiteModeFockFactorization b
        (numberDomainEmbedding (1/2) (by norm_num) u) (Function.update p j (p j+1)) := by
  apply (complementOccupationCoordinates b).injective
  apply lp.ext
  funext q
  simp only [map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  have h := finiteMode_annihilation_coefficient b j p q (numberHalfWeightedInput u)
  simpa only [finiteModeCoordinateUnitary_apply,finiteModeFockFactorization_coefficient,
    Nat.cast_add,Nat.cast_one,ordinaryAnnihilationHalfMap_apply,numberHalfWeightedInput] using h

private theorem finiteModeFockFactorization_cutoff_inner
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (N : ℕ) (u v : BosonicFockSpace)
    (hu : cutoff Sector N u = u) :
    (∑ p ∈ finiteModeHardOccupations d N,
      ⟪finiteModeFockFactorization b u p,finiteModeFockFactorization b v p⟫_ℂ) = ⟪u,v⟫_ℂ := by
  rw [← (finiteModeFockFactorization b).inner_map_map u v,lp.inner_eq_tsum]
  symm
  apply tsum_eq_sum
  intro p hp
  rw [finiteModeFockFactorization_eq_zero_of_cutoff b N u hu p hp,inner_zero_left]

end Spatial.Bosons
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*} {d : ℕ}

theorem finiteModeElectronCoefficient_cutoff_inner
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (N : ℕ) (Y Z : ElectronPhononSpace)
    (hY : (cutoff Sector N).compLpL 2 volume Y = Y) :
    (∑ p ∈ finiteModeHardOccupations d N,
      ⟪(finiteModeElectronCoefficientCLM b p).compLpL 2 volume Y,
        (finiteModeElectronCoefficientCLM b p).compLpL 2 volume Z⟫_ℂ) = ⟪Y,Z⟫_ℂ := by
  have hcY : ∀ᵐ x ∂volume, ∀ p : Fin d → ℕ,
      (finiteModeElectronCoefficientCLM b p).compLpL 2 volume Y x = finiteModeFockFactorization b (Y x) p :=
    ae_all_iff.mpr (fun p => (finiteModeElectronCoefficientCLM b p).coeFn_compLpL Y)
  have hcZ : ∀ᵐ x ∂volume, ∀ p : Fin d → ℕ,
      (finiteModeElectronCoefficientCLM b p).compLpL 2 volume Z x = finiteModeFockFactorization b (Z x) p :=
    ae_all_iff.mpr (fun p => (finiteModeElectronCoefficientCLM b p).coeFn_compLpL Z)
  have hs := (cutoff Sector N).coeFn_compLpL Y
  rw [hY] at hs
  simp_rw [L2.inner_def]
  rw [← integral_finsetSum _ (fun p _ => L2.integrable_inner (𝕜 := ℂ)
    ((finiteModeElectronCoefficientCLM b p).compLpL 2 volume Y)
    ((finiteModeElectronCoefficientCLM b p).compLpL 2 volume Z))]
  apply integral_congr_ae
  filter_upwards [hcY,hcZ,hs] with x hy hz hc
  simp_rw [hy,hz]
  exact finiteModeFockFactorization_cutoff_inner b N (Y x) (Z x) hc.symm

theorem finiteModeElectronCoefficient_multiplier
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (p : Fin d → ℕ)
    (c : Spatial.EuclideanSpace3 → ℂ) (hc : Measurable c) {C : ℝ}
    (hC : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3), ‖c x‖ ≤ C) (Y : ElectronPhononSpace) :
    (finiteModeElectronCoefficientCLM b p).compLpL 2 volume (boundedMultiplier c hc hC Y) =
      boundedMultiplier c hc hC ((finiteModeElectronCoefficientCLM b p).compLpL 2 volume Y) := by
  apply Lp.ext
  filter_upwards [(finiteModeElectronCoefficientCLM b p).coeFn_compLpL (boundedMultiplier c hc hC Y),
    boundedMultiplier_ae c hc hC Y,
    boundedMultiplier_ae c hc hC ((finiteModeElectronCoefficientCLM b p).compLpL 2 volume Y),
    (finiteModeElectronCoefficientCLM b p).coeFn_compLpL Y] with x ho hm hr hcY
  rw [ho,← hm,map_smul,← hr,hcY]

theorem finiteModeElectronNumberGraph_annihilation_coefficient
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (j : Fin d) (p : Fin d → ℕ) :
    (finiteModeElectronCoefficientCLM b p).compLpL 2 volume
      ((ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume U) =
      (Real.sqrt (p j+1:ℕ):ℂ) • (finiteModeElectronCoefficientCLM b (Function.update p j (p j+1))).compLpL 2 volume
        ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) := by
  apply Lp.ext
  filter_upwards [(finiteModeElectronCoefficientCLM b p).coeFn_compLpL
      ((ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume U),
    (ordinaryAnnihilationHalfMap (b (Sum.inl j))).coeFn_compLpL U,
    Lp.coeFn_smul (Real.sqrt (p j+1:ℕ):ℂ)
      ((finiteModeElectronCoefficientCLM b (Function.update p j (p j+1))).compLpL 2 volume
        ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U)),
    (finiteModeElectronCoefficientCLM b (Function.update p j (p j+1))).coeFn_compLpL
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U),
    (numberDomainEmbedding (1/2) (by norm_num)).coeFn_compLpL U] with x ho ha hs hc he
  simp only [Pi.smul_apply] at hs
  rw [ho,ha,hs,hc,he]
  exact finiteModeNumberGraph_annihilation_coefficient b (U x) j p

private theorem finiteModeElectronCoefficient_zero_of_cutoff
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (N : ℕ) (Y : ElectronPhononSpace)
    (hY : (cutoff Sector N).compLpL 2 volume Y = Y) (p : Fin d → ℕ)
    (hp : p ∉ finiteModeHardOccupations d N) :
    (finiteModeElectronCoefficientCLM b p).compLpL 2 volume Y = 0 := by
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  have hs := (cutoff Sector N).coeFn_compLpL Y
  rw [hY] at hs
  filter_upwards [hs,(finiteModeElectronCoefficientCLM b p).coeFn_compLpL Y] with x hc hpY
  rw [hpY]
  exact finiteModeFockFactorization_eq_zero_of_cutoff b N (Y x) hc.symm p hp

/-- Exact coherent first moment as the original electron annihilation pairing
with the given bounded scalar multiplier. This is the physical interaction
adapter, before summing the retained packet modes. -/
theorem finiteModeCoherentEvaluation_electron_annihilation_first_moment
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (hα : 0 < α) (N : ℕ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (hU : (cutoff Sector N).compLpL 2 volume
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) =
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U)
    (j : Fin d) (c : Spatial.EuclideanSpace3 → ℂ) (hc : Measurable c) {C : ℝ}
    (hC : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3), ‖c x‖ ≤ C) :
    Integrable (fun z : Fin d → ℂ => z j *
      ⟪(finiteModeCoherentEvaluationCLM b α z).compLpL 2 volume
          ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U),
        boundedMultiplier c hc hC ((finiteModeCoherentEvaluationCLM b α z).compLpL 2 volume
          ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U))⟫_ℂ) ∧
    ((α^2/Real.pi)^d:ℂ) * (∫ z : Fin d → ℂ, z j *
      ⟪(finiteModeCoherentEvaluationCLM b α z).compLpL 2 volume
          ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U),
        boundedMultiplier c hc hC ((finiteModeCoherentEvaluationCLM b α z).compLpL 2 volume
          ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U))⟫_ℂ) =
      (α:ℂ)⁻¹ * ⟪(numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U,
        boundedMultiplier c hc hC ((ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume U)⟫_ℂ := by
  classical
  let Y := (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U
  let A : Lp (complementOccupationFock b) 2 (volume : Measure Spatial.EuclideanSpace3) →L[ℂ]
      Lp (complementOccupationFock b) 2 (volume : Measure Spatial.EuclideanSpace3) := boundedMultiplier c hc hC
  let B : ElectronPhononSpace →L[ℂ] ElectronPhononSpace := boundedMultiplier c hc hC
  have hm := finiteModeElectronCoefficient_cutoff_inner b N Y
    (B ((ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume U)) hU
  dsimp only [B] at hm
  simp_rw [finiteModeElectronCoefficient_multiplier,
    finiteModeElectronNumberGraph_annihilation_coefficient,map_smul,inner_smul_right] at hm
  have hf := finiteModeCoherentEvaluation_electron_operator_first_moment b α hα N Y hU j A
  refine ⟨hf.1,hf.2.trans ?_⟩
  apply congrArg (fun r : ℂ => (α:ℂ)⁻¹*r)
  calc
    _ = ∑ r ∈ finiteModeHardOccupations d N, (Real.sqrt (r j+1:ℕ):ℂ) *
        ⟪(finiteModeElectronCoefficientCLM b r).compLpL 2 volume Y,
          A ((finiteModeElectronCoefficientCLM b (Function.update r j (r j+1))).compLpL 2 volume Y)⟫_ℂ := by
      apply Finset.sum_congr rfl
      intro r hr
      by_cases hh : Function.update r j (r j+1) ∈ finiteModeHardOccupations d N
      · simp only [ite_eq_left hh]
      · have hz := finiteModeElectronCoefficient_zero_of_cutoff b N Y hU (Function.update r j (r j+1)) hh
        simp only [ite_eq_right hh,hz,map_zero,inner_zero_right,mul_zero]
    _ = _ := hm

end Spatial.Analysis

end
end
