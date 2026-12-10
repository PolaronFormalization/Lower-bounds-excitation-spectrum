import StrongCoupling.Spatial.Coordinates.Fourier
import ExcitationLowerBound.Coherent.Measure.FiniteModeElectronGraph
import ExcitationLowerBound.Electron.Localization.ElectronLocalizationProjectedField
import StrongCoupling.Analysis.Riesz.Coulomb
import StrongCoupling.Analysis.Riesz.DensityApproximation
import StrongCoupling.Analysis.Riesz.Duality
import StrongCoupling.Analysis.Riesz.Interpolation
import StrongCoupling.Analysis.Riesz.MultiplierLimit
import StrongCoupling.Analysis.Riesz.Polarization
import StrongCoupling.Analysis.Riesz.RealTest
import StrongCoupling.Analysis.Riesz.Tests
import StrongCoupling.Analysis.Riesz.Transform
import StrongCoupling.Analysis.Sobolev.FirstOrder
import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Classical.Functional.Continuity
import StrongCoupling.Spatial.Analysis.SmoothTestDensity

/-!
# Pekar Physical Residual Density Field
-/

section

/-! The physical cutoff packet potential and compact-test Riesz pairing.
This isolates the Fourier/density interface required by the coherent budget. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Topology ENNReal NNReal
namespace Spatial.Analysis
local notation "cv" => dilationAmplitude (2*Real.pi)
private lemma sixFifths_coe : ((6/5:ℝ≥0):ℝ≥0∞) = (6/5:ℝ≥0∞) := by
  rw [ENNReal.coe_div (by norm_num : (5:ℝ≥0) ≠ 0)]
  norm_num
private local instance : Fact (1 ≤ (6/5:ℝ≥0∞)) := ⟨by
  rw [← sixFifths_coe]
  exact_mod_cast (show (1:ℝ≥0) ≤ 6/5 by
    exact_mod_cast (show (1:ℝ) ≤ 6/5 by norm_num))⟩

/-- The existing dual Riesz extension has its actual inverse-radius Fourier
representative on the original compact tests. -/
theorem rieszDualTest_inner_inverseFourier (φ : StrongCoupling.Analysis.Sobolev.Test) (χ : Spatial.OnePhonon) :
    ⟪StrongCoupling.Analysis.Riesz.dualSobolevOperator (StrongCoupling.Analysis.Sobolev.Test.toLp (6/5) φ),
      (physicalFourierUnitary (H := ℂ)).symm χ⟫_ℂ =
      ∫ k : Spatial.EuclideanSpace3, star (StrongCoupling.Analysis.Riesz.inverseRadiusFourierTest φ k)*χ k := by
  have hφ : MemLp (StrongCoupling.Analysis.Riesz.inverseRadiusFourierTest φ) 2 volume := StrongCoupling.Analysis.Riesz.memLp_inverse_radius_physicalFourier_test φ
  have hf : physicalFourierUnitary (StrongCoupling.Analysis.Riesz.dualSobolevOperator (StrongCoupling.Analysis.Sobolev.Test.toLp (6/5) φ)) =
      hφ.toLp (StrongCoupling.Analysis.Riesz.inverseRadiusFourierTest φ) := by
    rw [StrongCoupling.Analysis.Riesz.dualSobolevOperator_test]
    unfold StrongCoupling.Analysis.Riesz.testConvolutionLp
    rw [Spatial.Coordinates.physicalFourier_eq]
    exact LinearIsometryEquiv.apply_symm_apply _ _
  rw [← (physicalFourierUnitary (H := ℂ)).inner_map_map,LinearIsometryEquiv.apply_symm_apply,hf,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hφ.coeFn_toLp] with k hk
  simp only [RCLike.inner_apply,hk,starRingEnd_apply]
  ring

def cutoffPacketPotential (Λ : ℝ) (hΛ : 0 < Λ) (χ : Spatial.OnePhonon)
    (x : Spatial.EuclideanSpace3) : ℂ :=
  (cv : ℂ)*⟪momentumCubeCutoffPacket Λ hΛ x,χ⟫_ℂ

theorem cutoffPacketPotential_continuous (Λ : ℝ) (hΛ : 0 < Λ) (χ : Spatial.OnePhonon) :
    Continuous (cutoffPacketPotential Λ hΛ χ) := by
  have hp : Continuous (momentumCubeCutoffPacket Λ hΛ) :=
    (phaseAt_continuous (SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ)).congr
      (fun x => (momentumCubeCutoffPacket_eq_phaseAt Λ hΛ x).symm)
  exact continuous_const.mul (Continuous.inner (𝕜 := ℂ) hp continuous_const)

theorem cutoffPacketPotential_norm_le (Λ : ℝ) (hΛ : 0 < Λ) (χ : Spatial.OnePhonon)
    (x : Spatial.EuclideanSpace3) :
    ‖cutoffPacketPotential Λ hΛ χ x‖ ≤ |cv| *‖SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ‖*‖χ‖ := by
  unfold cutoffPacketPotential
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hi := norm_inner_le_norm (𝕜 := ℂ) (momentumCubeCutoffPacket Λ hΛ x) χ
  have hp : ‖momentumCubeCutoffPacket Λ hΛ x‖ = ‖SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ‖ := by
    rw [momentumCubeCutoffPacket_eq_phaseAt]
    exact phaseAt_norm _ _
  rw [hp] at hi
  exact (mul_le_mul_of_nonneg_left hi (abs_nonneg cv)).trans_eq (mul_assoc _ _ _).symm

/-- The only weighted Fourier product used in the packet inversion is L¹,
by the existing L² inner-product integrability theorem. -/
theorem integrable_cutoff_times_mode (Λ : ℝ) (hΛ : 0 < Λ) (χ : Spatial.OnePhonon) :
    Integrable (fun k : Spatial.EuclideanSpace3 => (SpatialInteraction.Model.cutoff 1 Λ k:ℂ)*χ k) := by
  have hi := L2.integrable_inner (𝕜 := ℂ) (SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ) χ
  apply hi.congr
  filter_upwards [SpatialInteraction.Model.cutoffL2_ae 1 Λ (by norm_num) hΛ] with k hk
  simp [RCLike.inner_apply,hk,mul_comm]

theorem cutoffPacketPotential_eq_integral (Λ : ℝ) (hΛ : 0 < Λ) (χ : Spatial.OnePhonon)
    (x : Spatial.EuclideanSpace3) :
    cutoffPacketPotential Λ hΛ χ x = (cv:ℂ) * (∫ k : Spatial.EuclideanSpace3,
      star (physicalPhase k x) * ((SpatialInteraction.Model.cutoff 1 Λ k:ℂ)*χ k)) := by
  rw [cutoffPacketPotential,L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [momentumCubeCutoffPacket_ae Λ hΛ x] with k hk
  simp [RCLike.inner_apply,hk,mul_assoc,mul_comm,mul_left_comm]

/-- The precise band support condition needed at the Fourier pairing step;
its verification for the literal cube modes is elementary from their cutoff. -/
theorem rieszDualTest_inner_cutoff (φ : StrongCoupling.Analysis.Sobolev.Test) (Λ : ℝ) (hΛ : 0 < Λ)
    (χ : Spatial.OnePhonon)
    (hχ : ∀ᵐ k ∂(volume : Measure Spatial.EuclideanSpace3),
      ((‖k‖⁻¹:ℝ):ℂ)*χ k = (SpatialInteraction.Model.cutoff 1 Λ k:ℂ)*χ k) :
    ⟪StrongCoupling.Analysis.Riesz.dualSobolevOperator (StrongCoupling.Analysis.Sobolev.Test.toLp (6/5) φ),
      (physicalFourierUnitary (H := ℂ)).symm χ⟫_ℂ =
      ∫ k : Spatial.EuclideanSpace3, star (physicalFourierIntegral φ.val k) *
        ((SpatialInteraction.Model.cutoff 1 Λ k:ℂ)*χ k) := by
  rw [rieszDualTest_inner_inverseFourier φ χ]
  apply integral_congr_ae
  filter_upwards [hχ] with k hk
  simp only [StrongCoupling.Analysis.Riesz.inverseRadiusFourierTest,RCLike.real_smul_eq_coe_mul (K := ℂ)]
  have he : MathPhys.L2.fourierIntegral φ.val k = physicalFourierIntegral φ.val k := by
    have hc : MathPhys.L2.dilationAmplitude Spatial.EuclideanSpace3 (2 * Real.pi) =
        dilationAmplitude (2 * Real.pi) := StrongCoupling.Hamiltonian.fourierConstant_eq
    simp only [MathPhys.L2.fourierIntegral,physicalFourierIntegral,MathPhys.L2.fourierPhase,
      physicalPhase,Complex.ofReal_neg,hc]
  rw [he, star_mul]
  simp only [Complex.star_def]
  have hs : starRingEnd ℂ (((‖k‖⁻¹:ℝ):ℂ)) = ((‖k‖⁻¹:ℝ):ℂ) := by
    exact Complex.conj_ofReal _
  calc
    _ = starRingEnd ℂ (physicalFourierIntegral φ.val k) * ((‖k‖⁻¹:ℝ):ℂ) * χ k :=
      congrArg (fun z : ℂ => starRingEnd ℂ (physicalFourierIntegral φ.val k)*z*χ k) hs
    _ = starRingEnd ℂ (physicalFourierIntegral φ.val k) * (((‖k‖⁻¹:ℝ):ℂ)*χ k) := by ring
    _ = _ := congrArg (fun z : ℂ => starRingEnd ℂ (physicalFourierIntegral φ.val k)*z) hk

/-- Ordinary, absolutely justified compact-test Fourier inversion of the
bounded cutoff packet. No pointwise Fourier inversion of arbitrary L² data. -/
theorem cutoffPacketPotential_test_pairing (φ : StrongCoupling.Analysis.Sobolev.Test) (Λ : ℝ) (hΛ : 0 < Λ)
    (χ : Spatial.OnePhonon) :
    (∫ x : Spatial.EuclideanSpace3, starRingEnd ℂ (φ.val x)*cutoffPacketPotential Λ hΛ χ x) =
      ∫ k : Spatial.EuclideanSpace3, starRingEnd ℂ (physicalFourierIntegral φ.val k) *
        ((SpatialInteraction.Model.cutoff 1 Λ k:ℂ)*χ k) := by
  let g (k : Spatial.EuclideanSpace3) : ℂ := (SpatialInteraction.Model.cutoff 1 Λ k:ℂ)*χ k
  let H (p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3) : ℂ :=
    starRingEnd ℂ (φ.val p.1)*starRingEnd ℂ (physicalPhase p.2 p.1)*g p.2
  have hg : Integrable g := integrable_cutoff_times_mode Λ hΛ χ
  have hgM : Measurable g :=
    (Complex.continuous_ofReal.measurable.comp (SpatialInteraction.Model.cutoff_measurable 1 Λ)).mul
      (Lp.stronglyMeasurable χ).measurable
  have hp : Continuous (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 => physicalPhase p.2 p.1) := by
    unfold physicalPhase
    fun_prop
  have hH : Measurable H :=
    ((Complex.continuous_conj.measurable.comp (φ.val.continuous.measurable.comp measurable_fst)).mul
      (Complex.continuous_conj.measurable.comp hp.measurable)).mul (hgM.comp measurable_snd)
  have hmajor : Integrable (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      ‖φ.val p.1‖*‖g p.2‖) ((volume : Measure Spatial.EuclideanSpace3).prod volume) :=
    φ.val.integrable.norm.mul_prod hg.norm
  have hi : Integrable H ((volume : Measure Spatial.EuclideanSpace3).prod volume) := by
    apply hmajor.mono' hH.aestronglyMeasurable
    exact Eventually.of_forall (fun p => by
      simp only [H,norm_mul,RCLike.norm_conj,physicalPhase_norm,mul_one]
      exact le_rfl)
  have hcv : starRingEnd ℂ (cv:ℂ) = (cv:ℂ) := Complex.conj_ofReal _
  have hFT (k : Spatial.EuclideanSpace3) : starRingEnd ℂ (physicalFourierIntegral φ.val k) =
      (cv:ℂ)*(∫ x : Spatial.EuclideanSpace3, starRingEnd ℂ (φ.val x)*starRingEnd ℂ (physicalPhase k x)) := by
    have ht : (∫ x : Spatial.EuclideanSpace3, starRingEnd ℂ (physicalPhase k x*φ.val x)) =
        starRingEnd ℂ (∫ x : Spatial.EuclideanSpace3, physicalPhase k x*φ.val x) := integral_conj
    change starRingEnd ℂ ((cv:ℂ)*(∫ x : Spatial.EuclideanSpace3, physicalPhase k x*φ.val x)) = _
    rw [map_mul]
    calc
      _ = (cv:ℂ)*starRingEnd ℂ (∫ x : Spatial.EuclideanSpace3, physicalPhase k x*φ.val x) :=
        congrArg (fun z : ℂ => z*starRingEnd ℂ (∫ x : Spatial.EuclideanSpace3, physicalPhase k x*φ.val x)) hcv
      _ = (cv:ℂ)*(∫ x : Spatial.EuclideanSpace3, starRingEnd ℂ (physicalPhase k x*φ.val x)) :=
        congrArg (fun z : ℂ => (cv:ℂ)*z) ht.symm
      _ = _ := by
        congr 1
        apply integral_congr_ae
        exact Eventually.of_forall (fun x => by dsimp only; rw [map_mul]; ring)
  have hx (x : Spatial.EuclideanSpace3) : starRingEnd ℂ (φ.val x)*cutoffPacketPotential Λ hΛ χ x =
      (cv:ℂ)*(∫ k : Spatial.EuclideanSpace3, H (x,k)) := by
    rw [cutoffPacketPotential_eq_integral]
    change starRingEnd ℂ (φ.val x)*((cv:ℂ)*(∫ k : Spatial.EuclideanSpace3,
      starRingEnd ℂ (physicalPhase k x)*g k)) = _
    calc
      _ = (cv:ℂ)*(starRingEnd ℂ (φ.val x)*(∫ k : Spatial.EuclideanSpace3,
          starRingEnd ℂ (physicalPhase k x)*g k)) := by ring
      _ = (cv:ℂ)*(∫ k : Spatial.EuclideanSpace3, starRingEnd ℂ (φ.val x)*
          (starRingEnd ℂ (physicalPhase k x)*g k)) := by rw [integral_const_mul]
      _ = _ := by
        congr 1
        apply integral_congr_ae
        exact Eventually.of_forall (fun k => by dsimp only [H]; ring)
  have hk (k : Spatial.EuclideanSpace3) : (cv:ℂ)*(∫ x : Spatial.EuclideanSpace3, H (x,k)) =
      starRingEnd ℂ (physicalFourierIntegral φ.val k)*g k := by
    calc
      _ = (cv:ℂ)*((∫ x : Spatial.EuclideanSpace3,
          starRingEnd ℂ (φ.val x)*starRingEnd ℂ (physicalPhase k x))*g k) := by
        dsimp only [H]
        rw [integral_mul_const]
      _ = ((cv:ℂ)*(∫ x : Spatial.EuclideanSpace3,
          starRingEnd ℂ (φ.val x)*starRingEnd ℂ (physicalPhase k x)))*g k := by ring
      _ = _ := congrArg (fun z : ℂ => z*g k) (hFT k).symm
  calc
    _ = ∫ x : Spatial.EuclideanSpace3, (cv:ℂ)*(∫ k : Spatial.EuclideanSpace3, H (x,k)) :=
      integral_congr_ae (Eventually.of_forall hx)
    _ = (cv:ℂ)*(∫ x : Spatial.EuclideanSpace3, ∫ k : Spatial.EuclideanSpace3, H (x,k)) := integral_const_mul _ _
    _ = (cv:ℂ)*(∫ k : Spatial.EuclideanSpace3, ∫ x : Spatial.EuclideanSpace3, H (x,k)) :=
      congrArg (fun z : ℂ => (cv:ℂ)*z) (integral_integral_swap (f := fun x k => H (x,k)) hi)
    _ = ∫ k : Spatial.EuclideanSpace3, (cv:ℂ)*(∫ x : Spatial.EuclideanSpace3, H (x,k)) :=
      (integral_const_mul _ _).symm
    _ = _ := integral_congr_ae (Eventually.of_forall hk)

theorem rieszDualTest_inner_eq_packet (φ : StrongCoupling.Analysis.Sobolev.Test) (Λ : ℝ) (hΛ : 0 < Λ)
    (χ : Spatial.OnePhonon)
    (hχ : ∀ᵐ k ∂(volume : Measure Spatial.EuclideanSpace3),
      ((‖k‖⁻¹:ℝ):ℂ)*χ k = (SpatialInteraction.Model.cutoff 1 Λ k:ℂ)*χ k) :
    ⟪StrongCoupling.Analysis.Riesz.dualSobolevOperator (StrongCoupling.Analysis.Sobolev.Test.toLp (6/5) φ),
      (physicalFourierUnitary (H := ℂ)).symm χ⟫_ℂ =
      ∫ x : Spatial.EuclideanSpace3, starRingEnd ℂ (φ.val x)*cutoffPacketPotential Λ hΛ χ x :=
  (rieszDualTest_inner_cutoff φ Λ hΛ χ hχ).trans (cutoffPacketPotential_test_pairing φ Λ hΛ χ).symm

/-- Literal cube modes satisfy the Fourier cutoff condition used above. -/
theorem momentumCubePhasedWeight_cutoff_pairing_condition
    (Λ h : ℝ) (hΛ : 0 < Λ) (y : Spatial.EuclideanSpace3) (a : Fin 3 → ℤ) :
    ∀ᵐ k ∂(volume : Measure Spatial.EuclideanSpace3),
      ((‖k‖⁻¹:ℝ):ℂ)*momentumCubePhasedWeight Λ h hΛ y a k =
        (SpatialInteraction.Model.cutoff 1 Λ k:ℂ)*momentumCubePhasedWeight Λ h hΛ y a k := by
  have hw (k : Spatial.EuclideanSpace3) : (‖k‖⁻¹:ℝ)*SpatialInteraction.Model.cutoff 1 Λ k =
      SpatialInteraction.Model.cutoff 1 Λ k*SpatialInteraction.Model.cutoff 1 Λ k := by
    unfold SpatialInteraction.Model.cutoff SpatialInteraction.Model.v
    split_ifs <;> simp [div_eq_mul_inv]
  filter_upwards [momentumCubePhasedWeight_ae Λ h hΛ y a] with k hk
  rw [hk]
  by_cases hcell : k ∈ momentumCubeCell h a
  · rw [Set.indicator_of_mem hcell]
    have hκ : (((‖k‖⁻¹:ℝ):ℂ)*(SpatialInteraction.Model.cutoff 1 Λ k:ℂ)) =
        (SpatialInteraction.Model.cutoff 1 Λ k:ℂ)*(SpatialInteraction.Model.cutoff 1 Λ k:ℂ) := by exact_mod_cast hw k
    calc
      _ = (physicalPhase k y*(((momentumCubeWeightNorm Λ h hΛ a)⁻¹:ℝ):ℂ))*
          (((‖k‖⁻¹:ℝ):ℂ)*(SpatialInteraction.Model.cutoff 1 Λ k:ℂ)) := by ring
      _ = _ := by rw [hκ]; ring
  · simp only [Set.indicator_of_notMem hcell,mul_zero]

private theorem cutoffPacketDensity_integrable (Λ : ℝ) (hΛ : 0 < Λ) (χ : Spatial.OnePhonon)
    (u : Lp ℂ 1 (volume : Measure Spatial.EuclideanSpace3)) :
    Integrable (fun x : Spatial.EuclideanSpace3 => u x*cutoffPacketPotential Λ hΛ χ x) :=
  (memLp_one_iff_integrable.mp (Lp.memLp u)).mul_bdd
    (cutoffPacketPotential_continuous Λ hΛ χ).aestronglyMeasurable
    (Eventually.of_forall (cutoffPacketPotential_norm_le Λ hΛ χ))

/-- Only the concrete bounded packet-density functional needed for the
simultaneous L1/L^(6/5) approximation step. -/
private def cutoffPacketDensityFunctional (Λ : ℝ) (hΛ : 0 < Λ) (χ : Spatial.OnePhonon) :
    Lp ℂ 1 (volume : Measure Spatial.EuclideanSpace3) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u => ∫ x : Spatial.EuclideanSpace3, u x*cutoffPacketPotential Λ hΛ χ x
      map_add' := fun u v => by
        rw [← integral_add (cutoffPacketDensity_integrable Λ hΛ χ u) (cutoffPacketDensity_integrable Λ hΛ χ v)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add u v] with x hx
        rw [hx]
        simp only [Pi.add_apply]
        ring
      map_smul' := fun c u => by
        change (∫ x : Spatial.EuclideanSpace3, (c • u) x*cutoffPacketPotential Λ hΛ χ x) =
          c*(∫ x : Spatial.EuclideanSpace3, u x*cutoffPacketPotential Λ hΛ χ x)
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c u] with x hx
        simp only [Pi.smul_apply,smul_eq_mul] at hx
        rw [hx]
        ring }
    (|cv| * ‖SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ‖*‖χ‖)
    (fun u => by
      change ‖∫ x : Spatial.EuclideanSpace3, u x*cutoffPacketPotential Λ hΛ χ x‖ ≤ _
      calc
        _ ≤ ∫ x : Spatial.EuclideanSpace3,
            (|cv| * ‖SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ‖*‖χ‖)*‖u x‖ := by
          apply norm_integral_le_of_norm_le ((memLp_one_iff_integrable.mp (Lp.memLp u)).norm.const_mul _)
          exact Eventually.of_forall (fun x => by
            rw [norm_mul]
            exact (mul_le_mul_of_nonneg_left (cutoffPacketPotential_norm_le Λ hΛ χ x) (norm_nonneg _)).trans_eq (mul_comm _ _))
        _ = _ := by rw [integral_const_mul,← L1.norm_eq_integral_norm u])

/-- The physical Riesz-density pairing with a retained Fourier mode is the
actual bounded packet pairing. Density approximation and both limiting
arguments are proved, not supplied as additional hypotheses. -/
theorem rieszRealDensity_inner_eq_cutoffPacketPotential
    (ρ : Spatial.EuclideanSpace3 → ℝ) (h1 : MemLp ρ 1 volume) (h3 : MemLp ρ 3 volume)
    (Λ : ℝ) (hΛ : 0 < Λ) (χ : Spatial.OnePhonon)
    (hχ : ∀ᵐ k ∂(volume : Measure Spatial.EuclideanSpace3),
      ((‖k‖⁻¹:ℝ):ℂ)*χ k = (SpatialInteraction.Model.cutoff 1 Λ k:ℂ)*χ k) :
    ⟪StrongCoupling.Analysis.Riesz.densityValue ρ h1 h3,(physicalFourierUnitary (H := ℂ)).symm χ⟫_ℂ =
      ∫ x : Spatial.EuclideanSpace3, (ρ x:ℂ)*cutoffPacketPotential Λ hΛ χ x := by
  obtain ⟨f,hreal,hc1,hc3,hc6⟩ := StrongCoupling.Analysis.Riesz.exists_real_coulombDensity_approximation ρ h1 h3
  let ρ1 := h1.ofReal (K := ℂ) |>.toLp (fun x => (ρ x:ℂ))
  let ρ6 := (StrongCoupling.Analysis.Riesz.memLp_sixFifths_of_one_three h1 h3).ofReal (K := ℂ) |>.toLp (fun x => (ρ x:ℂ))
  let B := cutoffPacketDensityFunctional Λ hΛ χ
  have hlc : Continuous (fun g : Lp ℂ (6/5) (volume : Measure Spatial.EuclideanSpace3) =>
      ⟪StrongCoupling.Analysis.Riesz.dualSobolevOperator g,(physicalFourierUnitary (H := ℂ)).symm χ⟫_ℂ) :=
    Continuous.inner (𝕜 := ℂ) StrongCoupling.Analysis.Riesz.dualSobolevOperator.continuous continuous_const
  have hl := (hlc.tendsto ρ6).comp hc6
  have hr := (B.continuous.tendsto ρ1).comp hc1
  have he (n : ℕ) :
      ⟪StrongCoupling.Analysis.Riesz.dualSobolevOperator (StrongCoupling.Analysis.Sobolev.Test.toLp (6/5) (f n)),
        (physicalFourierUnitary (H := ℂ)).symm χ⟫_ℂ = B (StrongCoupling.Analysis.Sobolev.Test.toLp 1 (f n)) := by
    rw [rieszDualTest_inner_eq_packet (f n) Λ hΛ χ hχ]
    change (∫ x : Spatial.EuclideanSpace3, starRingEnd ℂ ((f n).val x)*cutoffPacketPotential Λ hΛ χ x) =
      ∫ x : Spatial.EuclideanSpace3, (StrongCoupling.Analysis.Sobolev.Test.toLp 1 (f n)) x*cutoffPacketPotential Λ hΛ χ x
    apply integral_congr_ae
    filter_upwards [StrongCoupling.Analysis.Sobolev.Test.toLp_ae 1 (f n)] with x hx
    rw [hx]
    have hs : starRingEnd ℂ ((f n).val x) = (f n).val x := by
      apply Complex.ext
      · rfl
      · change -((f n).val x).im = ((f n).val x).im
        rw [hreal n x]
        ring
    exact congrArg (fun z : ℂ => z*cutoffPacketPotential Λ hΛ χ x) hs
  have heq : (fun n => ⟪StrongCoupling.Analysis.Riesz.dualSobolevOperator (StrongCoupling.Analysis.Sobolev.Test.toLp (6/5) (f n)),
      (physicalFourierUnitary (H := ℂ)).symm χ⟫_ℂ) = (fun n => B (StrongCoupling.Analysis.Sobolev.Test.toLp 1 (f n))) := funext he
  simp only [Function.comp_def] at hl hr
  rw [heq] at hl
  have hv := tendsto_nhds_unique hl hr
  change ⟪StrongCoupling.Analysis.Riesz.densityValue ρ h1 h3,(physicalFourierUnitary (H := ℂ)).symm χ⟫_ℂ = B ρ1 at hv
  refine hv.trans ?_
  change (∫ x : Spatial.EuclideanSpace3, ρ1 x*cutoffPacketPotential Λ hΛ χ x) = _
  apply integral_congr_ae
  filter_upwards [(h1.ofReal (K := ℂ)).coeFn_toLp] with x hx
  change ρ1 x = (ρ x:ℂ) at hx
  rw [hx]

end Spatial.Analysis

end
end

section

/-! The physical residual H¹ density field and its required continuity.
This transports the existing scalar-coordinate estimates, without a new
analytic inequality or a preassigned coordinate-decomposition premise. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Topology
namespace Spatial.Analysis
variable {I R : Type*} [Countable I] [NormedAddCommGroup R]
  [InnerProductSpace ℂ R] [CompleteSpace R]

def residualElectronGraphCoordinates (b : HilbertBasis I ℂ R) (G : ResidualElectronSobolevSpace R) :
    lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2 :=
  Classical.choose ((residualElectronWeakGraph_iff_coordinates b (fun β => G.val β)).mp
    ((mem_residualElectronSobolevGraph G.val).mp G.property))

theorem residualElectronGraphCoordinates_component (b : HilbertBasis I ℂ R)
    (G : ResidualElectronSobolevSpace R) (β : StrongCoupling.Analysis.Sobolev.MultiIndex 1) :
    pekarResidualGraphComponent b.orthonormal (residualElectronGraphCoordinates b G) β = G.val β :=
  Classical.choose_spec ((residualElectronWeakGraph_iff_coordinates b (fun β => G.val β)).mp
    ((mem_residualElectronSobolevGraph G.val).mp G.property)) β

theorem residualElectronGraphCoordinates_norm (b : HilbertBasis I ℂ R)
    (G : ResidualElectronSobolevSpace R) : ‖residualElectronGraphCoordinates b G‖ = ‖G‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [pekarResidualSobolev_norm_sq,residualElectronSobolevSpace_norm_sq,StrongCoupling.Analysis.Sobolev.sum_firstOrderIndex]
  rw [← pekarResidualGraphComponent_mass b.orthonormal,← pekarResidualGraphComponent_kinetic b.orthonormal]
  simp_rw [residualElectronGraphCoordinates_component]

def pekarPhysicalResidualDensityField (b : HilbertBasis I ℂ R)
    (G : ResidualElectronSobolevSpace R) : Spatial.OnePhonon :=
  pekarResidualDensityField (residualElectronGraphCoordinates b G)

/-- Exact density of the original physical zeroth graph component. -/
theorem pekarPhysicalResidualDensityField_eq_riesz (b : HilbertBasis I ℂ R)
    (G : ResidualElectronSobolevSpace R) :
    ∃ h1 : MemLp (residualElectronDensity (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))) 1 volume,
    ∃ h3 : MemLp (residualElectronDensity (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))) 3 volume,
      pekarPhysicalResidualDensityField b G =
        StrongCoupling.Analysis.Riesz.densityValue (residualElectronDensity (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))) h1 h3 := by
  let u := residualElectronGraphCoordinates b G
  have hd : residualElectronDensity (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) =ᵐ[volume] pekarResidualDensity u := by
    filter_upwards [pekarResidualGraphComponent_zero_ae b u,
      pekarResidualVector_norm_sq_ae b.orthonormal u] with x hz hn
    unfold residualElectronDensity
    rw [← residualElectronGraphCoordinates_component b G (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1),hz,hn]
  have h1 := MemLp.ae_eq hd.symm (pekarResidualDensity_memLp_one u)
  have h3 := MemLp.ae_eq hd.symm (pekarResidualDensity_memLp_three u)
  refine ⟨h1,h3,?_⟩
  change pekarResidualDensityField u = _
  rw [← pekarResidualDensityField_eq_riesz u]
  unfold StrongCoupling.Analysis.Riesz.densityValue
  apply congrArg StrongCoupling.Analysis.Riesz.dualSobolevOperator
  apply Lp.ext
  filter_upwards [((StrongCoupling.Analysis.Riesz.memLp_sixFifths_of_one_three (pekarResidualDensity_memLp_one u)
      (pekarResidualDensity_memLp_three u)).ofReal (K := ℂ)).coeFn_toLp,
    ((StrongCoupling.Analysis.Riesz.memLp_sixFifths_of_one_three h1 h3).ofReal (K := ℂ)).coeFn_toLp,hd] with x hu hv hx
  exact hu.trans ((congrArg (fun r : ℝ => (r:ℂ)) hx).symm.trans hv.symm)

/-- The required continuity bound keeps the actual physical L² difference. -/
theorem pekarPhysicalResidualDensityField_sub_norm_le (b : HilbertBasis I ℂ R)
    (G H : ResidualElectronSobolevSpace R) :
    ‖pekarPhysicalResidualDensityField b G-pekarPhysicalResidualDensityField b H‖ ≤
      StrongCoupling.Pekar.densityMapConstant*(‖G‖+‖H‖)*
        ‖G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)-H.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖ := by
  have h := pekarResidualDensityField_sub_norm_le_physical b
    (residualElectronGraphCoordinates b G) (residualElectronGraphCoordinates b H)
  simpa only [pekarPhysicalResidualDensityField,residualElectronGraphCoordinates_norm,
    residualElectronGraphCoordinates_component] using h

theorem continuous_pekarPhysicalResidualDensityField (b : HilbertBasis I ℂ R) :
    Continuous (pekarPhysicalResidualDensityField b) := by
  apply continuous_iff_continuousAt.mpr
  intro G
  change Tendsto (pekarPhysicalResidualDensityField b) (𝓝 G) (𝓝 (pekarPhysicalResidualDensityField b G))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hc := ((residualElectronComponentCLM (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)).continuous.tendsto G).sub
    (tendsto_const_nhds (x := G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)))
  have hn : Tendsto (fun H : ResidualElectronSobolevSpace R =>
      ‖H.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)-G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖) (𝓝 G) (𝓝 (0:ℝ)) := by
    change Tendsto (fun H : ResidualElectronSobolevSpace R =>
      H.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)-G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) (𝓝 G)
      (𝓝 (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)-G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))) at hc
    simpa only [sub_self,norm_zero] using hc.norm
  have hm := (((continuous_norm.tendsto G).add (tendsto_const_nhds (x := ‖G‖))).const_mul StrongCoupling.Pekar.densityMapConstant).mul hn
  have hm' : Tendsto (fun H : ResidualElectronSobolevSpace R =>
      StrongCoupling.Pekar.densityMapConstant*(‖H‖+‖G‖)*‖H.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)-G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖)
      (𝓝 G) (𝓝 (0:ℝ)) := by simpa only [mul_zero] using hm
  exact squeeze_zero (fun _ => norm_nonneg _) (fun H => pekarPhysicalResidualDensityField_sub_norm_le b H G) hm'

end Spatial.Analysis

end
end
