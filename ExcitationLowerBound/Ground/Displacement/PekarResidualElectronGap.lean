import ExcitationLowerBound.Center.Geometry.SmoothRieszDensityIdentification
import ExcitationLowerBound.Coherent.Measure.PhysicalElectronSobolevGraph
import ExcitationLowerBound.Electron.Localization.ElectronLocalizationFormNormIntegral
import ExcitationLowerBound.Ground.Displacement.PhysicalEnergyWindowKinetic
import ExcitationLowerBound.Ground.Preparation.PhysicalSingularInteractionDecay
import StrongCoupling.Analysis.Sobolev.Embedding
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Classical.Electron.Gap
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Classical.Functional.Virial
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Basic

/-!
# Pekar Residual Electron Gap
-/

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- Gradient norm on the original vector-valued weak H1 graph. -/
def residualElectronGradientNorm (G : ResidualElectronSobolevSpace BosonicFockSpace) : ℝ :=
  Real.sqrt (∑ j : Fin 3, ‖G.val (StrongCoupling.Analysis.Sobolev.firstIndex j)‖ ^ 2)

/-- The actual form state has a genuine weak derivative graph, whose gradient
norm equals its original radial kinetic norm exactly. -/
theorem exists_freeForm_electronGradient (u : FreeFormDomain) :
    ∃ G : ResidualElectronSobolevSpace BosonicFockSpace,
      G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) = u.val ∧
      residualElectronGradientNorm G =
        ‖freeMomentumModulus ⟨u.val, freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖ := by
  obtain ⟨G, hzero, hder⟩ := exists_freeForm_electronSobolevGraph u
  refine ⟨G, hzero, ?_⟩
  have hg (j : Fin 3) : (u.val, (-Complex.I) • G.val (StrongCoupling.Analysis.Sobolev.firstIndex j)) ∈
      (momentumOperator (H := BosonicFockSpace) j).graph := by
    obtain ⟨hj, he⟩ := hder j
    rw [he]
    simpa only [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] using
      (momentumOperator (H := BosonicFockSpace) j).mem_graph ⟨u.val, hj⟩
  have hn := freeMomentumModulus_norm_sq_of_coordinate_graph u.val
    (freeForm_momentum_mem (show freeFormOperator.domain from u))
    (fun j => G.val (StrongCoupling.Analysis.Sobolev.firstIndex j)) hg
  unfold residualElectronGradientNorm
  rw [← hn, Real.sqrt_sq (norm_nonneg _)]

/-- Constant photon displacement preserves the exact weak gradient norm. -/
theorem residualElectronGradientNorm_frame (f : OneBoson)
    (G : ResidualElectronSobolevSpace BosonicFockSpace) :
    residualElectronGradientNorm (residualElectronSobolevFrame (weylUnitary f) G) =
      residualElectronGradientNorm G := by
  unfold residualElectronGradientNorm
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  change ‖amplify volume (weylUnitary f : BosonicFockSpace →L[ℂ] BosonicFockSpace)
    (G.val (StrongCoupling.Analysis.Sobolev.firstIndex j))‖ ^ 2 = _
  rw [← fiberWeyl_const_eq_amplify, LinearIsometryEquiv.norm_map]

/-- Source gradient conclusion on the actual displaced physical state; the
constant is fixed before coupling, state, and photon displacement. -/
theorem physicalEnergyWindow_displaced_weakGradient (e D α : ℝ) (ha : 1 ≤ α)
    (u : FreeFormDomain) (hunit : ‖u.val‖ ^ 2 = 1)
    (henergy : (fullSpacePhysicalForm α ha (show freeFormOperator.domain from u)
      (show freeFormOperator.domain from u)).re ≤ e + D * α⁻¹ ^ 2) (f : OneBoson) :
    ∃ H : ResidualElectronSobolevSpace BosonicFockSpace,
      H.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) =
        fiberWeylUnitary (fun _ => f) stronglyMeasurable_const u.val ∧
      residualElectronGradientNorm H ≤ physicalEnergyWindowKineticConstant e D := by
  obtain ⟨G, hz, hn⟩ := exists_freeForm_electronGradient u
  refine ⟨residualElectronSobolevFrame (weylUnitary f) G, ?_, ?_⟩
  · change amplify volume (weylUnitary f : BosonicFockSpace →L[ℂ] BosonicFockSpace)
      (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = _
    rw [hz, fiberWeyl_const_eq_amplify]
  · rw [residualElectronGradientNorm_frame, hn]
    exact physicalEnergyWindow_kinetic e D α ha u hunit henergy

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- The residual density field depends on the actual zeroth component, not
on a choice of complete photon coordinates. -/
theorem pekarPhysicalResidualDensityField_basis_independent {I J R : Type*}
    [Countable I] [Countable J] [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
    (b : HilbertBasis I ℂ R) (c : HilbertBasis J ℂ R) (G : ResidualElectronSobolevSpace R) :
    pekarPhysicalResidualDensityField b G = pekarPhysicalResidualDensityField c G := by
  obtain ⟨h1, h3, hb⟩ := pekarPhysicalResidualDensityField_eq_riesz b G
  obtain ⟨h1', h3', hc⟩ := pekarPhysicalResidualDensityField_eq_riesz c G
  rw [hb, hc]

/-- The original physical density is invariant under a unitary change of
photon frame, on the actual weak graph. -/
theorem pekarPhysicalResidualDensityField_frame {I R : Type*} [Countable I]
    [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
    (b : HilbertBasis I ℂ R) (T : R ≃ₗᵢ[ℂ] R) (G : ResidualElectronSobolevSpace R) :
    pekarPhysicalResidualDensityField b (residualElectronSobolevFrame T G) =
      pekarPhysicalResidualDensityField b G := by
  obtain ⟨h1, h3, hb⟩ := pekarPhysicalResidualDensityField_eq_riesz b
    (residualElectronSobolevFrame T G)
  obtain ⟨k1, k3, hc⟩ := pekarPhysicalResidualDensityField_eq_riesz b G
  rw [hb, hc]
  apply rieszRealDensityValue_congr_ae _ _ h1 h3 k1 k3
  have ha := T.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL
    (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
  change (residualElectronSobolevFrame T G).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) =ᵐ[volume]
    (fun x => T (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) x)) at ha
  filter_upwards [ha] with x hx
  unfold residualElectronDensity
  rw [hx, LinearIsometryEquiv.norm_map]

theorem pekarPhysicalElectronForm_basis_independent {I J R : Type*}
    [Countable I] [Countable J] [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
    (b : HilbertBasis I ℂ R) (c : HilbertBasis J ℂ R) (u : StrongCoupling.Analysis.Sobolev.WeakSpace 1)
    (G : ResidualElectronSobolevSpace R) :
    pekarPhysicalElectronForm b u G = pekarPhysicalElectronForm c u G := by
  unfold pekarPhysicalElectronForm
  rw [pekarPhysicalResidualDensityField_basis_independent b c G]

/-- Native form expression with the actual weak gradient norm. -/
theorem pekarPhysicalElectronForm_eq_gradient {I : Type*} [Countable I]
    (b : HilbertBasis I ℂ BosonicFockSpace) (u : StrongCoupling.Analysis.Sobolev.WeakSpace 1)
    (G : ResidualElectronSobolevSpace BosonicFockSpace) :
    pekarPhysicalElectronForm b u G = residualElectronGradientNorm G ^ 2 -
      3 * StrongCoupling.Pekar.massEnergy 1 * ‖G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖ ^ 2 -
      2 * inner ℝ (StrongCoupling.Pekar.optimalField u) (pekarPhysicalResidualDensityField b G) := by
  unfold pekarPhysicalElectronForm residualElectronGradientNorm
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]

end Spatial.Analysis

end
end

section

noncomputable section
open scoped InnerProductSpace
namespace Spatial.Analysis

private theorem real_complex_inner (x y : Spatial.OnePhonon) :
    inner ℝ x y = (inner ℂ x y).re := by
  have hr := norm_add_sq_real x y
  have hc := norm_add_sq (𝕜 := ℂ) x y
  change ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * (inner ℂ x y).re + ‖y‖ ^ 2 at hc
  linarith

theorem weylDisplacement_scaled_norm (α : ℝ) (ha : α ≠ 0) (φ : Spatial.OnePhonon) :
    α⁻¹ ^ 2 * ‖(α : ℂ) • φ‖ ^ 2 = ‖φ‖ ^ 2 := by
  rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha, one_pow, one_mul]

theorem weylDisplacement_scaled_pairing (α : ℝ) (ha : α ≠ 0) (φ ρ : Spatial.OnePhonon) :
    (((α⁻¹ : ℝ) : ℂ) * inner ℂ ρ ((α : ℂ) • φ)).re = inner ℝ φ ρ := by
  rw [inner_smul_right, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ ha,
    Complex.ofReal_one, one_mul, real_complex_inner]
  exact inner_re_symm (𝕜 := ℂ) ρ φ

/-- Scalar bookkeeping of the source completion; no analytic hypothesis. -/
theorem pekarWeylCompletion_scalar (q k n m s a p e t f : ℝ)
    (hq : q = k + t * n - 2 * s + t * (2 * a + f * m) - 2 * p)
    (hf : t * f = -2 * e) :
    q - e * m = (k - 3 * e * m - 2 * p) + t * n + (-2 * s + 2 * t * a) := by
  have hm := congrArg (fun x : ℝ => x * m) hf
  nlinarith only [hq, hm]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform
local notation "S" => weightedFullAlphaSingularAnnihilationForm unitConfigurationWeight
  unitConfigurationWeight_measurable (r := 1) (by norm_num)
  unitConfigurationWeight_bound unitConfigurationWeight_permutation

/-- Exact Weyl energy identity for the original physical singular form and
an arbitrary actual form state. No energy bound or product-state premise. -/
theorem fullSpacePhysicalForm_weyl {I : Type*} [Countable I]
    (b : HilbertBasis I ℂ BosonicFockSpace) (α : ℝ) (ha : 1 ≤ α) (u : FreeFormDomain)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hG : G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) = u.val) (f : OneBoson) :
    (fullSpacePhysicalForm α ha (show freeFormOperator.domain from constantWeylFormInput f u)
      (show freeFormOperator.domain from constantWeylFormInput f u)).re =
    (fullSpacePhysicalForm α ha (show freeFormOperator.domain from u)
      (show freeFormOperator.domain from u)).re +
    α⁻¹ ^ 2 * (2 * (inner ℂ u.val ((ordinaryAnnihilationHalfMap f).compLpL 2 volume
      (unshiftedNumberGraphFamily u))).re + ‖f‖ ^ 2 * ‖u.val‖ ^ 2) -
    2 * (((α⁻¹ : ℝ) : ℂ) * inner ℂ (pekarPhysicalResidualDensityField b G) f).re := by
  rw [fullSpacePhysicalForm_diagonal_kinetic α ha (constantWeylFormInput f u),
    fullSpacePhysicalForm_diagonal_kinetic α ha u, constantWeylFormInput_number_energy,
    physicalSingularInteraction_weyl b α ha u G hG f]
  have hK := constantWeylFreeInput_momentum_norm f u
  change ‖freeMomentumModulus ⟨(constantWeylFormInput f u).val,
    freeForm_momentum_mem (show freeFormOperator.domain from constantWeylFormInput f u)⟩‖ =
    ‖freeMomentumModulus ⟨u.val, freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖ at hK
  rw [hK, Complex.add_re]
  ring

/-- The actual shifted interaction is the original singular annihilation
pairing minus the constant-field annihilation term, with exact scaling. -/
def physicalShiftedInteraction (α : ℝ) (ha : 1 ≤ α) (φ : OneBoson) (u : FreeFormDomain) : ℝ :=
  -2 * (S α ha (dilationAmplitude (2 * Real.pi))
    (alphaFullFormGraphMap α (by linarith) u) (alphaFullFormGraphMap α (by linarith) u)).re +
  2 * α⁻¹ ^ 2 * (inner ℂ u.val
    ((ordinaryAnnihilationHalfMap ((α : ℂ) • φ)).compLpL 2 volume (unshiftedNumberGraphFamily u))).re

/-- Exact source completion around the single original centered Pekar field,
homogeneous in the state, on the genuine physical weak electron graph. -/
theorem fullSpacePhysicalForm_pekar_completion {I : Type*} [Countable I]
    (b : HilbertBasis I ℂ BosonicFockSpace) (α : ℝ) (ha : 1 ≤ α) (u : FreeFormDomain)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hG : G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) = u.val)
    (hgrad : residualElectronGradientNorm G =
      ‖freeMomentumModulus ⟨u.val, freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖) :
    (fullSpacePhysicalForm α ha
      (show freeFormOperator.domain from constantWeylFormInput ((α : ℂ) • StrongCoupling.Pekar.centeredField) u)
      (show freeFormOperator.domain from constantWeylFormInput ((α : ℂ) • StrongCoupling.Pekar.centeredField) u)).re -
      StrongCoupling.Pekar.massEnergy 1 * ‖u.val‖ ^ 2 =
    pekarPhysicalElectronForm b StrongCoupling.Pekar.centeredMinimizer G +
      α⁻¹ ^ 2 * ‖physicalNumberPower (1 / 2) (uniformRootInput u)‖ ^ 2 +
      physicalShiftedInteraction α ha StrongCoupling.Pekar.centeredField u := by
  have hw := fullSpacePhysicalForm_weyl b α ha u G hG ((α : ℂ) • StrongCoupling.Pekar.centeredField)
  rw [fullSpacePhysicalForm_diagonal_kinetic α ha u] at hw
  rw [pekarPhysicalElectronForm_eq_gradient, hG, hgrad]
  have hp : 0 < α := by linarith
  have hscale : α⁻¹ ^ 2 * ‖(α : ℂ) • StrongCoupling.Pekar.centeredField‖ ^ 2 = -2 * StrongCoupling.Pekar.massEnergy 1 := by
    rw [weylDisplacement_scaled_norm α hp.ne']
    exact StrongCoupling.Pekar.minimizer_interaction_energy StrongCoupling.Pekar.centeredMinimizer
      StrongCoupling.Pekar.centeredMinimizer_mass StrongCoupling.Pekar.centeredMinimizer_energy
  rw [weylDisplacement_scaled_pairing α hp.ne'] at hw
  unfold physicalShiftedInteraction
  exact pekarWeylCompletion_scalar _ _ _ _ _ _ _ _ _ _ hw hscale

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

theorem unshiftedNumberGraphFamily_norm (u : FreeFormDomain) :
    ‖unshiftedNumberGraphFamily u‖ = ‖freeFormNumberMap u‖ :=
  (numberGraphBochnerUnitary volume Sector (1 / 2) (by norm_num)).symm.norm_map _

/-- Native constant annihilation bound on the original form-state slices. -/
theorem physicalConstantAnnihilation_norm (f : OneBoson) (u : FreeFormDomain) :
    ‖(ordinaryAnnihilationHalfMap f).compLpL 2 volume (unshiftedNumberGraphFamily u)‖ ≤
      ‖f‖ * ‖freeFormNumberMap u‖ := by
  rw [← unshiftedNumberGraphFamily_norm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(ordinaryAnnihilationHalfMap f).coeFn_compLpL (unshiftedNumberGraphFamily u)] with x hx
  rw [hx]
  exact ordinaryAnnihilationHalfLinear_norm f _

def physicalShiftedInteractionDecayConstant (K C₁ : ℝ) (φ : OneBoson) : ℝ :=
  2 * physicalSingularInteractionDecayConstant (dilationAmplitude (2 * Real.pi)) K C₁ +
    2 * ‖φ‖ * Real.sqrt (C₁ + 1)

/-- Absolute source shifted interaction bound on the actual original form,
with the coupling-independent constant fixed before the state and alpha. -/
theorem physicalShiftedInteraction_decay (K C₁ α : ℝ) (hK : 0 ≤ K) (hC : 0 ≤ C₁)
    (ha : 1 ≤ α) (φ : OneBoson) (u : FreeFormDomain) (hunit : ‖u.val‖ ^ 2 = 1)
    (hkin : ‖freeMomentumModulus (freeFormMomentumModulusInput u)‖ ≤ K)
    (hmean : α⁻¹ ^ 2 * ‖physicalNumberPower (1 / 2) (uniformRootInput u)‖ ^ 2 ≤
      C₁ * densityObservableRate α) :
    |physicalShiftedInteraction α ha φ u| ≤
      physicalShiftedInteractionDecayConstant K C₁ φ * α ^ (-(1 : ℝ) / 29) := by
  have hp : 0 < α := by linarith
  have hn : ‖u.val‖ = 1 := by nlinarith [norm_nonneg u.val]
  let S := weightedFullAlphaSingularAnnihilationForm unitConfigurationWeight
    unitConfigurationWeight_measurable (r := 1) (by norm_num) unitConfigurationWeight_bound
    unitConfigurationWeight_permutation α ha (dilationAmplitude (2 * Real.pi))
    (alphaFullFormGraphMap α (by linarith) u) (alphaFullFormGraphMap α (by linarith) u)
  let a := inner ℂ u.val ((ordinaryAnnihilationHalfMap ((α : ℂ) • φ)).compLpL 2 volume
    (unshiftedNumberGraphFamily u))
  have hs := physicalSingularInteraction_decay (dilationAmplitude (2 * Real.pi)) K C₁ α hK hC ha u hunit hkin hmean
  have ha' : |a.re| ≤ α * ‖φ‖ * ‖freeFormNumberMap u‖ := by
    have h := (Complex.abs_re_le_norm a).trans (norm_inner_le_norm _ _)
    have hA := physicalConstantAnnihilation_norm ((α : ℂ) • φ) u
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp] at hA
    change |a.re| ≤ _
    rw [hn, one_mul] at h
    exact h.trans hA
  have hid : α⁻¹ ^ 2 * α = α⁻¹ := by field_simp [hp.ne']
  have hscaled : α⁻¹ ^ 2 * |a.re| ≤
      ‖φ‖ * Real.sqrt (C₁ + 1) * α ^ (-(1 : ℝ) / 29) := by
    calc
      _ ≤ α⁻¹ ^ 2 * (α * ‖φ‖ * ‖freeFormNumberMap u‖) :=
        mul_le_mul_of_nonneg_left ha' (sq_nonneg _)
      _ = (α⁻¹ ^ 2 * α) * ‖φ‖ * ‖freeFormNumberMap u‖ := by ring
      _ = ‖φ‖ * (α⁻¹ * ‖freeFormNumberMap u‖) := by rw [hid]; ring
      _ ≤ ‖φ‖ * (Real.sqrt (C₁ + 1) * α ^ (-(1 : ℝ) / 29)) :=
        mul_le_mul_of_nonneg_left (physicalNumberGraph_decay C₁ α hC ha u hunit hmean) (norm_nonneg _)
      _ = _ := by ring
  have htri := abs_add_le (-2 * S.re) (2 * α⁻¹ ^ 2 * a.re)
  have hcoef : |(-2 : ℝ)| = 2 := by norm_num
  rw [abs_mul, abs_mul, hcoef,
    abs_of_nonneg (by positivity : 0 ≤ 2 * α⁻¹ ^ 2)] at htri
  change |physicalShiftedInteraction α ha φ u| ≤ _
  unfold physicalShiftedInteractionDecayConstant
  change |(-2) * S.re + 2 * α⁻¹ ^ 2 * a.re| ≤ _
  have hr := Complex.abs_re_le_norm S
  nlinarith only [htri, hs, hscaled, hr]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace ContDiff
namespace Spatial.Analysis

/-- Actual scalar gap amplified to arbitrary square-summable original H1
coordinates. The gap is derived from the minimizer, not supplied as data. -/
theorem exists_pekarResidualElectronForm_gap (u : StrongCoupling.Analysis.Sobolev.WeakSpace 1)
    (hmass : ‖u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : StrongCoupling.Pekar.electronEnergy u = StrongCoupling.Pekar.massEnergy 1)
    (r : Spatial.EuclideanSpace3 → ℝ) (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (hu : u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ))) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ {I : Type*} (v : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2),
      (∀ i, ⟪(v i).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1), u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)⟫_ℂ = 0) →
      γ * pekarResidualMassSq v ≤ pekarResidualElectronForm u v := by
  obtain ⟨γ, hγ, hgap⟩ := StrongCoupling.Pekar.exists_electronForm_l2_gap u hmass henergy r hr hpos hu
  refine ⟨γ, hγ, ?_⟩
  intro I v hv
  exact hasSum_le (fun i => hgap (v i) (hv i))
    ((pekarResidualMass_summable v).hasSum.mul_left γ)
    (pekarResidualElectronForm_hasSum u v)

/-- Original physical orthogonality to every ground-state product implies
orthogonality of its actual scalar H1 coordinates. -/
theorem residualElectronGraphCoordinates_ground_orthogonal {I R : Type*} [Countable I]
    [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
    (b : HilbertBasis I ℂ R) (u : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (G : ResidualElectronSobolevSpace R)
    (ho : ∀ z : R, ⟪residualElectronBasisLift z (u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)),
      G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)⟫_ℂ = 0) (i : I) :
    ⟪(residualElectronGraphCoordinates b G i).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1),
      u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)⟫_ℂ = 0 := by
  have hc := residualElectronBasisCoefficient_coordinateIsometry b
    (pekarResidualSobolevCoordinates (residualElectronGraphCoordinates b G)
      (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) i
  change residualElectronBasisCoefficient (b i)
    (pekarResidualGraphComponent b.orthonormal (residualElectronGraphCoordinates b G)
      (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) =
    (residualElectronGraphCoordinates b G i).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) at hc
  rw [residualElectronGraphCoordinates_component] at hc
  have h := ho (b i)
  rw [residualElectronBasisCoefficient_pairing, hc] at h
  exact inner_eq_zero_symm.mp h

/-- A single positive gap before the residual Hilbert carrier, basis, and
state, on the original physical electron-orthogonal subspace. -/
theorem exists_pekarPhysicalElectronForm_gap (u : StrongCoupling.Analysis.Sobolev.WeakSpace 1)
    (hmass : ‖u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : StrongCoupling.Pekar.electronEnergy u = StrongCoupling.Pekar.massEnergy 1)
    (r : Spatial.EuclideanSpace3 → ℝ) (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (hu : u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ))) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ {I R : Type*} [Countable I] [NormedAddCommGroup R]
      [InnerProductSpace ℂ R] [CompleteSpace R] (b : HilbertBasis I ℂ R)
      (G : ResidualElectronSobolevSpace R),
      (∀ z : R, ⟪residualElectronBasisLift z (u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)),
        G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)⟫_ℂ = 0) →
      γ * ‖G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖ ^ 2 ≤ pekarPhysicalElectronForm b u G := by
  obtain ⟨γ, hγ, hgap⟩ := exists_pekarResidualElectronForm_gap u hmass henergy r hr hpos hu
  refine ⟨γ, hγ, ?_⟩
  intro I R _ _ _ _ b G ho
  have hg := hgap (residualElectronGraphCoordinates b G)
    (residualElectronGraphCoordinates_ground_orthogonal b u G ho)
  have hm := pekarResidualGraphComponent_mass b.orthonormal (residualElectronGraphCoordinates b G)
  rw [residualElectronGraphCoordinates_component] at hm
  rw [pekarPhysicalElectronForm_eq_coordinates, hm]
  exact hg

end Spatial.Analysis

end
end
