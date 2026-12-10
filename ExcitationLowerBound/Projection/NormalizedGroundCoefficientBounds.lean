import ExcitationLowerBound.Ground.Displacement.UnshiftedCenteredSupport
import ExcitationLowerBound.Ground.Displacement.PhysicalElectronExcitationDecay
import ExcitationLowerBound.Ground.Displacement.PhysicalEnergyWindowKinetic
import ExcitationLowerBound.Ground.Preparation.PekarProductFormDomain
import ExcitationLowerBound.Ground.Quadrature.DensityQuadratureDensityBound
import ExcitationLowerBound.Projection.FullFormEnergyCoordinates
import ExcitationLowerBound.Projection.ResidualElectronH1ReconstructionNorm
import ExcitationLowerBound.Tube.Gap.FiberExteriorGap
import StrongCoupling.Analysis.Sobolev.Embedding
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Classical.Electron.GroundState
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Classical.Minimizers.Centered

/-!
# Normalized Ground Coefficient Bounds
-/

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons

lemma fullFormElectronEnergyCoordinates_component {J : Type*} [Countable J]
    (b : HilbertBasis J ℂ BosonicFockSpace) (U : FreeFormDomain) (j : J) :
    (fullFormElectronEnergyCoordinates b U j).val=pekarElectronExcitationH1 StrongCoupling.Pekar.centeredMinimizer
      (residualElectronGraphCoordinates b (fullFormElectronSobolev U) j) := rfl

/-- The specified coefficient energy is EXACTLY the original physical
weak electron form, with the original kinetic, Pekar energy and potential.
The actual Q projection removes only its null ground component. -/
theorem fullFormElectronEnergyCoordinates_norm_sq {J : Type*} [Countable J]
    (b : HilbertBasis J ℂ BosonicFockSpace) (U : FreeFormDomain) :
    ‖fullFormElectronEnergyCoordinates b U‖^2=
      pekarPhysicalElectronForm b StrongCoupling.Pekar.centeredMinimizer (fullFormElectronSobolev U) := by
  have hs := pekarResidualElectronForm_hasSum StrongCoupling.Pekar.centeredMinimizer
    (residualElectronGraphCoordinates b (fullFormElectronSobolev U))
  have he (j : J) : StrongCoupling.Pekar.electronForm StrongCoupling.Pekar.centeredMinimizer (fullFormElectronEnergyCoordinates b U j).val=
      StrongCoupling.Pekar.electronForm StrongCoupling.Pekar.centeredMinimizer
        (residualElectronGraphCoordinates b (fullFormElectronSobolev U) j) := by
    rw [fullFormElectronEnergyCoordinates_component]
    exact pekarElectronExcitationH1_form StrongCoupling.Pekar.centeredMinimizer StrongCoupling.Pekar.centeredMinimizer_mass
      StrongCoupling.Pekar.centeredMinimizer_energy _
  exact (pekarElectronFockEnergySpace_norm_sq (fullFormElectronEnergyCoordinates b U)).trans
    ((hs.congr_fun he).tsum_eq.trans
      (pekarPhysicalElectronForm_eq_coordinates b StrongCoupling.Pekar.centeredMinimizer (fullFormElectronSobolev U)).symm)

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons

/-- Original product-input map in the original number-graph factor. -/
def pekarProductFormNumberLinear (ψ : StrongCoupling.Analysis.Sobolev.WeakSpace 1) : PhononNumberFormGraph →ₗ[ℂ] FreeFormDomain where
  toFun s := pekarProductFormInput ψ s
  map_add' s t := by
    apply Subtype.ext
    change electronGroundProductLift (ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
      (numberDomainEmbedding (1/2) (by norm_num) (s+t))=_
    rw [map_add,map_add]
    rfl
  map_smul' c s := by
    apply Subtype.ext
    change electronGroundProductLift (ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
      (numberDomainEmbedding (1/2) (by norm_num) (c • s))=_
    rw [map_smul,map_smul]
    rfl

lemma pekarProductFormNumberLinear_norm_le (ψ : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (s : PhononNumberFormGraph) :
    ‖pekarProductFormNumberLinear ψ s‖ ≤
      Real.sqrt ((‖ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2+StrongCoupling.Analysis.Sobolev.gradientNorm ψ^2)+
        ‖ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2)*‖s‖ := by
  have he := pow_le_pow_left₀ (norm_nonneg _)
    (numberDomainEmbedding_norm (1/2) (by norm_num) s) 2
  have hn := pow_le_pow_left₀ (norm_nonneg _) (numberHalfMap_norm s) 2
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  change ‖pekarProductFormInput ψ s‖^2 ≤ _
  rw [pekarProductFormInput_graph_norm_sq,mul_pow,
    Real.sq_sqrt (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))]
  calc
    _ ≤ ‖s‖^2*(‖ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2+StrongCoupling.Analysis.Sobolev.gradientNorm ψ^2)+
        ‖s‖^2*‖ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2 :=
      add_le_add (mul_le_mul_of_nonneg_right he (add_nonneg (sq_nonneg _) (sq_nonneg _)))
        (mul_le_mul_of_nonneg_right hn (sq_nonneg _))
    _ = _ := by ring

/-- A genuine bounded product map into the original joint form graph. -/
def pekarProductFormNumberMap (ψ : StrongCoupling.Analysis.Sobolev.WeakSpace 1) : PhononNumberFormGraph →L[ℂ] FreeFormDomain :=
  (pekarProductFormNumberLinear ψ).mkContinuous
    (Real.sqrt ((‖ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2+StrongCoupling.Analysis.Sobolev.gradientNorm ψ^2)+
      ‖ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2)) (pekarProductFormNumberLinear_norm_le ψ)

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons

/-- original electron ground projection on the original full form graph.
The actual number-graph coefficient has been constructed, not assumed. -/
def pekarGroundFormProjection : FreeFormDomain →L[ℂ] FreeFormDomain :=
  (pekarProductFormNumberMap StrongCoupling.Pekar.centeredMinimizer).comp pekarGroundNumberCoefficient

/-- original electron excitation projection on the same joint form graph. -/
def pekarExcitedFormProjection : FreeFormDomain →L[ℂ] FreeFormDomain :=
  ContinuousLinearMap.id ℂ _-pekarGroundFormProjection

lemma pekarGroundFormProjection_value (U : FreeFormDomain) :
    (pekarGroundFormProjection U).val=
      electronGroundProductLift (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
        ((electronGroundProductLift (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))).adjoint U.val) := by
  change residualElectronBasisLift (numberDomainEmbedding (1/2) (by norm_num) (pekarGroundNumberCoefficient U))
    (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))=_
  rw [pekarGroundNumberCoefficient_embedding]
  rfl

lemma pekarExcitedFormProjection_value (U : FreeFormDomain) :
    (pekarExcitedFormProjection U).val=physicalElectronExcitationProjection
      (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) U.val := by
  change U.val-(pekarGroundFormProjection U).val=_
  exact congrArg (fun z : ElectronPhononSpace => U.val-z) (pekarGroundFormProjection_value U)

lemma pekarGroundFormProjection_add_excited (U : FreeFormDomain) :
    pekarGroundFormProjection U+pekarExcitedFormProjection U=U := by
  change pekarGroundFormProjection U+(U-pekarGroundFormProjection U)=U
  abel

/-- Every physical original Q state has the same original graph representative. -/
lemma pekarExcitedFormProjection_eq_self (U : FreeFormDomain)
    (hQ : physicalElectronExcitationProjection
      (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) U.val=U.val) :
    pekarExcitedFormProjection U=U := by
  apply Subtype.ext
  exact (pekarExcitedFormProjection_value U).trans hQ

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons

lemma pekarElectronFockEnergySobolev_norm_sq {J : Type*} [Countable J]
    (b : HilbertBasis J ℂ BosonicFockSpace) (E : PekarElectronFockEnergySpace J) :
    ‖pekarElectronFockEnergySobolev b E‖^2=‖pekarElectronFockEnergyH1Coordinates E‖^2 :=
  residualElectronSobolev_reconstruction_norm_sq b (pekarElectronFockEnergyH1Coordinates E)
    (pekarElectronFockEnergySobolev b E) (fun _ => rfl)

lemma pekarElectronFockEnergySobolev_norm_le {J : Type*} [Countable J]
    (b : HilbertBasis J ℂ BosonicFockSpace) (E : PekarElectronFockEnergySpace J) :
    ‖pekarElectronFockEnergySobolev b E‖ ≤ ‖(pekarElectronFockEnergyH1Coordinates (J := J))‖*‖E‖ := by
  have hn := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (pekarElectronFockEnergySobolev_norm_sq b E)
  exact hn.le.trans (pekarElectronFockEnergyH1Coordinates.le_opNorm E)

/-- Actual original weak H1 graph equality, not only equality of norms,
for each original Q form state and its specified energy representative. -/
lemma fullFormElectronSobolev_excited_energy {J : Type*} [Countable J]
    (b : HilbertBasis J ℂ BosonicFockSpace) (U : FreeFormDomain)
    (hQ : physicalElectronExcitationProjection
      (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) U.val=U.val) :
    fullFormElectronSobolev U=pekarElectronFockEnergySobolev b (fullFormElectronEnergyCoordinates b U) := by
  apply residualElectronSobolev_zeroth_injective b
  dsimp only
  exact (fullFormElectronSobolev_value U).trans
    ((pekarElectronFockEnergySobolev_value b (fullFormElectronEnergyCoordinates b U)).trans
      ((fullFormElectronEnergyCoordinates_value b U).trans hQ)).symm

/-- A fixed original energy-to-H1 coercivity bound, before all states,
alpha and number cutoffs. It is the proved equivalent original topology. -/
theorem fullFormElectronSobolev_excited_norm_le {J : Type*} [Countable J]
    (b : HilbertBasis J ℂ BosonicFockSpace) (U : FreeFormDomain)
    (hQ : physicalElectronExcitationProjection
      (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) U.val=U.val) :
    ‖fullFormElectronSobolev U‖ ≤ ‖(pekarElectronFockEnergyH1Coordinates (J := J))‖*
      ‖fullFormElectronEnergyCoordinates b U‖ := by
  have he := congrArg (fun G : ResidualElectronSobolevSpace BosonicFockSpace => ‖G‖)
    (fullFormElectronSobolev_excited_energy b U hQ)
  exact he.le.trans (pekarElectronFockEnergySobolev_norm_le b _)

lemma pekarExcitedFormProjection_fixed (U : FreeFormDomain) :
    physicalElectronExcitationProjection (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
      (pekarExcitedFormProjection U).val=(pekarExcitedFormProjection U).val := by
  rw [pekarExcitedFormProjection_value]
  exact physicalElectronExcitationProjection_idempotent _ StrongCoupling.Pekar.centeredMinimizer_mass U.val

end Spatial.Analysis

end
end

section

/-!
# Normalization with an upper energy bound

The denominator estimate for a normalized Rayleigh quotient requires no lower bound on the energy.
-/

namespace RayleighQuotient

/-- A product denominator close to one can be removed using only an upper
bound on the numerator's energy term. The positive part accounts for either
sign of that energy. -/
theorem le_add_error_of_le_div {a b r t D c x : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) (hb : 0 ≤ b) (hb' : b ≤ 1 / 2)
    (hr : 0 ≤ r) (ht : t ≤ D)
    (hx : x ≤ (t + c + r) / ((1 - a) * (1 - b))) :
    x ≤ t + c + 4 * (max (D + c) 0 * (a + b) + r) := by
  let d := (1 - a) * (1 - b)
  let p := max (D + c) 0
  let E := p * (a + b) + r
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  have hhalf : 0 ≤ (1 / 2 - a) * (1 / 2 - b) :=
    mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb')
  have hd : 1 / 4 ≤ d := by dsimp [d]; nlinarith
  have hdpos : 0 < d := lt_of_lt_of_le (by norm_num) hd
  have hab' : 0 ≤ a * (1 - b) := mul_nonneg ha (by linarith)
  have hgap : 0 ≤ 1 - d := by dsimp [d]; nlinarith
  have hgap' : 1 - d ≤ a + b := by dsimp [d]; nlinarith
  have hp : 0 ≤ p := le_max_right _ _
  have htp : t + c ≤ p := by
    dsimp [p]
    have := le_max_left (D + c) 0
    linarith
  have hnum : (t + c) * (1 - d) + r ≤ E := by
    have h₁ := mul_le_mul_of_nonneg_right htp hgap
    have h₂ := mul_le_mul_of_nonneg_left hgap' hp
    dsimp [E]
    linarith
  have hE : 0 ≤ E := add_nonneg (mul_nonneg hp (add_nonneg ha hb)) hr
  have hscale : E ≤ 4 * E * d := by
    have h := mul_nonneg hE (show 0 ≤ 4 * d - 1 by linarith)
    nlinarith
  have hdiv : (t + c + r) / d ≤ t + c + 4 * E := by
    apply (div_le_iff₀ hdpos).2
    nlinarith
  exact hx.trans hdiv

end RayleighQuotient

end

section

noncomputable section
namespace RayleighQuotient

/-- Independent multiplier/additive constants preserve the original
sign-safe denominator estimate. No sign of b or lower bound on t is used. -/
theorem le_of_two_constant_coercive_comparison
    {b t D ε Cb Ce Cl loss : ℝ}
    (hε : 0 ≤ ε) (hCb : 0 ≤ Cb) (hCe : 0 ≤ Ce) (hCl : 0 ≤ Cl)
    (ha : Cb*ε ≤ 1/2) (hl : 0 ≤ loss) (hlhalf : loss ≤ 1/2)
    (hlrate : loss ≤ Cl*ε) (ht : t ≤ D)
    (hcompare : (1-Cb*ε)*b-3/4-Ce*ε ≤ t) :
    b/(1-loss) ≤ t+3/4+4*(max (D+3/4) 0*(Cb+Cl)+Ce)*ε := by
  have hapos : 0 < 1-Cb*ε := by linarith
  have hlpos : 0 < 1-loss := by linarith
  have hdiv : b/(1-loss) ≤ (t+3/4+Ce*ε)/((1-Cb*ε)*(1-loss)) := by
    apply (div_le_iff₀ hlpos).mpr
    have hc : b ≤ (t+3/4+Ce*ε)/(1-Cb*ε) := (le_div_iff₀ hapos).mpr (by nlinarith)
    have he : (t+3/4+Ce*ε)/((1-Cb*ε)*(1-loss))*(1-loss)=
        (t+3/4+Ce*ε)/(1-Cb*ε) := by field_simp [hapos.ne',hlpos.ne']
    rw [he]
    exact hc
  have hb := le_add_error_of_le_div (mul_nonneg hCb hε) ha hl hlhalf
    (mul_nonneg hCe hε) ht hdiv
  have hp : 0 ≤ max (D+3/4) 0 := le_max_right _ _
  have hr := mul_le_mul_of_nonneg_left hlrate hp
  nlinarith

end RayleighQuotient

end
end

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- The corrected physical comparison yields the unchanged Rayleigh rate
on the same original ambient-norm form domain, without a sign of b0. -/
theorem pekarCoerciveRayleigh (α : ℝ) (ha : 1 ≤ α) (z : FreeFormDomain)
    (hz : ‖z.val‖=1) (Cb Ce Cl D : ℝ) (hCb : 0 ≤ Cb) (hCe : 0 ≤ Ce) (hCl : 0 ≤ Cl)
    (hsmallb : Cb*sharpQuadratureErrorRate α ≤ 1/2)
    (hsmalll : Cl*sharpQuadratureErrorRate α ≤ 1/2)
    (hQ : ‖physicalElectronExcitationProjection
      (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) z.val‖^2 ≤ Cl*α^(-(1:ℝ)/29))
    (ht : α^2*(constantWeylPhysicalEnergy α ha ((α:ℂ) • StrongCoupling.Pekar.centeredField) z-StrongCoupling.Pekar.massEnergy 1) ≤ D)
    (hcompare : (1-Cb*sharpQuadratureErrorRate α)*pekarQuadraticEnergy (pekarGroundNumberCoefficient z)-
      3/4-Ce*sharpQuadratureErrorRate α ≤
      α^2*(constantWeylPhysicalEnergy α ha ((α:ℂ) • StrongCoupling.Pekar.centeredField) z-StrongCoupling.Pekar.massEnergy 1)) :
    SpatialVariational.energy pekarQuadraticForm (pekarGroundNumberDomainCoefficient z)/
      ‖(pekarGroundNumberDomainCoefficient z).val‖^2 ≤
    α^2*(constantWeylPhysicalEnergy α ha ((α:ℂ) • StrongCoupling.Pekar.centeredField) z-StrongCoupling.Pekar.massEnergy 1)+
      3/4+4*(max (D+3/4) 0*(Cb+Cl)+Ce)*sharpQuadratureErrorRate α := by
  let loss := ‖physicalElectronExcitationProjection
    (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) z.val‖^2
  have hl : loss ≤ Cl*sharpQuadratureErrorRate α :=
    hQ.trans (mul_le_mul_of_nonneg_left (sharpQuadrature_faster_rates α ha).1 hCl)
  have hm := pekarGroundNumberDomainCoefficient_mass_decomposition z
  rw [hz,one_pow] at hm
  have hmass : ‖(pekarGroundNumberDomainCoefficient z).val‖^2=1-loss := by
    dsimp only [loss]
    linarith only [hm]
  rw [pekarGroundNumberDomainCoefficient_energy,hmass]
  exact RayleighQuotient.le_of_two_constant_coercive_comparison
    (sharpQuadratureErrorRate_bounds α ha).1.le hCb hCe hCl hsmallb (sq_nonneg _)
    (hl.trans hsmalll) hl ht hcompare

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons

lemma normalizedFullForm_excitation_bound (X : FreeFormDomain) (hX : X.val ≠ 0)
    (r : ℝ)
    (hQ : ‖physicalElectronExcitationProjection
      (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) X.val‖^2 ≤ r*‖X.val‖^2) :
    ‖physicalElectronExcitationProjection
      (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
      (((‖X.val‖⁻¹:ℝ):ℂ) • X).val‖^2 ≤ r := by
  change ‖physicalElectronExcitationProjection _ (((‖X.val‖⁻¹:ℝ):ℂ) • X.val)‖^2 ≤ r
  rw [map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),mul_pow]
  have h := mul_le_mul_of_nonneg_left hQ (sq_nonneg ‖X.val‖⁻¹)
  have he : (‖X.val‖⁻¹)^2*‖X.val‖^2=1 := by field_simp [norm_ne_zero_iff.mpr hX]
  calc
    _ ≤ ‖X.val‖⁻¹^2*(r*‖X.val‖^2) := h
    _ = r*(‖X.val‖⁻¹^2*‖X.val‖^2) := by ring
    _ = r := by rw [he,mul_one]

lemma pekarGroundNumberDomainCoefficient_mass_lower (X : FreeFormDomain)
    (hm : 3/4 ≤ ‖X.val‖^2) (r : ℝ) (hr : r ≤ 1/4)
    (hQ : ‖physicalElectronExcitationProjection
      (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) X.val‖^2 ≤ r*‖X.val‖^2) :
    1/2 ≤ ‖(pekarGroundNumberDomainCoefficient X).val‖^2 := by
  have hsplit := pekarGroundNumberDomainCoefficient_mass_decomposition X
  have hscale := mul_le_mul_of_nonneg_right hr (sq_nonneg ‖X.val‖)
  nlinarith only [hm,hQ,hsplit,hscale]

end Spatial.Analysis

end
end
