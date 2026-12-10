import ExcitationLowerBound.Coherent.Measure.ElectronLocalizationGraphContinuity
import ExcitationLowerBound.Electron.Localization.ElectronLocalizationProjectedEnergy
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Spatial.Fock.NumberConjugation

/-!
# Coherent Joint Resolutions
-/

section

/-! The actual localized, inverse-frame finite-mode coefficients as continuous
physical electron H¹ graphs, and their jointly measurable coherent sections. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace Topology
namespace Spatial.Analysis
variable {R S : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [CompleteSpace S]

/-- A fixed bounded residual map acts on all four physical graph components. -/
def residualElectronSobolevMap (T : R →L[ℂ] S) (G : ResidualElectronSobolevSpace R) :
    ResidualElectronSobolevSpace S :=
  ⟨WithLp.toLp 2 (fun β => T.compLpL 2 volume (G.val β)),
    (mem_residualElectronSobolevGraph _).mpr
      (residualElectronWeakGraph_map T (fun β => G.val β)
        ((mem_residualElectronSobolevGraph G.val).mp G.property))⟩

theorem continuous_residualElectronSobolevMap (T : R →L[ℂ] S) :
    Continuous (residualElectronSobolevMap T) := by
  have hc : Continuous (fun G : ResidualElectronSobolevSpace R => WithLp.toLp 2
      (fun β : StrongCoupling.Analysis.Sobolev.MultiIndex 1 => T.compLpL 2 volume (G.val β))) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi (fun β =>
      (T.compLpL 2 volume).continuous.comp (residualElectronComponentCLM β).continuous))
  exact hc.subtype_mk _

private theorem continuous_isometry_family_varying {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (T : Spatial.EuclideanSpace3 → E →ₗᵢ[ℂ] E)
    (hT : ∀ u : E, Continuous (fun y => T y u))
    (U : Spatial.EuclideanSpace3 → E) (hU : Continuous U) :
    Continuous (fun y => T y (U y)) := by
  apply continuous_iff_continuousAt.mpr
  intro y₀
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨δ₁,hδ₁,h₁⟩ := Metric.continuousAt_iff.mp (hU.continuousAt (x := y₀)) (ε/2) (by linarith)
  obtain ⟨δ₂,hδ₂,h₂⟩ := Metric.continuousAt_iff.mp ((hT (U y₀)).continuousAt (x := y₀)) (ε/2) (by linarith)
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,fun y hy => ?_⟩
  have hi := h₁ (lt_of_lt_of_le hy (min_le_left _ _))
  have ht := h₂ (lt_of_lt_of_le hy (min_le_right _ _))
  calc
    _ ≤ dist (T y (U y)) (T y (U y₀)) + dist (T y (U y₀)) (T y₀ (U y₀)) := dist_triangle _ _ _
    _ = dist (U y) (U y₀) + dist (T y (U y₀)) (T y₀ (U y₀)) := by rw [(T y).dist_map]
    _ < ε := by linarith

open Spatial.Bosons
variable {J : Type*} {d : ℕ}

def localizedElectronSobolevGraph (L : ℝ) (G : ResidualElectronSobolevSpace BosonicFockSpace) :
    Spatial.EuclideanSpace3 → ResidualElectronSobolevSpace BosonicFockSpace :=
  Classical.choose (exists_continuous_localized_electronGraph L G)

theorem continuous_localizedElectronSobolevGraph (L : ℝ)
    (G : ResidualElectronSobolevSpace BosonicFockSpace) :
    Continuous (localizedElectronSobolevGraph L G) :=
  (Classical.choose_spec (exists_continuous_localized_electronGraph L G)).1

theorem localizedElectronSobolevGraph_zero (L : ℝ)
    (G : ResidualElectronSobolevSpace BosonicFockSpace) (y : Spatial.EuclideanSpace3) :
    (localizedElectronSobolevGraph L G y).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) =
      electronLocalization L y (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) :=
  ((Classical.choose_spec (exists_continuous_localized_electronGraph L G)).2 y).1

/-- The Fourier-side Γ(τ_y)*Ψ_y, acting on the original value and all electron derivatives. -/
def inverseFrameLocalizedElectronGraph (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (L : ℝ) (G : ResidualElectronSobolevSpace BosonicFockSpace) (y : Spatial.EuclideanSpace3) :
    ResidualElectronSobolevSpace BosonicFockSpace :=
  residualElectronSobolevFrame (secondQuantization b (oneBosonModulation y)).symm
    (localizedElectronSobolevGraph L G y)

theorem continuous_inverseFrameLocalizedElectronGraph (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (L : ℝ) (G : ResidualElectronSobolevSpace BosonicFockSpace) :
    Continuous (inverseFrameLocalizedElectronGraph b L G) :=
  continuous_isometry_family_varying
    (fun y => residualElectronSobolevFrame (secondQuantization b (oneBosonModulation y)).symm)
    (continuous_coherentInverseFrame_electronGraph b) _ (continuous_localizedElectronSobolevGraph L G)

/-- The literal finite-mode coefficient U_(y,p), in the actual residual H¹ graph. -/
def localizedFiniteModeElectronGraph (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (L : ℝ) (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (y : Spatial.EuclideanSpace3) (p : Fin d → ℕ) :
    ResidualElectronSobolevSpace (complementOccupationFock b) :=
  residualElectronSobolevMap (finiteModeElectronCoefficientCLM b p) (inverseFrameLocalizedElectronGraph b L G y)

theorem continuous_localizedFiniteModeElectronGraph (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (L : ℝ) (G : ResidualElectronSobolevSpace BosonicFockSpace) (p : Fin d → ℕ) :
    Continuous (fun y => localizedFiniteModeElectronGraph b L G y p) :=
  (continuous_residualElectronSobolevMap (finiteModeElectronCoefficientCLM b p)).comp
    (continuous_inverseFrameLocalizedElectronGraph b L G)

/-- The finite coherent formula from the hard-number occupation set. -/
def finiteLocalizedCoherentGraphSection (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (L α : ℝ) (N : ℕ) (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (p : Spatial.EuclideanSpace3 × (Fin d → ℂ)) :
    ResidualElectronSobolevSpace (complementOccupationFock b) :=
  finiteCoherentExpansion (finiteModeHardOccupations d N)
    (localizedFiniteModeElectronGraph b L G p.1) (α • p.2)

theorem continuous_finiteLocalizedCoherentGraphSection (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (L α : ℝ) (N : ℕ) (G : ResidualElectronSobolevSpace BosonicFockSpace) :
    Continuous (finiteLocalizedCoherentGraphSection b L α N G) :=
  continuous_finiteCoherentPhysicalGraph α _ _ (continuous_localizedFiniteModeElectronGraph b L G)

theorem stronglyMeasurable_finiteLocalizedCoherentGraphSection (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (L α : ℝ) (N : ℕ) (G : ResidualElectronSobolevSpace BosonicFockSpace) :
    StronglyMeasurable (finiteLocalizedCoherentGraphSection b L α N G) :=
  stronglyMeasurable_finiteCoherentPhysicalGraph α _ _ (continuous_localizedFiniteModeElectronGraph b L G)

end Spatial.Analysis

end
end

section

/-! Identification of finite graph-valued coherent sections with the original
coherent evaluation on hard-cutoff physical states. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Topology
namespace Spatial.Bosons
variable {J : Type*}

/-- The original sector cutoff commutes with every induced one-particle unitary. -/
theorem secondQuantization_cutoff (b : HilbertBasis J ℂ OneBoson)
    (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (N : ℕ) (u : BosonicFockSpace) :
    secondQuantization b U (cutoff Sector N u) = cutoff Sector N (secondQuantization b U u) := by
  apply lp.ext
  funext n
  simp only [secondQuantization_sector,cutoff_apply]
  split_ifs <;> simp only [map_zero]

theorem secondQuantization_inverse_cutoff (b : HilbertBasis J ℂ OneBoson)
    (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (N : ℕ) (u : BosonicFockSpace) :
    (secondQuantization b U).symm (cutoff Sector N u) =
      cutoff Sector N ((secondQuantization b U).symm u) := by
  simpa only [secondQuantization_symm] using secondQuantization_cutoff b U.symm N u

end Spatial.Bosons
namespace Spatial.Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The original coherent evaluation as the bounded linear operator it defines. -/
def coherentOccupationEvaluationCLM {d : ℕ} (w : Fin d → ℂ) :
    lp (fun _ : Fin d → ℕ => E) 2 →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := coherentOccupationEvaluation w
      map_add' := fun u v => by
        simp only [coherentOccupationEvaluation,lp.coeFn_add,Pi.add_apply,smul_add]
        exact (coherentOccupationEvaluation_summable w u).tsum_add (coherentOccupationEvaluation_summable w v)
      map_smul' := fun c u => by
        change (∑' h, finiteGaussianOccupationAmplitude h w • (c • u h)) =
          c • (∑' h, finiteGaussianOccupationAmplitude h w • u h)
        have hf : (fun h => finiteGaussianOccupationAmplitude h w • (c • u h)) =
            (fun h => c • (finiteGaussianOccupationAmplitude h w • u h)) := by
          funext h
          exact smul_comm _ _ _
        rw [hf]
        exact (coherentOccupationEvaluation_summable w u).tsum_const_smul c }
    1 (fun u => by
      change ‖coherentOccupationEvaluation w u‖ ≤ 1*‖u‖
      simpa only [one_mul] using coherentOccupationEvaluation_norm_le w u)

open Spatial.Bosons
variable {J : Type*} {d : ℕ}

def finiteModeCoherentEvaluationCLM (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ)
    (z : Fin d → ℂ) : BosonicFockSpace →L[ℂ] complementOccupationFock b :=
  (coherentOccupationEvaluationCLM (α • z)).comp
    (finiteModeFockFactorization b).toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem finiteModeCoherentEvaluationCLM_apply
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (z : Fin d → ℂ) (u : BosonicFockSpace) :
    finiteModeCoherentEvaluationCLM b α z u = finiteModeCoherentEvaluation b α u z := rfl

/-- The original localized and inverse-frame electron state, with no truncation
of the coherent evaluation or substitution of its residual carrier. -/
def inverseFrameLocalizedElectronState (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (L : ℝ) (u : ElectronPhononSpace) (y : Spatial.EuclideanSpace3) : ElectronPhononSpace :=
  (secondQuantization b (oneBosonModulation y)).symm.toContinuousLinearEquiv.toContinuousLinearMap.compLpL
    2 volume (electronLocalization L y u)

def unshiftedLocalizedCoherentSection (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (L α : ℝ) (u : ElectronPhononSpace) (y : Spatial.EuclideanSpace3) (z : Fin d → ℂ) :
    Lp (complementOccupationFock b) 2 (volume : Measure Spatial.EuclideanSpace3) :=
  (finiteModeCoherentEvaluationCLM b α z).compLpL 2 volume (inverseFrameLocalizedElectronState b L u y)

/-- Localization and the exact inverse coherent frame retain the original cutoff. -/
theorem inverseFrameLocalizedElectronState_cutoff
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L : ℝ) (N : ℕ)
    (u : ElectronPhononSpace) (hu : (cutoff Sector N).compLp u = u) (y : Spatial.EuclideanSpace3) :
    (cutoff Sector N).compLpL 2 volume (inverseFrameLocalizedElectronState b L u y) =
      inverseFrameLocalizedElectronState b L u y := by
  let V := electronLocalization L y u
  let A := (secondQuantization b (oneBosonModulation y)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hV : (cutoff Sector N).compLpL 2 volume V = V :=
    electronLocalization_numberSupport L y N u hu
  have hrep := (cutoff Sector N).coeFn_compLpL V
  change (cutoff Sector N).compLpL 2 volume V =ᵐ[volume] (fun x => cutoff Sector N (V x)) at hrep
  rw [hV] at hrep
  change (cutoff Sector N).compLpL 2 volume (A.compLpL 2 volume V) = A.compLpL 2 volume V
  apply Lp.ext
  filter_upwards [(cutoff Sector N).coeFn_compLpL (A.compLpL 2 volume V),
    A.coeFn_compLpL V,hrep] with x ho ha hv
  rw [ho,ha]
  change cutoff Sector N ((secondQuantization b (oneBosonModulation y)).symm (V x)) =
    (secondQuantization b (oneBosonModulation y)).symm (V x)
  rw [← secondQuantization_inverse_cutoff b (oneBosonModulation y) N]
  rw [← hv]

/-- Existing finite-sum representative lemmas give the literal polynomial AE. -/
theorem finiteCoherentExpansion_Lp_ae {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    {m : ℕ} (F : Finset (Fin m → ℕ))
    (v : (Fin m → ℕ) → Lp S 2 (volume : Measure Spatial.EuclideanSpace3)) (w : Fin m → ℂ) :
    finiteCoherentExpansion F v w =ᵐ[volume]
      (fun x => finiteCoherentExpansion F (fun h => v h x) w) := by
  have hs := (Lp.coeFn_finsetSum F (fun h => finiteGaussianOccupationAmplitude h w • v h)).trans
    (eventuallyEq_sum (fun h _ => Lp.coeFn_smul (finiteGaussianOccupationAmplitude h w) (v h)))
  unfold finiteCoherentExpansion
  filter_upwards [hs] with x hx
  simpa only [Finset.sum_apply,Pi.smul_apply] using hx

/-- The coherent L² class of a physical cutoff state is its finite polynomial,
with no truncation error or conditional domain assertion. -/
theorem finiteModeCoherentEvaluation_electron_eq_finite
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (N : ℕ) (α : ℝ) (z : Fin d → ℂ)
    (Y : ElectronPhononSpace) (hY : (cutoff Sector N).compLpL 2 volume Y = Y) :
    (finiteModeCoherentEvaluationCLM b α z).compLpL 2 volume Y =
      finiteCoherentExpansion (finiteModeHardOccupations d N)
        (fun h => (finiteModeElectronCoefficientCLM b h).compLpL 2 volume Y) (α • z) := by
  have hcut := (cutoff Sector N).coeFn_compLpL Y
  change (cutoff Sector N).compLpL 2 volume Y =ᵐ[volume] (fun x => cutoff Sector N (Y x)) at hcut
  rw [hY] at hcut
  have hc : ∀ᵐ x ∂volume, ∀ h : Fin d → ℕ,
      (finiteModeElectronCoefficientCLM b h).compLpL 2 volume Y x = finiteModeFockFactorization b (Y x) h :=
    ae_all_iff.mpr (fun h => (finiteModeElectronCoefficientCLM b h).coeFn_compLpL Y)
  apply Lp.ext
  filter_upwards [(finiteModeCoherentEvaluationCLM b α z).coeFn_compLpL Y,
    finiteCoherentExpansion_Lp_ae (finiteModeHardOccupations d N)
      (fun h => (finiteModeElectronCoefficientCLM b h).compLpL 2 volume Y) (α • z),hc,hcut] with x ho hf hx hs
  rw [ho,hf,finiteModeCoherentEvaluationCLM_apply,
    finiteModeCoherentEvaluation_eq_finite_of_cutoff b N (Y x) hs.symm α z]
  unfold finiteCoherentExpansion
  apply Finset.sum_congr rfl
  intro h _
  change finiteGaussianOccupationAmplitude h (α • z) • finiteModeFockFactorization b (Y x) h =
    finiteGaussianOccupationAmplitude h (α • z) • ((finiteModeElectronCoefficientCLM b h).compLpL 2 volume Y x)
  rw [hx h]

/-- The graph's value is literally the original localized inverse-frame state. -/
theorem inverseFrameLocalizedElectronGraph_zero
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L : ℝ)
    (G : ResidualElectronSobolevSpace BosonicFockSpace) (y : Spatial.EuclideanSpace3) :
    (inverseFrameLocalizedElectronGraph b L G y).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) =
      inverseFrameLocalizedElectronState b L (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) y := by
  change (secondQuantization b (oneBosonModulation y)).symm.toContinuousLinearEquiv.toContinuousLinearMap.compLpL
      2 volume ((localizedElectronSobolevGraph L G y).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = _
  rw [localizedElectronSobolevGraph_zero]
  rfl

/-- Identification needed before any downstream Gaussian/Fubini application. -/
theorem finiteLocalizedCoherentGraphSection_zero_eq_original
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α : ℝ) (N : ℕ)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hG : (cutoff Sector N).compLp (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
    (y : Spatial.EuclideanSpace3) (z : Fin d → ℂ) :
    (finiteLocalizedCoherentGraphSection b L α N G (y,z)).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) =
      unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) y z := by
  rw [unshiftedLocalizedCoherentSection,finiteModeCoherentEvaluation_electron_eq_finite b N α z _
    (inverseFrameLocalizedElectronState_cutoff b L N _ hG y)]
  change residualElectronComponentCLM (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)
      (finiteCoherentExpansion (finiteModeHardOccupations d N) (localizedFiniteModeElectronGraph b L G y) (α • z)) = _
  simp only [finiteCoherentExpansion,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro h _
  change finiteGaussianOccupationAmplitude h (α • z) •
      (finiteModeElectronCoefficientCLM b h).compLpL 2 volume
        ((inverseFrameLocalizedElectronGraph b L G y).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = _
  rw [inverseFrameLocalizedElectronGraph_zero]

end Spatial.Analysis

end
end

section

/-! Gaussian resolution for the actual finite coherent graph components,
including the original unscaled number-half map. -/
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace Topology
namespace Spatial.Analysis
variable {E S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]

/-- The exact finite Gaussian mass resolution with alpha normalization. -/
theorem finiteCoherentExpansion_resolution_scaled {d : ℕ}
    (α : ℝ) (hα : 0 < α) (F : Finset (Fin d → ℕ)) (v : (Fin d → ℕ) → E) :
    Integrable (fun z : Fin d → ℂ => ‖finiteCoherentExpansion F v (α • z)‖^2) ∧
      (α^2/Real.pi)^d * (∫ z : Fin d → ℂ, ‖finiteCoherentExpansion F v (α • z)‖^2) =
        ∑ h ∈ F, ‖v h‖^2 := by
  let f : (Fin d → ℂ) → ℝ := fun w => ‖finiteCoherentExpansion F v w‖^2
  have hb : Integrable f volume ∧ (∫ w : Fin d → ℂ, f w) = Real.pi^d * ∑ h ∈ F, ‖v h‖^2 := by
    simpa only [pow_zero,one_mul,Finset.range_zero,Finset.prod_empty] using
      finiteCoherentExpansion_radial_moments 0 F v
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

/-- Finite coherent expansion commutes with each actual graph-output CLM. -/
theorem map_finiteCoherentExpansion {d : ℕ} (A : E →L[ℂ] S)
    (F : Finset (Fin d → ℕ)) (v : (Fin d → ℕ) → E) (w : Fin d → ℂ) :
    A (finiteCoherentExpansion F v w) = finiteCoherentExpansion F (fun h => A (v h)) w := by
  simp only [finiteCoherentExpansion,map_sum,map_smul]

theorem finiteCoherentExpansion_operator_resolution_scaled {d : ℕ}
    (α : ℝ) (hα : 0 < α) (F : Finset (Fin d → ℕ)) (v : (Fin d → ℕ) → E) (A : E →L[ℂ] S) :
    Integrable (fun z : Fin d → ℂ => ‖A (finiteCoherentExpansion F v (α • z))‖^2) ∧
      (α^2/Real.pi)^d * (∫ z : Fin d → ℂ, ‖A (finiteCoherentExpansion F v (α • z))‖^2) =
        ∑ h ∈ F, ‖A (v h)‖^2 := by
  simp_rw [map_finiteCoherentExpansion]
  exact finiteCoherentExpansion_resolution_scaled α hα F (fun h => A (v h))

open Spatial.Bosons
variable {J : Type*} {d : ℕ}

/-- The mass and each weak electron derivative of the actual finite section
have exact Gaussian resolution at every localization center. -/
theorem finiteLocalizedCoherentGraphSection_component_resolution
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α : ℝ) (hα : 0 < α) (N : ℕ)
    (G : ResidualElectronSobolevSpace BosonicFockSpace) (y : Spatial.EuclideanSpace3)
    (β : StrongCoupling.Analysis.Sobolev.MultiIndex 1) :
    Integrable (fun z : Fin d → ℂ =>
      ‖(finiteLocalizedCoherentGraphSection b L α N G (y,z)).val β‖^2) ∧
      (α^2/Real.pi)^d * (∫ z : Fin d → ℂ,
        ‖(finiteLocalizedCoherentGraphSection b L α N G (y,z)).val β‖^2) =
        ∑ h ∈ finiteModeHardOccupations d N, ‖(localizedFiniteModeElectronGraph b L G y h).val β‖^2 := by
  have h := finiteCoherentExpansion_operator_resolution_scaled α hα (finiteModeHardOccupations d N)
    (localizedFiniteModeElectronGraph b L G y) (residualElectronComponentCLM β)
  exact h

/-- This uses the existing bounded map of the original complete number graph,
so the number operator and its unscaled normalization are unchanged. -/
theorem finiteCoherentNumberHalfGraph_resolution_scaled {m : ℕ}
    (α : ℝ) (hα : 0 < α) (F : Finset (Fin m → ℕ))
    (v : (Fin m → ℕ) → PhononNumberFormGraph) :
    Integrable (fun z : Fin m → ℂ => ‖numberHalfMap (finiteCoherentExpansion F v (α • z))‖^2) ∧
      (α^2/Real.pi)^m * (∫ z : Fin m → ℂ,
        ‖numberHalfMap (finiteCoherentExpansion F v (α • z))‖^2) = ∑ h ∈ F, ‖numberHalfMap (v h)‖^2 :=
  finiteCoherentExpansion_operator_resolution_scaled α hα F v numberHalfMap

end Spatial.Analysis

end
end
