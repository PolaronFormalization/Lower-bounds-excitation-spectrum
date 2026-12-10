import StrongCoupling.Analysis.Sobolev.Scale
import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Spatial.Analysis.L2Domination
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Energy.ConfigurationWeightedFields
import StrongCoupling.Spatial.Energy.FullSpaceMomentumProductCore

/-!
# Configuration Cutoffs
-/

section

/-! Actual smooth-product inputs and weighted full-space pairings for the
singular-form construction. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Bosons
open Spatial.Analysis

/-- The original physical number graph input of an electron/Fock product. -/
def numberGraphProductInput (φ : ElectronL2) (t : PhononNumberFormGraph) :
    PhysicalNumberWeightedDomain (volume : Measure Spatial.EuclideanSpace3) Sector (1/2) (by norm_num) :=
  numberGraphBochnerUnitary (volume : Measure Spatial.EuclideanSpace3) Sector (1/2) (by norm_num)
    ((ContinuousLinearMap.toSpanSingleton ℂ t).compLp φ)

theorem numberGraphProductInput_fiber_ae (φ : ElectronL2) (t : PhononNumberFormGraph) :
    (numberGraphBochnerUnitary (volume : Measure Spatial.EuclideanSpace3) Sector (1/2) (by norm_num)).symm
      (numberGraphProductInput φ t) =ᵐ[volume] (fun x => φ x • t) := by
  rw [numberGraphProductInput,LinearIsometryEquiv.symm_apply_apply]
  exact (ContinuousLinearMap.toSpanSingleton ℂ t).coeFn_compLp φ

theorem numberGraphProductInput_ambient_ae (φ : ElectronL2) (t : PhononNumberFormGraph) :
    (show (physicalShiftedNumberPower (1/2)).domain from numberGraphProductInput φ t).val =ᵐ[volume]
      (fun x => φ x • numberDomainEmbedding (1/2) (by norm_num) t) := by
  let G := (numberGraphBochnerUnitary (volume : Measure Spatial.EuclideanSpace3) Sector (1/2) (by norm_num)).symm
    (numberGraphProductInput φ t)
  have h := (numberDomainInclusion Sector (1/2) (by norm_num)).coeFn_compLp G
  change numberGraphIncludeL2 (volume : Measure Spatial.EuclideanSpace3) Sector (1/2) (by norm_num) G =ᵐ[volume]
    (fun x => numberDomainInclusion Sector (1/2) (by norm_num) (G x)) at h
  rw [numberGraphInclude_physical_identity] at h
  filter_upwards [h,numberGraphProductInput_fiber_ae φ t] with x hx ht
  rw [hx,ht,map_smul]
  congr 1

theorem numberGraphProductInput_ambient (φ : ElectronL2) (t : PhononNumberFormGraph) :
    (show (physicalShiftedNumberPower (1/2)).domain from numberGraphProductInput φ t).val =
      (ContinuousLinearMap.toSpanSingleton ℂ (numberDomainEmbedding (1/2) (by norm_num) t)).compLp φ := by
  apply Lp.ext
  filter_upwards [numberGraphProductInput_ambient_ae φ t,
    (ContinuousLinearMap.toSpanSingleton ℂ (numberDomainEmbedding (1/2) (by norm_num) t)).coeFn_compLp φ]
      with x hx hy
  exact hx.trans hy.symm

variable (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
  {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
    m n (coordinatePermutation (n+1) (extendSpectator n τ) K) = m n K)

theorem configurationWeightedFullAnnihilation_product_ae
    (g : Spatial.EuclideanSpace3 → OneBoson) (hg : AEStronglyMeasurable g volume)
    {C : ℝ} (hG : ∀ᵐ x ∂volume, ‖g x‖ ≤ C) (φ : ElectronL2) (t : PhononNumberFormGraph) :
    configurationWeightedFullAnnihilation m hm hr hb hp g hg hG (numberGraphProductInput φ t) =ᵐ[volume]
      (fun x => φ x • configurationWeightedAnnihilationHalfMap m hm hr hb hp (g x) t) := by
  filter_upwards [configurationWeightedFullAnnihilation_ae m hm hr hb hp g hg hG (numberGraphProductInput φ t),
    numberGraphProductInput_fiber_ae φ t] with x hx ht
  rw [hx,ht,map_smul]

theorem configurationWeightedFullAnnihilation_product_pairing
    (g : Spatial.EuclideanSpace3 → OneBoson) (hg : AEStronglyMeasurable g volume)
    {C : ℝ} (hG : ∀ᵐ x ∂volume, ‖g x‖ ≤ C) (φ ψ : ElectronL2) (s t : PhononNumberFormGraph) :
    ⟪(show (physicalShiftedNumberPower (1/2)).domain from numberGraphProductInput φ s).val,
      configurationWeightedFullAnnihilation m hm hr hb hp g hg hG (numberGraphProductInput ψ t)⟫_ℂ =
      ∫ x, (star (φ x)*ψ x)*⟪numberDomainEmbedding (1/2) (by norm_num) s,
        configurationWeightedAnnihilationHalfMap m hm hr hb hp (g x) t⟫_ℂ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [numberGraphProductInput_ambient_ae φ s,
    configurationWeightedFullAnnihilation_product_ae m hm hr hb hp g hg hG ψ t] with x hs ht
  rw [hs,ht,inner_smul_left,inner_smul_right]
  simp only [starRingEnd_apply]
  ring

private theorem translatedSmearing_measurable (g : OneBoson) :
    AEStronglyMeasurable (fun x : Spatial.EuclideanSpace3 => StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) volume := by
  have hpair : Continuous (fun x : Spatial.EuclideanSpace3 => (x,g)) :=
    continuous_id.prodMk continuous_const
  have hc : Continuous (fun x : Spatial.EuclideanSpace3 => StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) :=
    Continuous.comp (g := fun au : Spatial.EuclideanSpace3 × OneBoson => StrongCoupling.Analysis.Sobolev.lpTranslation 2 au.1 au.2)
      (f := fun x : Spatial.EuclideanSpace3 => (x,g)) (StrongCoupling.Analysis.Sobolev.continuous_lpTranslation 2 (by norm_num)) hpair
  exact hc.aestronglyMeasurable

private theorem translatedSmearing_bound (g : OneBoson) :
    ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3), ‖StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g‖ ≤ ‖g‖ :=
  Eventually.of_forall (fun x => (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x).norm_map g |>.le)

/-- Actual electron-dependent weighted annihilation with smearing g(y-x). -/
def configurationWeightedTranslatedAnnihilation (g : OneBoson) :
    PhysicalNumberWeightedDomain (volume : Measure Spatial.EuclideanSpace3) Sector (1/2) (by norm_num) →L[ℂ] ElectronPhononSpace :=
  configurationWeightedFullAnnihilation m hm hr hb hp (fun x => StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g)
    (translatedSmearing_measurable g) (translatedSmearing_bound g)

theorem configurationWeightedTranslatedAnnihilation_norm (g : OneBoson) :
    ‖configurationWeightedTranslatedAnnihilation m hm hr hb hp g‖ ≤ ‖g‖*r :=
  configurationWeightedFullAnnihilation_norm m hm hr hb hp _
    (translatedSmearing_measurable g) (translatedSmearing_bound g) (norm_nonneg g)

theorem configurationWeightedTranslatedAnnihilation_product_pairing (g : OneBoson)
    (φ ψ : ElectronL2) (s t : PhononNumberFormGraph) :
    ⟪(show (physicalShiftedNumberPower (1/2)).domain from numberGraphProductInput φ s).val,
      configurationWeightedTranslatedAnnihilation m hm hr hb hp g (numberGraphProductInput ψ t)⟫_ℂ =
      ∫ x, (star (φ x)*ψ x)*⟪numberDomainEmbedding (1/2) (by norm_num) s,
        configurationWeightedAnnihilationHalfMap m hm hr hb hp (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) t⟫_ℂ :=
  configurationWeightedFullAnnihilation_product_pairing m hm hr hb hp _
    (translatedSmearing_measurable g) (translatedSmearing_bound g) φ ψ s t

/-- The finite-band electron integration by parts, now on actual physical
full-space product states and the actual weighted field. -/
theorem configurationWeightedTranslatedAnnihilation_band_product
    (c L M : ℝ) (hL : 0 < L) (hLM : L ≤ M)
    (φ ψ : StrongCoupling.Analysis.Sobolev.Test) (s t : PhononNumberFormGraph) :
    ⟪(show (physicalShiftedNumberPower (1/2)).domain from
        numberGraphProductInput (StrongCoupling.Analysis.Sobolev.Test.toLp 2 φ) s).val,
      configurationWeightedTranslatedAnnihilation m hm hr hb hp
        (physicalInverseNormCutoffSmearing c M (hL.trans_le hLM)-physicalInverseNormCutoffSmearing c L hL)
        (numberGraphProductInput (StrongCoupling.Analysis.Sobolev.Test.toLp 2 ψ) t)⟫_ℂ =
      ∑ j : Fin 3, ∫ x,
        (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j (StrongCoupling.Analysis.Sobolev.Test.mul (StrongCoupling.Analysis.Sobolev.Test.conj φ) ψ)).val x *
        ⟪numberDomainEmbedding (1/2) (by norm_num) s,
          configurationWeightedAnnihilationHalfMap m hm hr hb hp
            (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x (inverseNormCutoffDivergenceField c L M hL j)) t⟫_ℂ := by
  rw [configurationWeightedTranslatedAnnihilation_product_pairing]
  have he : (∫ x, (star (StrongCoupling.Analysis.Sobolev.Test.toLp 2 φ x)*StrongCoupling.Analysis.Sobolev.Test.toLp 2 ψ x)*
      ⟪numberDomainEmbedding (1/2) (by norm_num) s,
        configurationWeightedAnnihilationHalfMap m hm hr hb hp
          (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x (physicalInverseNormCutoffSmearing c M (hL.trans_le hLM)-physicalInverseNormCutoffSmearing c L hL)) t⟫_ℂ) =
      ∫ x, (StrongCoupling.Analysis.Sobolev.Test.mul (StrongCoupling.Analysis.Sobolev.Test.conj φ) ψ).val x *
        ⟪numberDomainEmbedding (1/2) (by norm_num) s,
          configurationWeightedAnnihilationHalfMap m hm hr hb hp
            (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x (physicalInverseNormCutoffSmearing c M (hL.trans_le hLM)-physicalInverseNormCutoffSmearing c L hL)) t⟫_ℂ := by
    apply integral_congr_ae
    filter_upwards [StrongCoupling.Analysis.Sobolev.Test.toLp_ae 2 φ,StrongCoupling.Analysis.Sobolev.Test.toLp_ae 2 ψ] with x hφ hψ
    rw [hφ,hψ]
    rfl
  rw [he]
  exact weightedSmearing_band_integration_by_parts m hm hr hb hp s t c L M hL hLM
    (StrongCoupling.Analysis.Sobolev.Test.mul (StrongCoupling.Analysis.Sobolev.Test.conj φ) ψ)

private theorem conjugateProduct_coordinateDerivative (φ ψ : StrongCoupling.Analysis.Sobolev.Test)
    (j : Fin 3) (x : Spatial.EuclideanSpace3) :
    (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j (StrongCoupling.Analysis.Sobolev.Test.mul (StrongCoupling.Analysis.Sobolev.Test.conj φ) ψ)).val x =
      star ((StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j φ).val x)*ψ.val x+
        star (φ.val x)*(StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j ψ).val x := by
  have hφ : DifferentiableAt ℝ φ.val x := (φ.val.smooth 1).differentiable (by simp) x
  have hψ : DifferentiableAt ℝ ψ.val x := (ψ.val.smooth 1).differentiable (by simp) x
  have hstar : fderiv ℝ (fun y => star (φ.val y)) x (momentumAxis j) =
      star (fderiv ℝ φ.val x (momentumAxis j)) := by
    rw [fderiv_star (𝕜 := ℝ) (f := (φ.val : Spatial.EuclideanSpace3 → ℂ)) (x := x)]
    rfl
  change fderiv ℝ (fun y => star (φ.val y)*ψ.val y) x (momentumAxis j) = _
  rw [fderiv_fun_mul hφ.star hψ]
  simp only [add_apply,smul_apply,smul_eq_mul]
  rw [hstar]
  change star (φ.val x)*(StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j ψ).val x+
    ψ.val x*star ((StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j φ).val x) = _
  ring

/-- The actual adjoint field with translated spatial smearing. -/
def configurationWeightedTranslatedCreation (g : OneBoson) :
    PhysicalNumberWeightedDomain (volume : Measure Spatial.EuclideanSpace3) Sector (1/2) (by norm_num) →L[ℂ] ElectronPhononSpace :=
  configurationWeightedFullCreation m hm hr hb hp (fun x => StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g)
    (translatedSmearing_measurable g) (translatedSmearing_bound g)

theorem configurationWeightedTranslatedCreation_norm (g : OneBoson) :
    ‖configurationWeightedTranslatedCreation m hm hr hb hp g‖ ≤ ‖g‖*r :=
  configurationWeightedFullCreation_norm m hm hr hb hp _
    (translatedSmearing_measurable g) (translatedSmearing_bound g) (norm_nonneg g)

theorem configurationWeightedTranslatedCreation_product_pairing (g : OneBoson)
    (φ ψ : ElectronL2) (s t : PhononNumberFormGraph) :
    ⟪configurationWeightedTranslatedCreation m hm hr hb hp g (numberGraphProductInput φ s),
      (show (physicalShiftedNumberPower (1/2)).domain from numberGraphProductInput ψ t).val⟫_ℂ =
      ∫ x, (star (φ x)*ψ x)*⟪numberDomainEmbedding (1/2) (by norm_num) s,
        configurationWeightedAnnihilationHalfMap m hm hr hb hp (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) t⟫_ℂ := by
  rw [configurationWeightedTranslatedCreation,
    configurationWeightedFull_pairing m hm hr hb hp _ (translatedSmearing_measurable g) (translatedSmearing_bound g)]
  exact configurationWeightedTranslatedAnnihilation_product_pairing m hm hr hb hp g φ ψ s t

private theorem numberGraphProduct_momentum_graph (φ : StrongCoupling.Analysis.Sobolev.Test)
    (s : PhononNumberFormGraph) (j : Fin 3) :
    ((show (physicalShiftedNumberPower (1/2)).domain from numberGraphProductInput (StrongCoupling.Analysis.Sobolev.Test.toLp 2 φ) s).val,
      (ContinuousLinearMap.toSpanSingleton ℂ (numberDomainEmbedding (1/2) (by norm_num) s)).compLp
        ((-Complex.I) • StrongCoupling.Analysis.Sobolev.Test.toLp 2 (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j φ))) ∈
      (electronMomentumCoordinate j).graph := by
  rw [numberGraphProductInput_ambient]
  exact electronMomentumCoordinate_product_graph j φ _

def numberGraphProductMomentumInput (φ : StrongCoupling.Analysis.Sobolev.Test)
    (s : PhononNumberFormGraph) (j : Fin 3) : (electronMomentumCoordinate j).domain :=
  ⟨(show (physicalShiftedNumberPower (1/2)).domain from numberGraphProductInput (StrongCoupling.Analysis.Sobolev.Test.toLp 2 φ) s).val,
    (electronMomentumCoordinate j).mem_domain_of_mem_graph (numberGraphProduct_momentum_graph φ s j)⟩

theorem numberGraphProductMomentumInput_action (φ : StrongCoupling.Analysis.Sobolev.Test)
    (s : PhononNumberFormGraph) (j : Fin 3) :
    electronMomentumCoordinate j (numberGraphProductMomentumInput φ s j) =
      (-Complex.I) • (show (physicalShiftedNumberPower (1/2)).domain from
        numberGraphProductInput (StrongCoupling.Analysis.Sobolev.Test.toLp 2 (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j φ)) s).val := by
  have h := (electronMomentumCoordinate j).mem_graph_snd_inj
    ((electronMomentumCoordinate j).mem_graph (numberGraphProductMomentumInput φ s j))
    (numberGraphProduct_momentum_graph φ s j) rfl
  rw [h,numberGraphProductInput_ambient]
  change (ContinuousLinearMap.toSpanSingleton ℂ (numberDomainEmbedding (1/2) (by norm_num) s)).compLpL 2 volume
      ((-Complex.I) • StrongCoupling.Analysis.Sobolev.Test.toLp 2 (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j φ)) = _
  exact map_smul _ _ _

private theorem translatedAnnihilation_compact_pairing (g : OneBoson)
    (φ ψ : StrongCoupling.Analysis.Sobolev.Test) (s t : PhononNumberFormGraph) :
    ⟪(show (physicalShiftedNumberPower (1/2)).domain from numberGraphProductInput (StrongCoupling.Analysis.Sobolev.Test.toLp 2 φ) s).val,
      configurationWeightedTranslatedAnnihilation m hm hr hb hp g
        (numberGraphProductInput (StrongCoupling.Analysis.Sobolev.Test.toLp 2 ψ) t)⟫_ℂ =
      ∫ x, (star (φ.val x)*ψ.val x)*⟪numberDomainEmbedding (1/2) (by norm_num) s,
        configurationWeightedAnnihilationHalfMap m hm hr hb hp (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) t⟫_ℂ := by
  rw [configurationWeightedTranslatedAnnihilation_product_pairing]
  apply integral_congr_ae
  filter_upwards [StrongCoupling.Analysis.Sobolev.Test.toLp_ae 2 φ,StrongCoupling.Analysis.Sobolev.Test.toLp_ae 2 ψ] with x hφ hψ
  rw [hφ,hψ]

private theorem translatedCreation_compact_pairing (g : OneBoson)
    (φ ψ : StrongCoupling.Analysis.Sobolev.Test) (s t : PhononNumberFormGraph) :
    ⟪configurationWeightedTranslatedCreation m hm hr hb hp g
        (numberGraphProductInput (StrongCoupling.Analysis.Sobolev.Test.toLp 2 φ) s),
      (show (physicalShiftedNumberPower (1/2)).domain from numberGraphProductInput (StrongCoupling.Analysis.Sobolev.Test.toLp 2 ψ) t).val⟫_ℂ =
      ∫ x, (star (φ.val x)*ψ.val x)*⟪numberDomainEmbedding (1/2) (by norm_num) s,
        configurationWeightedAnnihilationHalfMap m hm hr hb hp (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) t⟫_ℂ := by
  rw [configurationWeightedTranslatedCreation_product_pairing]
  apply integral_congr_ae
  filter_upwards [StrongCoupling.Analysis.Sobolev.Test.toLp_ae 2 φ,StrongCoupling.Analysis.Sobolev.Test.toLp_ae 2 ψ] with x hφ hψ
  rw [hφ,hψ]

private theorem translatedField_product_momentum_pairing (g : OneBoson)
    (φ ψ : StrongCoupling.Analysis.Sobolev.Test) (s t : PhononNumberFormGraph) (j : Fin 3) :
    ⟪electronMomentumCoordinate j (numberGraphProductMomentumInput φ s j),
      configurationWeightedTranslatedAnnihilation m hm hr hb hp g
        (numberGraphProductInput (StrongCoupling.Analysis.Sobolev.Test.toLp 2 ψ) t)⟫_ℂ-
    ⟪configurationWeightedTranslatedCreation m hm hr hb hp g
        (numberGraphProductInput (StrongCoupling.Analysis.Sobolev.Test.toLp 2 φ) s),
      electronMomentumCoordinate j (numberGraphProductMomentumInput ψ t j)⟫_ℂ =
    Complex.I * (∫ x,
      (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j (StrongCoupling.Analysis.Sobolev.Test.mul (StrongCoupling.Analysis.Sobolev.Test.conj φ) ψ)).val x *
      ⟪numberDomainEmbedding (1/2) (by norm_num) s,
        configurationWeightedAnnihilationHalfMap m hm hr hb hp (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) t⟫_ℂ) := by
  let f := fun x => ⟪numberDomainEmbedding (1/2) (by norm_num) s,
    configurationWeightedAnnihilationHalfMap m hm hr hb hp (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) t⟫_ℂ
  have hf : Continuous f := by
    simpa only [weightedSmearingPairingReal_apply] using
      weightedSmearingPairingReal_translation_continuous m hm hr hb hp s t g
  let χ₁ := StrongCoupling.Analysis.Sobolev.Test.mul (StrongCoupling.Analysis.Sobolev.Test.conj (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j φ)) ψ
  let χ₂ := StrongCoupling.Analysis.Sobolev.Test.mul (StrongCoupling.Analysis.Sobolev.Test.conj φ) (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j ψ)
  have hi₁ : Integrable (fun x => χ₁.val x*f x) volume :=
    (χ₁.val.continuous.mul hf).integrable_of_hasCompactSupport χ₁.property.mul_right
  have hi₂ : Integrable (fun x => χ₂.val x*f x) volume :=
    (χ₂.val.continuous.mul hf).integrable_of_hasCompactSupport χ₂.property.mul_right
  have hsplit : (∫ x,
      (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j (StrongCoupling.Analysis.Sobolev.Test.mul (StrongCoupling.Analysis.Sobolev.Test.conj φ) ψ)).val x*f x) =
      (∫ x, χ₁.val x*f x)+(∫ x, χ₂.val x*f x) := by
    simp_rw [conjugateProduct_coordinateDerivative,add_mul]
    exact integral_add hi₁ hi₂
  rw [numberGraphProductMomentumInput_action,numberGraphProductMomentumInput_action,
    inner_smul_left,inner_smul_right,
    translatedAnnihilation_compact_pairing m hm hr hb hp,
    translatedCreation_compact_pairing m hm hr hb hp]
  have hI : starRingEnd ℂ (-Complex.I) = Complex.I := by simp
  rw [hI,hsplit]
  change Complex.I*(∫ x, χ₁.val x*f x)-(-Complex.I)*(∫ x, χ₂.val x*f x) = _
  ring

/-- Actual two-cutoff electron identity on smooth product states. The
prefactor -i differs from the fiber identity because g(y-x) differentiates
with the opposite sign in the electron variable. -/
theorem configurationWeightedTranslatedAnnihilation_band_momentum_product
    (c L M : ℝ) (hL : 0 < L) (hLM : L ≤ M)
    (φ ψ : StrongCoupling.Analysis.Sobolev.Test) (s t : PhononNumberFormGraph) :
    ⟪(show (physicalShiftedNumberPower (1/2)).domain from
        numberGraphProductInput (StrongCoupling.Analysis.Sobolev.Test.toLp 2 φ) s).val,
      configurationWeightedTranslatedAnnihilation m hm hr hb hp
        (physicalInverseNormCutoffSmearing c M (hL.trans_le hLM)-physicalInverseNormCutoffSmearing c L hL)
        (numberGraphProductInput (StrongCoupling.Analysis.Sobolev.Test.toLp 2 ψ) t)⟫_ℂ =
    -Complex.I * ∑ j : Fin 3,
      (⟪electronMomentumCoordinate j (numberGraphProductMomentumInput φ s j),
        configurationWeightedTranslatedAnnihilation m hm hr hb hp (inverseNormCutoffDivergenceField c L M hL j)
          (numberGraphProductInput (StrongCoupling.Analysis.Sobolev.Test.toLp 2 ψ) t)⟫_ℂ-
      ⟪configurationWeightedTranslatedCreation m hm hr hb hp (inverseNormCutoffDivergenceField c L M hL j)
          (numberGraphProductInput (StrongCoupling.Analysis.Sobolev.Test.toLp 2 φ) s),
        electronMomentumCoordinate j (numberGraphProductMomentumInput ψ t j)⟫_ℂ) := by
  rw [configurationWeightedTranslatedAnnihilation_band_product m hm hr hb hp c L M hL hLM φ ψ s t]
  simp_rw [translatedField_product_momentum_pairing m hm hr hb hp]
  rw [← Finset.mul_sum]
  simp only [← mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul]

end Spatial.Bosons

end
end

section

/-! Fixed smooth symmetric configuration cutoffs for the common graph core.
Finite products of the existing radial one-particle cutoff have compact
configuration support, preserve permutations, and exhaust the entire sector. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal ContDiff Classical
namespace Spatial.Bosons

def configurationCutoff (n : ℕ) (R : ℝ) (Y : Coordinates n) : ℝ :=
  ∏ i : Fin n, StrongCoupling.Analysis.Sobolev.spatialCutoff R (Y i)

theorem configurationCutoff_nonneg (n : ℕ) (R : ℝ) (Y : Coordinates n) :
    0 ≤ configurationCutoff n R Y :=
  Finset.prod_nonneg (fun i _ => StrongCoupling.Analysis.Sobolev.spatialCutoff_nonneg R (Y i))

theorem configurationCutoff_le_one (n : ℕ) (R : ℝ) (Y : Coordinates n) :
    configurationCutoff n R Y ≤ 1 := by
  exact Finset.prod_le_one₀ (fun i _ => StrongCoupling.Analysis.Sobolev.spatialCutoff_nonneg R (Y i))
    (fun i _ => StrongCoupling.Analysis.Sobolev.spatialCutoff_le_one R (Y i))

theorem configurationCutoff_contDiff (n : ℕ) (R : ℝ) :
    ContDiff ℝ ∞ (configurationCutoff n R) := by
  apply contDiff_prod
  intro i _
  exact (StrongCoupling.Analysis.Sobolev.spatialCutoff_contDiff R).comp (contDiff_apply ℝ (fun _ : Fin n => Spatial.EuclideanSpace3) i)

theorem configurationCutoff_permutation (n : ℕ) (R : ℝ)
    (τ : Equiv.Perm (Fin n)) (Y : Coordinates n) :
    configurationCutoff n R (fun i => Y (τ i)) = configurationCutoff n R Y :=
  Equiv.prod_comp τ (fun i => StrongCoupling.Analysis.Sobolev.spatialCutoff R (Y i))

theorem configurationCutoff_hasCompactSupport (n : ℕ) (R : ℝ) (hR : 0 < R) :
    HasCompactSupport (configurationCutoff n R) := by
  have hc : IsCompact (Set.univ.pi (fun _ : Fin n =>
      Metric.closedBall (0 : Spatial.EuclideanSpace3) (2*R))) :=
    isCompact_univ_pi (fun _ => isCompact_closedBall _ _)
  apply hc.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hc.isClosed
  intro Y hY
  change (∏ i : Fin n, StrongCoupling.Analysis.Sobolev.spatialCutoff R (Y i)) ≠ 0 at hY
  apply Set.mem_pi.mpr
  intro i _
  exact StrongCoupling.Analysis.Sobolev.spatialCutoff_support hR
    (subset_tsupport _ ((Finset.prod_ne_zero_iff.mp hY) i (Finset.mem_univ i)))

/-- Every fixed configuration eventually lies in the region where the
cutoff is exactly one, including the scalar vacuum configuration. -/
theorem configurationCutoff_eventually_eq_one (n : ℕ) (Y : Coordinates n) :
    ∀ᶠ R : ℝ in atTop, configurationCutoff n R Y = 1 := by
  filter_upwards [eventually_ge_atTop (max 1 ‖Y‖)] with R hR
  apply Finset.prod_eq_one
  intro i _
  apply StrongCoupling.Analysis.Sobolev.spatialCutoff_eq_one
    (zero_lt_one.trans_le ((le_max_left 1 ‖Y‖).trans hR))
  exact (norm_le_pi_norm Y i).trans ((le_max_right 1 ‖Y‖).trans hR)

theorem configurationCutoff_tendsto (n : ℕ) (Y : Coordinates n) :
    Tendsto (fun R : ℝ => configurationCutoff n R Y) atTop (𝓝 1) :=
  Filter.Tendsto.congr' (Filter.EventuallyEq.symm (configurationCutoff_eventually_eq_one n Y)) tendsto_const_nhds

/-- Exact total-direction product rule for the symmetric spatial cutoff. -/
theorem configurationCutoff_fderiv (n : ℕ) (R : ℝ) (Y V : Coordinates n) :
    fderiv ℝ (configurationCutoff n R) Y V =
      ∑ i : Fin n, (∏ k ∈ Finset.univ.erase i, StrongCoupling.Analysis.Sobolev.spatialCutoff R (Y k)) *
        fderiv ℝ (StrongCoupling.Analysis.Sobolev.spatialCutoff R) (Y i) (V i) := by
  have hf (i : Fin n) : HasFDerivAt
      (fun Z : Coordinates n => StrongCoupling.Analysis.Sobolev.spatialCutoff R (Z i))
      ((fderiv ℝ (StrongCoupling.Analysis.Sobolev.spatialCutoff R) (Y i)).comp
        (ContinuousLinearMap.proj i)) Y :=
    ((StrongCoupling.Analysis.Sobolev.spatialCutoff_contDiff R).differentiable (by simp)).differentiableAt.hasFDerivAt.comp Y
      (ContinuousLinearMap.proj i : Coordinates n →L[ℝ] Spatial.EuclideanSpace3).hasFDerivAt
  have h := (HasFDerivAt.finsetProd (u := (Finset.univ : Finset (Fin n))) (fun i _ => hf i)).fderiv
  rw [show fderiv ℝ (configurationCutoff n R) Y = _ from h]
  simp only [sum_apply,smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,smul_eq_mul]

/-- The precise C_n/R total-derivative estimate needed by the spatial
cutoff step; only the already verified one-particle derivative bound is used. -/
theorem configurationCutoff_totalDerivative_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R > 0, ∀ Y : Coordinates n, ∀ j : Fin 3,
      ‖fderiv ℝ (configurationCutoff n R) Y (fun _ => Spatial.Analysis.momentumAxis j)‖ ≤ C * R⁻¹ := by
  obtain ⟨C,hC,hb⟩ := StrongCoupling.Analysis.Sobolev.spatialCutoff_derivative_bound 1
  refine ⟨n*C,mul_nonneg (Nat.cast_nonneg n) hC,?_⟩
  intro R hR Y j
  rw [configurationCutoff_fderiv]
  have hterm (i : Fin n) :
      ‖(∏ k ∈ Finset.univ.erase i, StrongCoupling.Analysis.Sobolev.spatialCutoff R (Y k)) *
        fderiv ℝ (StrongCoupling.Analysis.Sobolev.spatialCutoff R) (Y i) (Spatial.Analysis.momentumAxis j)‖ ≤ C * R⁻¹ := by
    have hp0 : 0 ≤ ∏ k ∈ Finset.univ.erase i, StrongCoupling.Analysis.Sobolev.spatialCutoff R (Y k) :=
      Finset.prod_nonneg (fun k _ => StrongCoupling.Analysis.Sobolev.spatialCutoff_nonneg R (Y k))
    have hp1 : (∏ k ∈ Finset.univ.erase i, StrongCoupling.Analysis.Sobolev.spatialCutoff R (Y k)) ≤ 1 :=
      Finset.prod_le_one₀ (fun k _ => StrongCoupling.Analysis.Sobolev.spatialCutoff_nonneg R (Y k))
        (fun k _ => StrongCoupling.Analysis.Sobolev.spatialCutoff_le_one R (Y k))
    have hdf : ‖fderiv ℝ (StrongCoupling.Analysis.Sobolev.spatialCutoff R) (Y i)‖ ≤ C * R⁻¹ := by
      simpa only [norm_iteratedFDeriv_one,pow_one] using hb R hR (Y i)
    have hd := (fderiv ℝ (StrongCoupling.Analysis.Sobolev.spatialCutoff R) (Y i)).le_opNorm
      (Spatial.Analysis.momentumAxis j)
    rw [Spatial.Analysis.momentumAxis_norm,mul_one] at hd
    rw [norm_mul,Real.norm_of_nonneg hp0]
    calc
      _ ≤ 1 * (C * R⁻¹) := mul_le_mul hp1 (hd.trans hdf) (norm_nonneg _) (by norm_num)
      _ = _ := one_mul _
  calc
    _ ≤ ∑ i : Fin n, ‖(∏ k ∈ Finset.univ.erase i, StrongCoupling.Analysis.Sobolev.spatialCutoff R (Y k)) *
        fderiv ℝ (StrongCoupling.Analysis.Sobolev.spatialCutoff R) (Y i) (Spatial.Analysis.momentumAxis j)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin n, C * R⁻¹ := Finset.sum_le_sum (fun i _ => hterm i)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

def configurationCutoffCoefficient (R : ℝ) (n : ℕ) (Y : Coordinates n) : ℂ :=
  (configurationCutoff n R Y : ℝ)

theorem configurationCutoffCoefficient_measurable (R : ℝ) (n : ℕ) :
    Measurable (configurationCutoffCoefficient R n) :=
  (configurationCutoff_contDiff n R).continuous.measurable.complex_ofReal

theorem configurationCutoffCoefficient_bound (R : ℝ) (n : ℕ) (Y : Coordinates n) :
    ‖configurationCutoffCoefficient R n Y‖ ≤ (1 : ℝ) := by
  change ‖(configurationCutoff n R Y : ℂ)‖ ≤ 1
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (configurationCutoff_nonneg n R Y)]
  exact configurationCutoff_le_one n R Y

theorem configurationCutoffCoefficient_permutation (R : ℝ) (n : ℕ)
    (τ : Equiv.Perm (Fin n)) (Y : Coordinates n) :
    configurationCutoffCoefficient R n (fun i => Y (τ i)) = configurationCutoffCoefficient R n Y :=
  congrArg Complex.ofReal (configurationCutoff_permutation n R τ Y)

def configurationCutoffSectorMap (R : ℝ) (n : ℕ) : Sector n →L[ℂ] Sector n :=
  sectorSpatialMultiplier (configurationCutoffCoefficient R)
    (configurationCutoffCoefficient_measurable R) (configurationCutoffCoefficient_bound R)
    (configurationCutoffCoefficient_permutation R) n

def configurationCutoffMap (R : ℝ) : BosonicFockSpace →L[ℂ] BosonicFockSpace :=
  fockSpatialMultiplier (configurationCutoffCoefficient R) (configurationCutoffCoefficient_measurable R)
    zero_le_one (configurationCutoffCoefficient_bound R) (configurationCutoffCoefficient_permutation R)

theorem configurationCutoffSectorMap_norm (R : ℝ) (n : ℕ) :
    ‖configurationCutoffSectorMap R n‖ ≤ 1 :=
  sectorSpatialMultiplier_norm _ _ zero_le_one _ _ n

theorem configurationCutoffMap_norm (R : ℝ) : ‖configurationCutoffMap R‖ ≤ 1 :=
  fockSpatialMultiplier_norm _ _ zero_le_one _ _

theorem configurationCutoffSectorMap_ae (R : ℝ) (n : ℕ) (u : Sector n) :
    (fun Y => configurationCutoffCoefficient R n Y • SpatialInteraction.physicalSector n u Y) =ᵐ[sectorMeasure n]
      SpatialInteraction.physicalSector n (configurationCutoffSectorMap R n u) :=
  sectorSpatialMultiplier_ae _ _ _ _ n u

/-- The existing dominated L² theorem gives convergence on each original
sector, with no finite-volume assumption on configuration space. -/
theorem configurationCutoffSectorMap_tendsto (n : ℕ) (u : Sector n) :
    Tendsto (fun l : ℕ => configurationCutoffSectorMap ((l : ℝ)+1) n u) atTop (𝓝 u) := by
  let v := SpatialInteraction.physicalSector n u
  let fs (l : ℕ) (Y : Coordinates n) := configurationCutoffCoefficient ((l : ℝ)+1) n Y • v Y
  have hm (l : ℕ) : AEStronglyMeasurable (fs l) (sectorMeasure n) :=
    (configurationCutoffCoefficient_measurable ((l : ℝ)+1) n).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable v)
  have hl : ∀ᵐ Y ∂sectorMeasure n, Tendsto (fun l => fs l Y) atTop (𝓝 (v Y)) := by
    apply Eventually.of_forall
    intro Y
    have hR : Tendsto (fun l : ℕ => (l : ℝ)+1) atTop atTop :=
      by
        have hn : Tendsto (fun l : ℕ => (l : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
        apply tendsto_atTop.mpr
        intro a
        filter_upwards [hn.eventually (eventually_ge_atTop a)] with l hl
        linarith
    have hc := (Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((configurationCutoff_tendsto n Y).comp hR)).smul_const (v Y)
    simpa only [Function.comp_def,fs,configurationCutoffCoefficient,Complex.ofReal_one,one_smul] using hc
  have hg : Measurable (fun Y => ‖v Y‖) := (Lp.stronglyMeasurable v).measurable.norm
  have hi : Integrable (fun Y => ‖v Y‖ ^ 2) (sectorMeasure n) :=
    (Lp.memLp v).integrable_norm_pow (p := 2) (by norm_num)
  have hb (l : ℕ) : ∀ᵐ Y ∂sectorMeasure n, ‖fs l Y‖ ≤ ‖v Y‖ := by
    apply Eventually.of_forall
    intro Y
    exact (norm_smul _ _).le.trans ((mul_le_mul_of_nonneg_right
      (configurationCutoffCoefficient_bound ((l : ℝ)+1) n Y) (norm_nonneg (v Y))).trans_eq (one_mul _))
  obtain ⟨hs,hf,ht⟩ := Spatial.Analysis.dominated_l2_convergence (𝕜 := ℂ) hm hl hg hi hb
  have he (l : ℕ) : (hs l).toLp (fs l) =
      SpatialInteraction.physicalSector n (configurationCutoffSectorMap ((l : ℝ)+1) n u) := by
    apply Lp.ext
    exact (hs l).coeFn_toLp.trans (configurationCutoffSectorMap_ae ((l : ℝ)+1) n u)
  have he0 : hf.toLp (fun Y => v Y) = v := by
    apply Lp.ext
    exact hf.coeFn_toLp
  apply (SpatialInteraction.physicalSector n).isometry.tendsto_nhds_iff.mpr
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def,he,he0] using ht

/-- Strong exhaustion of the actual Fock space by the configuration cutoffs. -/
theorem configurationCutoffMap_tendsto (u : BosonicFockSpace) :
    Tendsto (fun l : ℕ => configurationCutoffMap ((l : ℝ)+1) u) atTop (𝓝 u) :=
  Spatial.HilbertSpace.diagonalMap_tendsto
    (fun l n => configurationCutoffSectorMap ((l : ℝ)+1) n)
    (fun l n => configurationCutoffSectorMap_norm _ _) configurationCutoffSectorMap_tendsto u

end Spatial.Bosons

end
end
