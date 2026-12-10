import ExcitationLowerBound.Ground.Preparation.ApproximateGroundStatePreparation
import ExcitationLowerBound.Ground.Preparation.PhysicalAlphaGraphNorms
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Energy.ConfigurationWeightedFields
import StrongCoupling.Spatial.Fock.NumberConjugation

/-!
# Bounded Density Kernels
-/

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- Source relative-bottom preparation in ANY fixed positive inner tube.
This permits the source choice of tube after the classical overlap tolerance. -/
theorem exists_approximateGroundStatePreparation_radius (δ : ℝ) (hδ : 0 < δ) :
    ∃ C₁ C A : ℝ, 0 < C₁ ∧ 0 < C ∧ 1 ≤ A ∧
      ∀ (α : ℝ) (hα : 1 ≤ α), A ≤ α → ∃ z : FreeFormDomain,
        ‖z.val‖=1 ∧
        (fullSpacePhysicalForm α hα (show freeFormOperator.domain from z)
          (show freeFormOperator.domain from z)).re ≤ fullSpacePhysicalBottom α hα+C*α⁻¹^4 ∧
        (∀ n : ℕ, C₁*α^2 < (n:ℝ) → bochnerCoordinate volume Sector n z.val=0) ∧
        JointConfigurationSupported z.val
          {x | empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) x < δ} := by
  obtain ⟨C₁,D,A₀,hC₁,hD,hA₀,hnumber⟩ := exists_number_prepared_approximate_bottom
  obtain ⟨ι,B,_⟩ := exists_hilbertBasis ℂ OneBoson
  obtain ⟨Cg,hCg,hgap⟩ := fullSpaceExteriorGap B C₁ (δ/2) hC₁.le (by positivity)
  let g := exteriorGapSize Cg
  have hg : 0 < g := (exteriorGap_rates Cg hCg).1
  obtain ⟨K,hK,hbudgetAll⟩ := fullSpacePhysical_energy_budget D
  let F := physicalConfigurationIMSConstant*(4*Real.pi^2*δ⁻¹^2)*(K+1)
  have hF : 0 ≤ F := by
    have hI := physicalConfigurationIMSConstant_pos
    dsimp only [F]
    positivity
  obtain ⟨A₁,hA₁,hrate⟩ := exists_inverseFourth_threshold (2*(D+F+1)) g hg
  let A := max A₀ (max (exteriorGapThreshold Cg) A₁)
  have hA : 1 ≤ A := hA₀.trans (le_max_left _ _)
  refine ⟨C₁,D+2*F,A,hC₁,by positivity,hA,?_⟩
  intro α hα hlarge
  have hαpos : 0 < α := by linarith only [hα]
  have hlarge₀ : A₀ ≤ α := (le_max_left _ _).trans hlarge
  have hlargeg : exteriorGapThreshold Cg ≤ α :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hlarge
  have hlarge₁ : A₁ ≤ α := ((le_max_right _ _).trans (le_max_right _ _)).trans hlarge
  obtain ⟨u,hu,he,hwindow⟩ := hnumber α hα hlarge₀
  let v := densityPartitionInnerFormInput α δ u
  let w := densityPartitionOuterFormInput α δ u
  let E := fullSpacePhysicalBottom α hα
  let τ := α⁻¹^4
  let β := ‖w.val‖^2
  let q := (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u) (show freeFormOperator.domain from u)).re
  let qX := (fullSpacePhysicalForm α hα (show freeFormOperator.domain from v) (show freeFormOperator.domain from v)).re
  let qY := (fullSpacePhysicalForm α hα (show freeFormOperator.domain from w) (show freeFormOperator.domain from w)).re
  have hτ : 0 ≤ τ := by dsimp only [τ]; positivity
  have hτone : τ ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hαpos.le) ((inv_le_one₀ hαpos).mpr hα)
  have hβ : 0 ≤ β := sq_nonneg _
  have hEcap : q ≤ StrongCoupling.Pekar.massEnergy 1+D := by
    have hE := fullSpacePhysicalBottom_le_ePek α hα
    have hprod := mul_le_mul_of_nonneg_left hτone hD.le
    change q ≤ E+D*τ at he
    dsimp only [E] at he
    nlinarith only [he,hE,hprod]
  have hbudget := hbudgetAll α hα u hu hEcap
  have hnorm := densityPartitionFormInputs_norm α δ u
  rw [hu,one_pow] at hnorm
  have hvnorm : ‖v.val‖^2=1-β := by dsimp only [v,β,w]; linarith only [hnorm]
  have hX : E*(1-β) ≤ qX := by
    have h := fullSpacePhysicalBottom_lower_bound α hα v
    rw [hvnorm] at h
    exact h
  have hY : (E+g)*β ≤ qY := by
    have hg' := hgap α hα hlargeg w
      (densityPartitionOuterFormInput_preserves_window α δ (C₁*α^2) u hwindow)
      (densityPartitionOuterFormInput_supported α δ hδ u)
    have hEY : E+g ≤ StrongCoupling.Pekar.massEnergy 1+g := by
      have h := fullSpacePhysicalBottom_le_ePek α hα
      dsimp only [E]
      linarith only [h]
    exact (mul_le_mul_of_nonneg_right hEY hβ).trans hg'
  let κ := 4*Real.pi^2*δ⁻¹^2*α⁻¹^4
  have hκ : 0 ≤ κ := by dsimp only [κ]; positivity
  have herr := densityPartitionFormInputs_error α δ hα hδ u
  rw [hu,one_pow] at herr
  have hbudget' :
      ‖freeMomentumModulus ⟨u.val,freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖^2+
        α⁻¹^2*‖physicalNumberPower (1/2) (uniformRootInput u)‖^2+1 ≤ K+1 := by
    linarith only [hbudget]
  have hm := mul_le_mul_of_nonneg_left hbudget'
    (mul_nonneg physicalConfigurationIMSConstant_pos.le hκ)
  have hfactor : physicalConfigurationIMSConstant*κ*(K+1)=F*τ := by dsimp only [F,κ,τ]; ring
  have herr' : |qX+qY-q| ≤ F*τ := herr.trans (hm.trans_eq hfactor)
  have hloc : qX+qY ≤ q+F*τ := by
    have h := (abs_le.mp herr').2
    linarith only [h]
  have hq : q ≤ E+D*τ := he
  have hsmall : 2*(D+F+1)*τ ≤ g := hrate α hlarge₁
  obtain ⟨hhalf,henergy⟩ := exactBottomLocalization_rate hg hD.le hF hτ hβ hsmall hX hY hq hloc
  have hv : v.val ≠ 0 := by
    intro hz
    have hn : ‖v.val‖^2=0 := by rw [hz,norm_zero]; norm_num
    nlinarith only [hvnorm,hn,hhalf]
  let z : FreeFormDomain := ((‖v.val‖⁻¹:ℝ):ℂ) • v
  have hz : ‖z.val‖=1 := freeFormDomain_normalized_val_norm v hv
  refine ⟨z,hz,?_,?_,?_⟩
  · have hden : 0 < 1-β := by linarith only [hhalf]
    have hmul := (div_le_iff₀ hden).mp henergy
    have hnormform := fullSpacePhysicalForm_normalization α hα v hv
    rw [hvnorm] at hnormform
    apply (mul_le_mul_iff_right₀ hden).mp
    calc
      _ = qX := hnormform.symm
      _ ≤ (E+(D+2*F)*τ)*(1-β) := hmul
      _ = _ := mul_comm _ _
  · intro n hn
    have hvwin : bochnerCoordinate volume Sector n v.val=0 :=
      densityPartitionInnerFormInput_preserves_window α δ (C₁*α^2) u hwindow n hn
    change bochnerCoordinate volume Sector n (((‖v.val‖⁻¹:ℝ):ℂ) • v.val)=0
    rw [map_smul,hvwin,smul_zero]
  · exact jointConfigurationSupported_smul _ v.val _
      (densityPartitionInnerFormInput_supported α δ hδ u)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators
variable (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
  {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
    m n (coordinatePermutation (n+1) (extendSpectator n τ) K) = m n K)

/-- Keep the original shifted-number graph norm rather than absorbing it
into the entire energy graph. -/
theorem weightedFullAnnihilationForm_diagonal_number_bound (g : OneBoson) (u : FreeFormDomain) :
    ‖weightedFullAnnihilationForm m hm hr hb hp g u u‖ ≤
      (‖g‖ * r) * ‖u.val‖ * ‖freeFormNumberMap u‖ := by
  rw [weightedFullAnnihilationForm_apply, freeFormDomainInclusion_apply]
  have ha := ((configurationWeightedTranslatedAnnihilation m hm hr hb hp g).le_opNorm
    (freeFormNumberMap u)).trans
      (mul_le_mul_of_nonneg_right
        (configurationWeightedTranslatedAnnihilation_norm m hm hr hb hp g)
        (norm_nonneg (freeFormNumberMap u)))
  calc
    _ ≤ ‖u.val‖ * ‖configurationWeightedTranslatedAnnihilation m hm hr hb hp g
      (freeFormNumberMap u)‖ := norm_inner_le_norm _ _
    _ ≤ ‖u.val‖ * ((‖g‖ * r) * ‖freeFormNumberMap u‖) :=
      mul_le_mul_of_nonneg_left ha (norm_nonneg _)
    _ = _ := by ring

/-- Original cutoff interaction: uniform product bound with the electron
kinetic and unscaled number norms kept separate. -/
theorem weightedFullAnnihilationForm_cutoff_product_bound (c M : ℝ) (hM : 1 ≤ M)
    (u : FreeFormDomain) :
    ‖weightedFullAnnihilationForm m hm hr hb hp
      (physicalInverseNormCutoffSmearing c M (by linarith)) u u‖ ≤
    (r * ‖physicalInverseNormCutoffSmearing c 1 (by norm_num)‖ * ‖u.val‖ +
      6 * r * (Real.sqrt (14 * unitBallVolume) * |c|) *
        ‖freeMomentumModulus (freeFormMomentumModulusInput u)‖) * ‖freeFormNumberMap u‖ := by
  let gM := physicalInverseNormCutoffSmearing c M (by linarith)
  let g1 := physicalInverseNormCutoffSmearing c 1 (by norm_num)
  have hl := weightedFullAnnihilationForm_diagonal_number_bound m hm hr hb hp g1 u
  have ht := weightedFullAnnihilationForm_mixed_band_bound m hm hr hb hp c 1 M (by norm_num) hM u u
  have he := congrArg (fun B => B u u)
    (weightedFullAnnihilationForm_sub m hm hr hb hp gM g1)
  rw [he] at ht
  have htri : ‖weightedFullAnnihilationForm m hm hr hb hp gM u u‖ ≤
      ‖weightedFullAnnihilationForm m hm hr hb hp g1 u u‖ +
      ‖weightedFullAnnihilationForm m hm hr hb hp gM u u -
        weightedFullAnnihilationForm m hm hr hb hp g1 u u‖ := by
    have heq : weightedFullAnnihilationForm m hm hr hb hp gM u u =
        weightedFullAnnihilationForm m hm hr hb hp g1 u u +
          (weightedFullAnnihilationForm m hm hr hb hp gM u u -
            weightedFullAnnihilationForm m hm hr hb hp g1 u u) := by abel
    calc
      _ = _ := congrArg norm heq
      _ ≤ _ := norm_add_le _ _
  simp only [Real.sqrt_one, div_one] at ht
  calc
    _ ≤ _ := htri.trans (add_le_add hl ht)
    _ = _ := by dsimp only [g1]; ring

/-- Pass the actual ultraviolet norm limit without losing the product of
electron kinetic and original shifted-number norms. -/
theorem weightedFullAlphaSingularAnnihilationForm_product_bound
    (c α : ℝ) (ha : 1 ≤ α) (u : FreeFormDomain) :
    ‖weightedFullAlphaSingularAnnihilationForm m hm hr hb hp α ha c
      (alphaFullFormGraphMap α (by linarith) u) (alphaFullFormGraphMap α (by linarith) u)‖ ≤
    α⁻¹ * (r * ‖physicalInverseNormCutoffSmearing c 1 (by norm_num)‖ * ‖u.val‖ +
      6 * r * (Real.sqrt (14 * unitBallVolume) * |c|) *
        ‖freeMomentumModulus (freeFormMomentumModulusInput u)‖) * ‖freeFormNumberMap u‖ := by
  have ht := (weightedFullAlphaSingularAnnihilationForm_value_tendsto m hm hr hb hp α ha c u).norm
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop (⟨1, by norm_num⟩ : PositiveCutoff)] with ℓ hℓ
  rw [weightedFullAlphaAnnihilationForm_original, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (by linarith : 0 ≤ α))]
  have hbnd := weightedFullAnnihilationForm_cutoff_product_bound m hm hr hb hp c ℓ.val hℓ u
  exact (mul_le_mul_of_nonneg_left hbnd (inv_nonneg.mpr (by linarith))).trans_eq (by ring)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Bosons

/-- Sector average of the literal bounded one-particle test. Its vacuum value
is zero, so composition with N gives the unnormalized density sum. -/
def boundedDensitySectorMean (g : Spatial.EuclideanSpace3 → ℝ) (n : ℕ)
    (Y : Coordinates n) : ℝ := (n : ℝ)⁻¹ * ∑ i, g (Y i)

theorem boundedDensitySectorMean_measurable (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (n : ℕ) : Measurable (boundedDensitySectorMean g n) := by
  change Measurable (fun Y : Coordinates n => (n : ℝ)⁻¹ * ∑ i : Fin n, g (Y i))
  have hs : Measurable (fun Y : Coordinates n => ∑ i : Fin n, g (Y i)) := by
    fun_prop
  exact measurable_const.mul hs

theorem boundedDensitySectorMean_bound (g : Spatial.EuclideanSpace3 → ℝ)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C) (n : ℕ) (Y : Coordinates n) :
    |boundedDensitySectorMean g n Y| ≤ C := by
  by_cases hn : n = 0
  · subst n
    simpa [boundedDensitySectorMean] using hC
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hs : |∑ i, g (Y i)| ≤ (n : ℝ) * C := by
    calc
      _ ≤ ∑ i, |g (Y i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin n, C := Finset.sum_le_sum (fun i _ => hb (Y i))
      _ = _ := by simp
  unfold boundedDensitySectorMean
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hp.le)]
  calc
    _ ≤ (n : ℝ)⁻¹ * ((n : ℝ) * C) := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hp.le)
    _ = C := by rw [← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]

theorem boundedDensitySectorMean_perm (g : Spatial.EuclideanSpace3 → ℝ)
    (n : ℕ) (τ : Equiv.Perm (Fin n)) (Y : Coordinates n) :
    boundedDensitySectorMean g n (fun i => Y (τ i)) = boundedDensitySectorMean g n Y := by
  unfold boundedDensitySectorMean
  congr 1
  exact Equiv.sum_comp τ (fun i => g (Y i))

def boundedDensityMean (g : Spatial.EuclideanSpace3 → ℝ) (hg : Measurable g)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C) :
    BosonicFockSpace →L[ℂ] BosonicFockSpace :=
  fockSpatialMultiplier (fun n Y => (boundedDensitySectorMean g n Y : ℂ))
    (fun n => Complex.continuous_ofReal.measurable.comp (boundedDensitySectorMean_measurable g hg n))
    hC (fun n Y => by simpa only [Complex.norm_real, Real.norm_eq_abs] using
      boundedDensitySectorMean_bound g C hC hb n Y)
    (fun n τ Y => congrArg Complex.ofReal (boundedDensitySectorMean_perm g n τ Y))

theorem boundedDensityMean_opNorm (g : Spatial.EuclideanSpace3 → ℝ) (hg : Measurable g)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C) :
    ‖boundedDensityMean g hg C hC hb‖ ≤ C := fockSpatialMultiplier_norm _ _ _ _ _

/-- Native dGamma(g) on the original maximal strong number domain. -/
def boundedDensityOnNumber (g : Spatial.EuclideanSpace3 → ℝ) (hg : Measurable g)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C) (u : numberOperator.domain) :
    BosonicFockSpace := boundedDensityMean g hg C hC hb (numberOperator u)

theorem boundedDensityOnNumber_bound (g : Spatial.EuclideanSpace3 → ℝ) (hg : Measurable g)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C) (u : numberOperator.domain) :
    ‖boundedDensityOnNumber g hg C hC hb u‖ ≤ C * ‖numberOperator u‖ :=
  ((boundedDensityMean g hg C hC hb).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (boundedDensityMean_opNorm g hg C hC hb) (norm_nonneg _))

/-- Continuity in the original complete (N+1) graph, for the source core
extension of the strong density Weyl identity. -/
def boundedDensityStrongMap (g : Spatial.EuclideanSpace3 → ℝ) (hg : Measurable g)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C) :
    NumberWeightedDomain Sector 1 zero_le_one →L[ℂ] BosonicFockSpace :=
  (boundedDensityMean g hg C hC hb).comp numberDomainNumber

theorem boundedDensityStrongMap_action (g : Spatial.EuclideanSpace3 → ℝ) (hg : Measurable g)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C)
    (u : NumberWeightedDomain Sector 1 zero_le_one) :
    boundedDensityStrongMap g hg C hC hb u =
      boundedDensityOnNumber g hg C hC hb (numberDomainNumberInput u) := by
  change boundedDensityMean g hg C hC hb (numberDomainNumber u) = _
  rw [numberDomainNumber_apply]
  rfl

end Spatial.Bosons

end
end

section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Bosons

theorem boundedDensityMean_kernel (g : Spatial.EuclideanSpace3 → ℝ) (hg : Measurable g)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C) (u : BosonicFockSpace) (n : ℕ) :
    ∀ᵐ Y ∂sectorMeasure n,
      SpatialInteraction.physicalSector n (boundedDensityMean g hg C hC hb u n) Y =
        (boundedDensitySectorMean g n Y : ℂ) • SpatialInteraction.physicalSector n (u n) Y :=
  (fockSpatialMultiplier_ae _ _ _ _ _ u n).symm

theorem boundedDensitySectorMean_mul_number (g : Spatial.EuclideanSpace3 → ℝ)
    (n : ℕ) (Y : Coordinates n) :
    boundedDensitySectorMean g n Y * (n : ℝ) = ∑ i, g (Y i) := by
  by_cases hn : n = 0
  · subst n
    simp [boundedDensitySectorMean]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  unfold boundedDensitySectorMean
  field_simp [hn']

/-- Literal original configuration action of dGamma(g), including vacuum. -/
theorem boundedDensityOnNumber_kernel (g : Spatial.EuclideanSpace3 → ℝ) (hg : Measurable g)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C) (u : numberOperator.domain) (n : ℕ) :
    ∀ᵐ Y ∂sectorMeasure n,
      SpatialInteraction.physicalSector n (boundedDensityOnNumber g hg C hC hb u n) Y =
        ((∑ i, g (Y i) : ℝ) : ℂ) • SpatialInteraction.physicalSector n (u.val n) Y := by
  have hn : SpatialInteraction.physicalSector n (numberOperator u n) =
      (n : ℂ) • SpatialInteraction.physicalSector n (u.val n) := by
    rw [numberDiagonal_apply, map_smul]
  have hs := Lp.coeFn_smul (n : ℂ) (SpatialInteraction.physicalSector n (u.val n))
  filter_upwards [boundedDensityMean_kernel g hg C hC hb (numberOperator u) n, hs] with Y hY hS
  change SpatialInteraction.physicalSector n (boundedDensityMean g hg C hC hb (numberOperator u) n) Y = _
  rw [hY, hn, hS]
  change (boundedDensitySectorMean g n Y : ℂ) •
    ((n : ℂ) • (SpatialInteraction.physicalSector n (u.val n) Y : ℂ)) = _
  rw [smul_smul]
  have he : (boundedDensitySectorMean g n Y : ℂ) * (n : ℂ) =
      ((∑ i, g (Y i) : ℝ) : ℂ) := by
    exact_mod_cast boundedDensitySectorMean_mul_number g n Y
  rw [he]

end Spatial.Bosons

end
end
