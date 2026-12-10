import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Spatial.Energy.WeightedFullSpaceFormGraph
import StrongCoupling.Spatial.Operators.UniformFormLimit

/-!
# Hermitian Cutoff Forms
-/

section

/-! Mixed physical ultraviolet estimates, retaining the kinetic and
unscaled shifted-number actions separately for uniform alpha bounds. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Bosons
open Spatial.Analysis

def freeFormMomentumModulusInput (u : FreeFormDomain) : freeMomentumModulus.domain :=
  ⟨(show freeFormOperator.domain from u).val,freeForm_momentum_mem (show freeFormOperator.domain from u)⟩

theorem freeFormMomentumMap_modulus_bound (j : Fin 3) (u : FreeFormDomain) :
    ‖freeFormMomentumMap j u‖ ≤ ‖freeMomentumModulus (freeFormMomentumModulusInput u)‖ := by
  obtain ⟨hj,hb⟩ := electronMomentumCoordinate_modulus_bound j (freeFormMomentumModulusInput u)
  change ‖electronMomentumCoordinate j (freeFormMomentumInputLinear j u)‖ ≤ _ at hb
  exact hb

theorem freeFormNumberMap_norm_eq_shifted (u : FreeFormDomain) :
    ‖freeFormNumberMap u‖ = ‖physicalShiftedNumberPower (1/2)
      (show (physicalShiftedNumberPower (1/2)).domain from freeFormNumberMap u)‖ := by
  rw [Spatial.HilbertSpace.weightedDomain_norm]
  rfl

variable (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
  {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
    m n (coordinatePermutation (n+1) (extendSpectator n τ) K) = m n K)

private theorem momentumForm_mixed_bound (g : OneBoson) (j : Fin 3) (s t : FreeFormDomain) :
    ‖weightedFullMomentumForm m hm hr hb hp g j s t‖ ≤ r*‖g‖*
      (‖freeMomentumModulus (freeFormMomentumModulusInput s)‖*‖freeFormNumberMap t‖+
        ‖freeFormNumberMap s‖*‖freeMomentumModulus (freeFormMomentumModulusInput t)‖) := by
  have hA : ‖configurationWeightedTranslatedAnnihilation m hm hr hb hp g (freeFormNumberMap t)‖ ≤
      (‖g‖*r)*‖freeFormNumberMap t‖ :=
    ((configurationWeightedTranslatedAnnihilation m hm hr hb hp g).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (configurationWeightedTranslatedAnnihilation_norm m hm hr hb hp g) (norm_nonneg _))
  have hC : ‖configurationWeightedTranslatedCreation m hm hr hb hp g (freeFormNumberMap s)‖ ≤
      (‖g‖*r)*‖freeFormNumberMap s‖ :=
    ((configurationWeightedTranslatedCreation m hm hr hb hp g).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (configurationWeightedTranslatedCreation_norm m hm hr hb hp g) (norm_nonneg _))
  rw [weightedFullMomentumForm_apply]
  calc
    _ ≤ ‖⟪freeFormMomentumMap j s,configurationWeightedTranslatedAnnihilation m hm hr hb hp g (freeFormNumberMap t)⟫_ℂ‖+
        ‖⟪configurationWeightedTranslatedCreation m hm hr hb hp g (freeFormNumberMap s),freeFormMomentumMap j t⟫_ℂ‖ := norm_sub_le _ _
    _ ≤ ‖freeFormMomentumMap j s‖*‖configurationWeightedTranslatedAnnihilation m hm hr hb hp g (freeFormNumberMap t)‖+
        ‖configurationWeightedTranslatedCreation m hm hr hb hp g (freeFormNumberMap s)‖*‖freeFormMomentumMap j t‖ :=
      add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ ≤ ‖freeMomentumModulus (freeFormMomentumModulusInput s)‖*((‖g‖*r)*‖freeFormNumberMap t‖)+
        ((‖g‖*r)*‖freeFormNumberMap s‖)*‖freeMomentumModulus (freeFormMomentumModulusInput t)‖ :=
      add_le_add (mul_le_mul (freeFormMomentumMap_modulus_bound j s) hA (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul hC (freeFormMomentumMap_modulus_bound j t) (norm_nonneg _) (by positivity))
    _ = _ := by ring

private theorem divergenceSmearing_norm_bound (c L M : ℝ) (hL : 0 < L) (j : Fin 3) :
    ‖inverseNormCutoffDivergenceField c L M hL j‖ ≤ Real.sqrt (14*unitBallVolume)*|c|/Real.sqrt L := by
  have hc : 0 ≤ 14*unitBallVolume := mul_nonneg (by norm_num) unitBallVolume_pos.le
  have h := Real.sqrt_le_sqrt (inverseNormCutoffDivergenceField_norm_sq c L M hL j)
  simpa only [Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_div (mul_nonneg hc (sq_nonneg c)),Real.sqrt_mul hc] using h

/-- The mixed physical electron tail, uniform in the finite
upper cutoff. The number graph norm is EXACTLY the original (N+1)half
norm by freeFormNumberMap_norm_eq_shifted. -/
theorem weightedFullAnnihilationForm_mixed_band_bound
    (c L M : ℝ) (hL : 0 < L) (hLM : L ≤ M) (s t : FreeFormDomain) :
    ‖weightedFullAnnihilationForm m hm hr hb hp
      (physicalInverseNormCutoffSmearing c M (hL.trans_le hLM)-physicalInverseNormCutoffSmearing c L hL) s t‖ ≤
    3*r*(Real.sqrt (14*unitBallVolume)*|c|/Real.sqrt L)*
      (‖freeMomentumModulus (freeFormMomentumModulusInput s)‖*‖freeFormNumberMap t‖+
        ‖freeFormNumberMap s‖*‖freeMomentumModulus (freeFormMomentumModulusInput t)‖) := by
  let D := ‖freeMomentumModulus (freeFormMomentumModulusInput s)‖*‖freeFormNumberMap t‖+
    ‖freeFormNumberMap s‖*‖freeMomentumModulus (freeFormMomentumModulusInput t)‖
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have he := congrArg (fun B : BoundedForm FreeFormDomain => B s t)
    (weightedFullAnnihilationForm_band m hm hr hb hp c L M hL hLM)
  change weightedFullAnnihilationForm m hm hr hb hp
      (physicalInverseNormCutoffSmearing c M (hL.trans_le hLM)-physicalInverseNormCutoffSmearing c L hL) s t =
    -Complex.I * ∑ j : Fin 3, weightedFullMomentumForm m hm hr hb hp
      (inverseNormCutoffDivergenceField c L M hL j) j s t at he
  rw [he,norm_mul,norm_neg,Complex.norm_I,one_mul]
  calc
    _ ≤ ∑ j : Fin 3, ‖weightedFullMomentumForm m hm hr hb hp (inverseNormCutoffDivergenceField c L M hL j) j s t‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin 3, r*‖inverseNormCutoffDivergenceField c L M hL j‖*D :=
      Finset.sum_le_sum (fun j _ => momentumForm_mixed_bound m hm hr hb hp _ j s t)
    _ ≤ ∑ _j : Fin 3, r*(Real.sqrt (14*unitBallVolume)*|c|/Real.sqrt L)*D :=
      Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (divergenceSmearing_norm_bound c L M hL j) hr) hD)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; dsimp [D]; ring

private theorem translatedAnnihilation_ae (g : OneBoson)
    (u : PhysicalNumberWeightedDomain (volume : Measure Spatial.EuclideanSpace3) Sector (1/2) (by norm_num)) :
    configurationWeightedTranslatedAnnihilation m hm hr hb hp g u =ᵐ[volume]
      (fun x => configurationWeightedAnnihilationHalfMap m hm hr hb hp (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g)
        ((numberGraphBochnerUnitary (volume : Measure Spatial.EuclideanSpace3) Sector (1/2) (by norm_num)).symm u x)) := by
  unfold configurationWeightedTranslatedAnnihilation
  exact configurationWeightedFullAnnihilation_ae m hm hr hb hp _ _ _ u

theorem configurationWeightedTranslatedAnnihilation_sub (g h : OneBoson) :
    configurationWeightedTranslatedAnnihilation m hm hr hb hp (g-h) =
      configurationWeightedTranslatedAnnihilation m hm hr hb hp g-
        configurationWeightedTranslatedAnnihilation m hm hr hb hp h := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  change configurationWeightedTranslatedAnnihilation m hm hr hb hp (g-h) u =ᵐ[volume]
    (fun x => (configurationWeightedTranslatedAnnihilation m hm hr hb hp g u-
      configurationWeightedTranslatedAnnihilation m hm hr hb hp h u : ElectronPhononSpace) x)
  filter_upwards [translatedAnnihilation_ae m hm hr hb hp (g-h) u,
    translatedAnnihilation_ae m hm hr hb hp g u,translatedAnnihilation_ae m hm hr hb hp h u,
    Lp.coeFn_sub (configurationWeightedTranslatedAnnihilation m hm hr hb hp g u)
      (configurationWeightedTranslatedAnnihilation m hm hr hb hp h u)] with x hgh hg hh hs
  simp only [Pi.sub_apply] at hs
  rw [hgh,hs,hg,hh]
  have hpar : configurationWeightedAnnihilationHalfMap m hm hr hb hp (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x (g-h)) =
      configurationWeightedAnnihilationHalfMap m hm hr hb hp (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g)-
        configurationWeightedAnnihilationHalfMap m hm hr hb hp (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x h) := by
    rw [map_sub]
    exact (configurationAnnihilationParameterLinear m hm hb hp hr).map_sub _ _
  rw [hpar,sub_apply]

theorem weightedFullAnnihilationForm_sub (g h : OneBoson) :
    weightedFullAnnihilationForm m hm hr hb hp (g-h) =
      weightedFullAnnihilationForm m hm hr hb hp g-weightedFullAnnihilationForm m hm hr hb hp h := by
  ext s t
  simp only [weightedFullAnnihilationForm_apply,sub_apply,
    configurationWeightedTranslatedAnnihilation_sub,inner_sub_right]

/-- Actual cutoff differences are controlled, not merely a separately
defined band form. -/
theorem weightedFullAnnihilationForm_cutoff_difference
    (c L M : ℝ) (hL : 0 < L) (hLM : L ≤ M) :
    ‖weightedFullAnnihilationForm m hm hr hb hp (physicalInverseNormCutoffSmearing c M (hL.trans_le hLM))-
      weightedFullAnnihilationForm m hm hr hb hp (physicalInverseNormCutoffSmearing c L hL)‖ ≤
      6*r*(Real.sqrt (14*unitBallVolume)*|c|/Real.sqrt L) := by
  rw [← weightedFullAnnihilationForm_sub]
  exact weightedFullAnnihilationForm_band_norm m hm hr hb hp c L M hL hLM

end Spatial.Bosons

end
end

section

/-! Exact alpha graph normalization and norm limits of the actual weighted
full-space cutoff operators. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Bosons
open Spatial.Analysis Spatial.Operators

def alphaFullToFreeForm (α : ℝ) (hα : 1 ≤ α) : AlphaFullFormDomain α →L[ℂ] FreeFormDomain :=
  (alphaFullFormGraphEquiv α (by linarith)).symm.toContinuousLinearMap

theorem alphaFullToFreeForm_lift (α : ℝ) (hα : 1 ≤ α) (u : AlphaFullFormDomain α) :
    alphaFullFormGraphInput α (by linarith) (alphaFullToFreeForm α hα u) = u := by
  change (alphaFullFormGraphEquiv α (by linarith)) ((alphaFullFormGraphEquiv α (by linarith)).symm u) = u
  exact (alphaFullFormGraphEquiv α (by linarith)).apply_symm_apply u

theorem alphaFullToFreeForm_norm_sq (α : ℝ) (hα : 1 ≤ α) (u : AlphaFullFormDomain α) :
    let v : freeFormOperator.domain := alphaFullToFreeForm α hα u
    ‖u‖^2 = ‖v.val‖^2+‖freeMomentumModulus ⟨v.val,freeForm_momentum_mem v⟩‖^2+
      α⁻¹^2*‖freeRootNumber ⟨v.val,freeForm_rootNumber_mem v⟩‖^2 := by
  have h := alphaFullFormGraphInput_norm_sq α (by linarith) (alphaFullToFreeForm α hα u)
  rw [alphaFullToFreeForm_lift α hα u] at h
  exact h

/-- No loss depending on alpha appears when the original number norm is
multiplied by alpha^(-1). -/
theorem alphaFullToFreeForm_scaled_bound (α : ℝ) (hα : 1 ≤ α) (u : AlphaFullFormDomain α) :
    α⁻¹*‖alphaFullToFreeForm α hα u‖ ≤ ‖u‖ := by
  let v : freeFormOperator.domain := alphaFullToFreeForm α hα u
  have h := alphaFullToFreeForm_norm_sq α hα u
  have hf := freeForm_norm_identity (alphaFullToFreeForm α hα u)
  have hi : 0 ≤ α⁻¹ := inv_nonneg.mpr (by linarith)
  have hi1 : α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hα
  have hi2 : α⁻¹^2 ≤ 1 := by nlinarith
  have hscaled := congrArg (fun x : ℝ => α⁻¹^2*x) hf
  have h0 := mul_le_mul_of_nonneg_right hi2 (sq_nonneg ‖v.val‖)
  have hp := mul_le_mul_of_nonneg_right hi2
    (sq_nonneg ‖freeMomentumModulus ⟨v.val,freeForm_momentum_mem v⟩‖)
  apply (sq_le_sq₀ (mul_nonneg hi (norm_nonneg _)) (norm_nonneg u)).mp
  nlinarith

theorem alphaFullToFreeForm_kinetic_bound (α : ℝ) (hα : 1 ≤ α) (u : AlphaFullFormDomain α) :
    ‖freeMomentumModulus (freeFormMomentumModulusInput (alphaFullToFreeForm α hα u))‖ ≤ ‖u‖ := by
  let v : freeFormOperator.domain := alphaFullToFreeForm α hα u
  have h := alphaFullToFreeForm_norm_sq α hα u
  have h0 := sq_nonneg ‖v.val‖
  have hN := mul_nonneg (sq_nonneg α⁻¹) (sq_nonneg ‖freeRootNumber ⟨v.val,freeForm_rootNumber_mem v⟩‖)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg u)).mp
  change ‖freeMomentumModulus ⟨v.val,freeForm_momentum_mem v⟩‖^2 ≤ ‖u‖^2
  nlinarith

def alphaFullNumberMap (α : ℝ) (hα : 1 ≤ α) : AlphaFullFormDomain α →L[ℂ]
    PhysicalNumberWeightedDomain (volume : Measure Spatial.EuclideanSpace3) Sector (1/2) (by norm_num) :=
  freeFormNumberMap.comp (alphaFullToFreeForm α hα)

theorem alphaFullNumberMap_scaled_bound (α : ℝ) (hα : 1 ≤ α) (u : AlphaFullFormDomain α) :
    α⁻¹*‖alphaFullNumberMap α hα u‖ ≤ ‖u‖ :=
  (mul_le_mul_of_nonneg_left (freeFormNumberLinear_bound (alphaFullToFreeForm α hα u))
    (inv_nonneg.mpr (by linarith))).trans (alphaFullToFreeForm_scaled_bound α hα u)

def alphaFullPhysicalInclusion (α : ℝ) : AlphaFullFormDomain α →L[ℂ] ElectronPhononSpace :=
  graphInclusion (alphaFullFormOperator α) (alphaFullFormOperator_closed α)

theorem alphaFullToFreeForm_ambient (α : ℝ) (hα : 1 ≤ α) (u : AlphaFullFormDomain α) :
    freeFormDomainInclusion (alphaFullToFreeForm α hα u) = alphaFullPhysicalInclusion α u := by
  have h := alphaFullFormGraphMap_inclusion α (by linarith) (alphaFullToFreeForm α hα u)
  have he : alphaFullFormGraphMap α (by linarith) (alphaFullToFreeForm α hα u) = u :=
    alphaFullToFreeForm_lift α hα u
  rw [he] at h
  exact h.symm

variable (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
  {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
    m n (coordinatePermutation (n+1) (extendSpectator n τ) K) = m n K)

/-- Compression of the actual full weighted field on the exact alpha
form graph. The number operator remains unscaled. -/
def weightedFullAlphaAnnihilationOperator (α : ℝ) (hα : 1 ≤ α) (g : OneBoson) :
    AlphaFullFormDomain α →L[ℂ] AlphaFullFormDomain α :=
  ((α⁻¹ : ℝ) : ℂ) • ((ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := AlphaFullFormDomain α) (F := ElectronPhononSpace)
    (alphaFullPhysicalInclusion α)).comp
    ((configurationWeightedTranslatedAnnihilation m hm hr hb hp g).comp (alphaFullNumberMap α hα)))

def weightedFullAlphaAnnihilationForm (α : ℝ) (hα : 1 ≤ α) (g : OneBoson) :
    BoundedForm (AlphaFullFormDomain α) :=
  operatorBoundedForm (Q := AlphaFullFormDomain α) (weightedFullAlphaAnnihilationOperator m hm hr hb hp α hα g)

@[simp] theorem weightedFullAlphaAnnihilationForm_apply (α : ℝ) (hα : 1 ≤ α)
    (g : OneBoson) (s t : AlphaFullFormDomain α) :
    weightedFullAlphaAnnihilationForm m hm hr hb hp α hα g s t =
      ((α⁻¹ : ℝ) : ℂ)*⟪alphaFullPhysicalInclusion α s,
        configurationWeightedTranslatedAnnihilation m hm hr hb hp g (alphaFullNumberMap α hα t)⟫_ℂ := by
  simp only [weightedFullAlphaAnnihilationForm,operatorBoundedForm_apply,
    weightedFullAlphaAnnihilationOperator,smul_apply,ContinuousLinearMap.comp_apply]
  rw [inner_smul_right (𝕜 := ℂ) (E := AlphaFullFormDomain α) s _ ((α⁻¹ : ℝ) : ℂ)]
  rw [ContinuousLinearMap.adjoint_inner_right (𝕜 := ℂ) (E := AlphaFullFormDomain α)
    (F := ElectronPhononSpace) (alphaFullPhysicalInclusion α) s _]

theorem weightedFullAlphaAnnihilationForm_transport (α : ℝ) (hα : 1 ≤ α)
    (g : OneBoson) (s t : AlphaFullFormDomain α) :
    weightedFullAlphaAnnihilationForm m hm hr hb hp α hα g s t =
      ((α⁻¹ : ℝ) : ℂ)*weightedFullAnnihilationForm m hm hr hb hp g
        (alphaFullToFreeForm α hα s) (alphaFullToFreeForm α hα t) := by
  simp only [weightedFullAlphaAnnihilationForm_apply,weightedFullAnnihilationForm_apply,
    alphaFullToFreeForm_ambient,alphaFullNumberMap,ContinuousLinearMap.comp_apply]

theorem weightedFullAlphaAnnihilationForm_sub (α : ℝ) (hα : 1 ≤ α) (g h : OneBoson) :
    weightedFullAlphaAnnihilationForm m hm hr hb hp α hα (g-h) =
      weightedFullAlphaAnnihilationForm m hm hr hb hp α hα g-
        weightedFullAlphaAnnihilationForm m hm hr hb hp α hα h := by
  ext s t
  simp only [weightedFullAlphaAnnihilationForm_transport,weightedFullAnnihilationForm_sub,sub_apply,mul_sub]

/-- Exact source alpha normalization: the tail norm is uniform for alpha>=1
and for all finite upper cutoffs. -/
theorem weightedFullAlphaAnnihilationForm_band_norm (α : ℝ) (hα : 1 ≤ α)
    (c L M : ℝ) (hL : 0 < L) (hLM : L ≤ M) :
    ‖weightedFullAlphaAnnihilationForm m hm hr hb hp α hα
      (physicalInverseNormCutoffSmearing c M (hL.trans_le hLM)-physicalInverseNormCutoffSmearing c L hL)‖ ≤
      6*r*(Real.sqrt (14*unitBallVolume)*|c|/Real.sqrt L) := by
  apply (form_norm_le_iff _ (by positivity)).mpr
  intro s t
  let C := Real.sqrt (14*unitBallVolume)*|c|/Real.sqrt L
  let Ks := ‖freeMomentumModulus (freeFormMomentumModulusInput (alphaFullToFreeForm α hα s))‖
  let Kt := ‖freeMomentumModulus (freeFormMomentumModulusInput (alphaFullToFreeForm α hα t))‖
  let Ns := ‖alphaFullNumberMap α hα s‖
  let Nt := ‖alphaFullNumberMap α hα t‖
  have hKs : Ks ≤ ‖s‖ := alphaFullToFreeForm_kinetic_bound α hα s
  have hKt : Kt ≤ ‖t‖ := alphaFullToFreeForm_kinetic_bound α hα t
  have hNs : α⁻¹*Ns ≤ ‖s‖ := alphaFullNumberMap_scaled_bound α hα s
  have hNt : α⁻¹*Nt ≤ ‖t‖ := alphaFullNumberMap_scaled_bound α hα t
  have hi : 0 ≤ α⁻¹ := inv_nonneg.mpr (by linarith)
  have hC : 0 ≤ 3*r*C := by dsimp [C]; positivity
  have h := weightedFullAnnihilationForm_mixed_band_bound m hm hr hb hp c L M hL hLM
    (alphaFullToFreeForm α hα s) (alphaFullToFreeForm α hα t)
  change ‖weightedFullAnnihilationForm m hm hr hb hp
    (physicalInverseNormCutoffSmearing c M (hL.trans_le hLM)-physicalInverseNormCutoffSmearing c L hL)
      (alphaFullToFreeForm α hα s) (alphaFullToFreeForm α hα t)‖ ≤ 3*r*C*(Ks*Nt+Ns*Kt) at h
  rw [weightedFullAlphaAnnihilationForm_transport,norm_mul,Complex.norm_real,Real.norm_of_nonneg hi]
  calc
    _ ≤ α⁻¹*(3*r*C*(Ks*Nt+Ns*Kt)) := mul_le_mul_of_nonneg_left h hi
    _ = 3*r*C*(Ks*(α⁻¹*Nt)+(α⁻¹*Ns)*Kt) := by ring
    _ ≤ 3*r*C*(‖s‖*‖t‖+‖s‖*‖t‖) := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul hKs hNt (mul_nonneg hi (norm_nonneg _)) (norm_nonneg s))
        (mul_le_mul hNs hKt (norm_nonneg _) (norm_nonneg s))) hC
    _ = _ := by dsimp [C]; ring

theorem weightedFullAlphaAnnihilationOperator_cutoff_difference (α : ℝ) (hα : 1 ≤ α)
    (c L M : ℝ) (hL : 0 < L) (hLM : L ≤ M) :
    ‖weightedFullAlphaAnnihilationOperator m hm hr hb hp α hα (physicalInverseNormCutoffSmearing c M (hL.trans_le hLM))-
      weightedFullAlphaAnnihilationOperator m hm hr hb hp α hα (physicalInverseNormCutoffSmearing c L hL)‖ ≤
      6*r*(Real.sqrt (14*unitBallVolume)*|c|/Real.sqrt L) := by
  have h := weightedFullAlphaAnnihilationForm_band_norm m hm hr hb hp α hα c L M hL hLM
  rw [weightedFullAlphaAnnihilationForm_sub] at h
  let OM := weightedFullAlphaAnnihilationOperator m hm hr hb hp α hα
    (physicalInverseNormCutoffSmearing c M (hL.trans_le hLM))
  let OL := weightedFullAlphaAnnihilationOperator m hm hr hb hp α hα
    (physicalInverseNormCutoffSmearing c L hL)
  have he := (operatorFormIsometry (Q := AlphaFullFormDomain α)).isometry.dist_eq OM OL
  change dist (weightedFullAlphaAnnihilationForm m hm hr hb hp α hα
      (physicalInverseNormCutoffSmearing c M (hL.trans_le hLM)))
    (weightedFullAlphaAnnihilationForm m hm hr hb hp α hα (physicalInverseNormCutoffSmearing c L hL)) = dist OM OL at he
  rw [dist_eq_norm OM OL,dist_eq_norm
    (weightedFullAlphaAnnihilationForm m hm hr hb hp α hα (physicalInverseNormCutoffSmearing c M (hL.trans_le hLM)))
    (weightedFullAlphaAnnihilationForm m hm hr hb hp α hα (physicalInverseNormCutoffSmearing c L hL))] at he
  change ‖OM-OL‖ ≤ _
  rw [← he]
  exact h

end Spatial.Bosons

end
end

section

/-! Hermitian symmetrization of graph-space operators. These three basic
adapters are shared by the full and fiber singular-form constructions. -/
noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace Spatial.Operators
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Hermitian symmetrization in the same Hilbert form domain. -/
def hermitianOperatorBoundedForm (A : E →L[ℂ] E) : Spatial.Analysis.BoundedForm E :=
  operatorBoundedForm (A+A.adjoint)

theorem hermitianOperatorBoundedForm_apply (A : E →L[ℂ] E) (s t : E) :
    hermitianOperatorBoundedForm A s t = ⟪s,A t⟫_ℂ+star ⟪t,A s⟫_ℂ := by
  have hc : star ⟪t,A s⟫_ℂ = ⟪A s,t⟫_ℂ := inner_conj_symm (𝕜 := ℂ) (A s) t
  rw [hermitianOperatorBoundedForm,operatorBoundedForm_apply,add_apply,
    inner_add_right,ContinuousLinearMap.adjoint_inner_right,hc]

/-- Form-level version avoids unfolding concrete graph inner products. -/
theorem hermitianOperatorBoundedForm_apply_form (A : E →L[ℂ] E) (s t : E) :
    hermitianOperatorBoundedForm A s t = operatorBoundedForm A s t+star (operatorBoundedForm A t s) :=
  hermitianOperatorBoundedForm_apply A s t

theorem hermitianOperatorBoundedForm_hermitian (A : E →L[ℂ] E) (s t : E) :
    hermitianOperatorBoundedForm A s t = star (hermitianOperatorBoundedForm A t s) := by
  simp only [hermitianOperatorBoundedForm_apply,star_add,star_star]
  exact add_comm _ _

theorem hermitianOperatorBoundedForm_tendsto {ι : Type*} {l : Filter ι}
    {F : ι → E →L[ℂ] E} {A : E →L[ℂ] E} (h : Tendsto F l (𝓝 A)) :
    Tendsto (fun i => hermitianOperatorBoundedForm (F i)) l (𝓝 (hermitianOperatorBoundedForm A)) := by
  have ha := ((ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := E) (F := E)).continuous.tendsto A).comp h
  exact ((operatorFormIsometry (Q := E)).continuous.tendsto _).comp (h.add ha)

end Spatial.Operators

end
end
