import StrongCoupling.Spatial.Coordinates.Fourier
import StrongCoupling.Analysis.Sobolev.Embedding
import StrongCoupling.Analysis.Sobolev.Fourier
import StrongCoupling.Analysis.Sobolev.Identities
import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Classical.Hessian.Operator.Generators
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Energy.ConfigurationWeightedFieldDomainsClosure
import StrongCoupling.Spatial.Energy.InverseNormCutoffDivergence
import StrongCoupling.Spatial.Fock.SmoothProductCore
import StrongCoupling.Spatial.Regularity.MixedDomains

/-!
# Full Space Momentum Product Core
-/

section

/-! Actual finite-cutoff weighted interaction pairings. The original
number graph and maximal total-momentum actions are retained. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Bosons
open Spatial.Analysis
variable {J : Type*}

/-- The existing Fourier cutoff form factor in its physical spatial carrier. -/
def physicalInverseNormCutoffSmearing (c Λ : ℝ) (hΛ : 0 < Λ) : OneBoson :=
  physicalFourierUnitary.symm (SpatialInteraction.cutoffFormFactorL2 c Λ hΛ)

theorem inverseNormCutoffDivergence_sum (c L M : ℝ) (hL : 0 < L) (hLM : L ≤ M) :
    (∑ j : Fin 3, (inverseNormCutoffDivergenceSobolev c L M hL j).val (StrongCoupling.Analysis.Sobolev.firstIndex j)) =
      physicalInverseNormCutoffSmearing c M (hL.trans_le hLM)-physicalInverseNormCutoffSmearing c L hL := by
  simpa only [physicalInverseNormCutoffSmearing,map_sub] using
    inverseNormCutoffDivergenceSobolev_divergence c L M hL hLM

/-- The low cutoff estimate uses the existing radial integral. -/
theorem physicalInverseNormCutoffSmearing_norm (c Λ : ℝ) (hΛ : 0 < Λ) :
    ‖physicalInverseNormCutoffSmearing c Λ hΛ‖ ≤
      Real.sqrt (7*unitBallVolume)*|c| *Real.sqrt Λ := by
  have hc : 0 ≤ 7*unitBallVolume := mul_nonneg (by norm_num) unitBallVolume_pos.le
  have h := Real.sqrt_le_sqrt (SpatialInteraction.cutoffFormFactorL2_norm_sq c Λ hΛ)
  simpa only [physicalInverseNormCutoffSmearing, LinearIsometryEquiv.norm_map,
    Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_mul (mul_nonneg hc (sq_nonneg c)),
    Real.sqrt_mul hc] using h

variable (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
  {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
    m n (coordinatePermutation (n+1) (extendSpectator n τ) K) = m n K)

/-- The actual annihilation band pairing is a sum of the verified weighted
commutators, with its exact physical i factor. -/
theorem weightedCutoffInteraction_commutator (b : HilbertBasis J ℂ OneBoson)
    (hinv : ∀ n a K, m n (configurationShift (n+1) a K) = m n K)
    (c L M : ℝ) (hL : 0 < L) (hLM : L ≤ M) (s t : PhononNumberFormGraph)
    (hs : ∀ j, numberDomainEmbedding (1/2) (by norm_num) s ∈ (phononMomentum b j).domain)
    (ht : ∀ j, numberDomainEmbedding (1/2) (by norm_num) t ∈ (phononMomentum b j).domain) :
    ⟪numberDomainEmbedding (1/2) (by norm_num) s,
      configurationWeightedAnnihilationHalfMap m hm hr hb hp
        (physicalInverseNormCutoffSmearing c M (hL.trans_le hLM)-physicalInverseNormCutoffSmearing c L hL) t⟫_ℂ =
    Complex.I * ∑ j : Fin 3,
      (⟪phononMomentum b j ⟨numberDomainEmbedding (1/2) (by norm_num) s,hs j⟩,
        configurationWeightedAnnihilationHalfMap m hm hr hb hp (inverseNormCutoffDivergenceField c L M hL j) t⟫_ℂ-
      ⟪configurationWeightedCreationHalfMap m hm hr hb hp (inverseNormCutoffDivergenceField c L M hL j) s,
        phononMomentum b j ⟨numberDomainEmbedding (1/2) (by norm_num) t,ht j⟩⟫_ℂ) := by
  let d (j : Fin 3) := (inverseNormCutoffDivergenceSobolev c L M hL j).val (StrongCoupling.Analysis.Sobolev.firstIndex j)
  have hA : ⟪numberDomainEmbedding (1/2) (by norm_num) s,
      configurationWeightedAnnihilationHalfMap m hm hr hb hp
        (physicalInverseNormCutoffSmearing c M (hL.trans_le hLM)-physicalInverseNormCutoffSmearing c L hL) t⟫_ℂ =
      ∑ j : Fin 3, ⟪numberDomainEmbedding (1/2) (by norm_num) s,
        configurationWeightedAnnihilationHalfMap m hm hr hb hp (d j) t⟫_ℂ := by
    rw [← inverseNormCutoffDivergence_sum c L M hL hLM]
    change ⟪numberDomainEmbedding (1/2) (by norm_num) s,
      ((configurationAnnihilationParameterLinear m hm hb hp hr) (∑ j : Fin 3, d j)) t⟫_ℂ = _
    simp only [map_sum,sum_apply,inner_sum]
    rfl
  have hC (j : Fin 3) :
      ⟪phononMomentum b j ⟨numberDomainEmbedding (1/2) (by norm_num) s,hs j⟩,
        configurationWeightedAnnihilationHalfMap m hm hr hb hp (inverseNormCutoffDivergenceField c L M hL j) t⟫_ℂ-
      ⟪configurationWeightedCreationHalfMap m hm hr hb hp (inverseNormCutoffDivergenceField c L M hL j) s,
        phononMomentum b j ⟨numberDomainEmbedding (1/2) (by norm_num) t,ht j⟩⟫_ℂ =
      -Complex.I * ⟪numberDomainEmbedding (1/2) (by norm_num) s,
        configurationWeightedAnnihilationHalfMap m hm hr hb hp (d j) t⟫_ℂ := by
    simpa only [inverseNormCutoffDivergenceSobolev_zeroth] using
      configurationWeightedAnnihilation_commutator m hm hr hb hp b hinv
        (inverseNormCutoffDivergenceSobolev c L M hL j) s t hs ht j
  have hsum : (∑ j : Fin 3,
      (⟪phononMomentum b j ⟨numberDomainEmbedding (1/2) (by norm_num) s,hs j⟩,
        configurationWeightedAnnihilationHalfMap m hm hr hb hp (inverseNormCutoffDivergenceField c L M hL j) t⟫_ℂ-
      ⟪configurationWeightedCreationHalfMap m hm hr hb hp (inverseNormCutoffDivergenceField c L M hL j) s,
        phononMomentum b j ⟨numberDomainEmbedding (1/2) (by norm_num) t,ht j⟩⟫_ℂ)) =
      -Complex.I * ⟪numberDomainEmbedding (1/2) (by norm_num) s,
        configurationWeightedAnnihilationHalfMap m hm hr hb hp
          (physicalInverseNormCutoffSmearing c M (hL.trans_le hLM)-physicalInverseNormCutoffSmearing c L hL) t⟫_ℂ := by
    simp_rw [hC]
    rw [← Finset.mul_sum,← hA]
  rw [hsum,← mul_assoc,mul_neg,Complex.I_mul_I,neg_neg,one_mul]

private theorem weightedCommutator_sum_bound (g : Fin 3 → OneBoson)
    (ps pt : Fin 3 → BosonicFockSpace) (s t : PhononNumberFormGraph) :
    ‖∑ j : Fin 3, (⟪ps j,configurationWeightedAnnihilationHalfMap m hm hr hb hp (g j) t⟫_ℂ-
      ⟪configurationWeightedCreationHalfMap m hm hr hb hp (g j) s,pt j⟫_ℂ)‖ ≤
    r * Real.sqrt (∑ j : Fin 3, ‖g j‖^2) *
      (Real.sqrt (∑ j : Fin 3, ‖ps j‖^2)*‖t‖+‖s‖*Real.sqrt (∑ j : Fin 3, ‖pt j‖^2)) := by
  have hA (j : Fin 3) : ‖configurationWeightedAnnihilationHalfMap m hm hr hb hp (g j) t‖ ≤
      (‖g j‖*r)*‖t‖ :=
    ((configurationWeightedAnnihilationHalfMap m hm hr hb hp (g j)).le_opNorm t).trans
      (mul_le_mul_of_nonneg_right (configurationWeightedAnnihilationHalfMap_norm m hm hr hb hp (g j)) (norm_nonneg t))
  have hC (j : Fin 3) : ‖configurationWeightedCreationHalfMap m hm hr hb hp (g j) s‖ ≤
      (‖g j‖*r)*‖s‖ :=
    ((configurationWeightedCreationHalfMap m hm hr hb hp (g j)).le_opNorm s).trans
      (mul_le_mul_of_nonneg_right (configurationWeightedCreationHalfMap_norm m hm hr hb hp (g j)) (norm_nonneg s))
  have hterm (j : Fin 3) :
      ‖⟪ps j,configurationWeightedAnnihilationHalfMap m hm hr hb hp (g j) t⟫_ℂ-
        ⟪configurationWeightedCreationHalfMap m hm hr hb hp (g j) s,pt j⟫_ℂ‖ ≤
      r*‖g j‖*(‖ps j‖*‖t‖+‖s‖*‖pt j‖) := by
    calc
      _ ≤ ‖⟪ps j,configurationWeightedAnnihilationHalfMap m hm hr hb hp (g j) t⟫_ℂ‖+
          ‖⟪configurationWeightedCreationHalfMap m hm hr hb hp (g j) s,pt j⟫_ℂ‖ := norm_sub_le _ _
      _ ≤ ‖ps j‖*‖configurationWeightedAnnihilationHalfMap m hm hr hb hp (g j) t‖+
          ‖configurationWeightedCreationHalfMap m hm hr hb hp (g j) s‖*‖pt j‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
      _ ≤ ‖ps j‖*((‖g j‖*r)*‖t‖)+((‖g j‖*r)*‖s‖)*‖pt j‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (hA j) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (hC j) (norm_nonneg _))
      _ = _ := by ring
  have hS := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j : Fin 3 => ‖ps j‖) (fun j => ‖g j‖)
  have hT := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j : Fin 3 => ‖g j‖) (fun j => ‖pt j‖)
  calc
    _ ≤ ∑ j : Fin 3, ‖⟪ps j,configurationWeightedAnnihilationHalfMap m hm hr hb hp (g j) t⟫_ℂ-
        ⟪configurationWeightedCreationHalfMap m hm hr hb hp (g j) s,pt j⟫_ℂ‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin 3, r*‖g j‖*(‖ps j‖*‖t‖+‖s‖*‖pt j‖) := Finset.sum_le_sum (fun j _ => hterm j)
    _ = r*((∑ j : Fin 3, ‖ps j‖*‖g j‖)*‖t‖+‖s‖*(∑ j : Fin 3, ‖g j‖*‖pt j‖)) := by
      simp only [Finset.mul_sum,Finset.sum_mul]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    _ ≤ r*((Real.sqrt (∑ j : Fin 3, ‖ps j‖^2)*Real.sqrt (∑ j : Fin 3, ‖g j‖^2))*‖t‖+
        ‖s‖*(Real.sqrt (∑ j : Fin 3, ‖g j‖^2)*Real.sqrt (∑ j : Fin 3, ‖pt j‖^2))) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right hS (norm_nonneg t))
        (mul_le_mul_of_nonneg_left hT (norm_nonneg s))) hr
    _ = _ := by ring

/-- The mixed fiber ultraviolet tail bound. The constant is uniform in M,
with the Euclidean norm of the three original total-momentum components. -/
theorem weightedCutoffInteraction_tail_bound (b : HilbertBasis J ℂ OneBoson)
    (hinv : ∀ n a K, m n (configurationShift (n+1) a K) = m n K)
    (c L M : ℝ) (hL : 0 < L) (hLM : L ≤ M) (s t : PhononNumberFormGraph)
    (hs : ∀ j, numberDomainEmbedding (1/2) (by norm_num) s ∈ (phononMomentum b j).domain)
    (ht : ∀ j, numberDomainEmbedding (1/2) (by norm_num) t ∈ (phononMomentum b j).domain) :
    ‖⟪numberDomainEmbedding (1/2) (by norm_num) s,
      configurationWeightedAnnihilationHalfMap m hm hr hb hp
        (physicalInverseNormCutoffSmearing c M (hL.trans_le hLM)-physicalInverseNormCutoffSmearing c L hL) t⟫_ℂ‖ ≤
      r*(Real.sqrt (42*unitBallVolume)*|c|/Real.sqrt L)*
        (Real.sqrt (∑ j : Fin 3, ‖phononMomentum b j ⟨numberDomainEmbedding (1/2) (by norm_num) s,hs j⟩‖^2)*‖t‖+
          ‖s‖*Real.sqrt (∑ j : Fin 3, ‖phononMomentum b j ⟨numberDomainEmbedding (1/2) (by norm_num) t,ht j⟩‖^2)) := by
  rw [weightedCutoffInteraction_commutator m hm hr hb hp b hinv c L M hL hLM s t hs ht,norm_mul,Complex.norm_I,one_mul]
  refine (weightedCommutator_sum_bound m hm hr hb hp
    (fun j => inverseNormCutoffDivergenceField c L M hL j)
    (fun j => phononMomentum b j ⟨numberDomainEmbedding (1/2) (by norm_num) s,hs j⟩)
    (fun j => phononMomentum b j ⟨numberDomainEmbedding (1/2) (by norm_num) t,ht j⟩) s t).trans ?_
  have hw := inverseNormCutoffDivergenceSobolev_sum_sqrt_bound c L M hL
  simp only [inverseNormCutoffDivergenceSobolev_zeroth] at hw
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hr)
    (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg t))
      (mul_nonneg (norm_nonneg s) (Real.sqrt_nonneg _)))

/-- The low-frequency bound retains the actual unscaled N^(1/2) action. -/
theorem weightedCutoffInteraction_low_bound (c Λ : ℝ) (hΛ : 0 < Λ)
    (s t : PhononNumberFormGraph) :
    ‖⟪numberDomainEmbedding (1/2) (by norm_num) s,
      configurationWeightedAnnihilationHalfMap m hm hr hb hp
        (physicalInverseNormCutoffSmearing c Λ hΛ) t⟫_ℂ‖ ≤
      (Real.sqrt (7*unitBallVolume)*|c| *Real.sqrt Λ*r)*
        ‖numberDomainEmbedding (1/2) (by norm_num) s‖*‖numberHalfMap t‖ := by
  have h := configurationWeightedAnnihilation_norm m hm hr hb hp
    (physicalInverseNormCutoffSmearing c Λ hΛ) (numberHalfWeightedInput t)
  change ‖configurationWeightedAnnihilationHalfMap m hm hr hb hp
    (physicalInverseNormCutoffSmearing c Λ hΛ) t‖ ≤
    (‖physicalInverseNormCutoffSmearing c Λ hΛ‖*r)*‖numberHalfMap t‖ at h
  have h' := h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (physicalInverseNormCutoffSmearing_norm c Λ hΛ) hr)
    (norm_nonneg _))
  exact (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left h' (norm_nonneg _)).trans_eq (by ring))

end Spatial.Bosons

end
end

section

/-! Weak electron integration by parts for the actual rough weighted
smearing pairing. Only the smearing translates; no derivative of R occurs. -/
noncomputable section
open MeasureTheory Set
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Bosons
open Spatial.Analysis
variable (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
  {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
    m n (coordinatePermutation (n+1) (extendSpectator n τ) K) = m n K)

/-- The annihilation pairing is real linear in the smearing. The adjoint
pairing provides its real-linear continuous realization. -/
def weightedSmearingPairingReal (s t : PhononNumberFormGraph) : OneBoson →L[ℝ] ℂ :=
  Complex.conjCLE.toContinuousLinearMap.comp
    (((innerSL ℂ (numberDomainEmbedding (1/2) (by norm_num) t)).comp
      ((ContinuousLinearMap.apply ℂ BosonicFockSpace s).comp
        (configurationWeightedCreationParameterMap m hm hb hp hr))).restrictScalars ℝ)

@[simp] theorem weightedSmearingPairingReal_apply (s t : PhononNumberFormGraph) (g : OneBoson) :
    weightedSmearingPairingReal m hm hr hb hp s t g =
      ⟪numberDomainEmbedding (1/2) (by norm_num) s,
        configurationWeightedAnnihilationHalfMap m hm hr hb hp g t⟫_ℂ := by
  change star ⟪numberDomainEmbedding (1/2) (by norm_num) t,
    configurationWeightedCreationHalfMap m hm hr hb hp g s⟫_ℂ = _
  exact (inner_conj_symm (𝕜 := ℂ)
    (configurationWeightedCreationHalfMap m hm hr hb hp g s)
    (numberDomainEmbedding (1/2) (by norm_num) t)).trans
      (configurationWeightedHalfMap_pairing m hm hr hb hp g s t)

theorem weightedSmearingPairingReal_translation_continuous
    (s t : PhononNumberFormGraph) (g : OneBoson) :
    Continuous (fun x : Spatial.EuclideanSpace3 =>
      weightedSmearingPairingReal m hm hr hb hp s t (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g)) := by
  have hpair : Continuous (fun x : Spatial.EuclideanSpace3 => (x,g)) :=
    continuous_id.prodMk continuous_const
  have htrans : Continuous (fun x : Spatial.EuclideanSpace3 => StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) :=
    Continuous.comp (g := fun au : Spatial.EuclideanSpace3 × OneBoson => StrongCoupling.Analysis.Sobolev.lpTranslation 2 au.1 au.2)
      (f := fun x : Spatial.EuclideanSpace3 => (x,g))
      (StrongCoupling.Analysis.Sobolev.continuous_lpTranslation 2 (by norm_num)) hpair
  exact (weightedSmearingPairingReal m hm hr hb hp s t).continuous.comp htrans

/-- Spatial derivative of the translated finite-H1 smearing, in L2.
This is the weak electron derivative used by the manuscript. -/
theorem weightedSmearingPairingReal_hasLineDerivAt
    (s t : PhononNumberFormGraph) (γ : StrongCoupling.Analysis.Sobolev.WeakSpace 1)
    (j : Fin 3) (x : Spatial.EuclideanSpace3) :
    HasLineDerivAt ℝ
      (fun x => weightedSmearingPairingReal m hm hr hb hp s t
        (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x (γ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))))
      (-weightedSmearingPairingReal m hm hr hb hp s t
        (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x (γ.val (StrongCoupling.Analysis.Sobolev.firstIndex j)))) x (momentumAxis j) := by
  change HasDerivAt (fun q : ℝ => weightedSmearingPairingReal m hm hr hb hp s t
    (StrongCoupling.Analysis.Sobolev.lpTranslation 2 (x + q • momentumAxis j) (γ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))))
    (-weightedSmearingPairingReal m hm hr hb hp s t
      (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x (γ.val (StrongCoupling.Analysis.Sobolev.firstIndex j)))) 0
  have h := (weightedSmearingPairingReal m hm hr hb hp s t).hasFDerivAt.comp_hasDerivAt 0
    (StrongCoupling.Pekar.lpTranslation_sobolev_axis_hasDerivAt γ j x)
  rw [map_neg] at h
  convert! h using 1

/-- Compact-test integration by parts on the physical translated smearing.
The coefficient m is only measurable and bounded; it is never differentiated. -/
theorem weightedSmearingPairingReal_integration_by_parts
    (s t : PhononNumberFormGraph) (γ : StrongCoupling.Analysis.Sobolev.WeakSpace 1)
    (j : Fin 3) (φ : StrongCoupling.Analysis.Sobolev.Test) :
    (∫ x, φ.val x * weightedSmearingPairingReal m hm hr hb hp s t
      (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x (γ.val (StrongCoupling.Analysis.Sobolev.firstIndex j)))) =
    ∫ x, (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j φ).val x *
      weightedSmearingPairingReal m hm hr hb hp s t
        (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x (γ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))) := by
  let f := fun x => weightedSmearingPairingReal m hm hr hb hp s t
    (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x (γ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)))
  let d := fun x => weightedSmearingPairingReal m hm hr hb hp s t
    (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x (γ.val (StrongCoupling.Analysis.Sobolev.firstIndex j)))
  have hf : Continuous f := weightedSmearingPairingReal_translation_continuous m hm hr hb hp s t _
  have hd : Continuous d := weightedSmearingPairingReal_translation_continuous m hm hr hb hp s t _
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure Spatial.EuclideanSpace3)) (B := ContinuousLinearMap.mul ℝ ℂ)
    (f := fun x => φ.val x) (f' := fun x => (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j φ).val x)
    (g := f) (g' := fun x => -d x) (v := momentumAxis j)
    (((StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j φ).val.continuous.mul hf).integrable_of_hasCompactSupport
      (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j φ).property.mul_right)
    ((φ.val.continuous.mul hd.neg).integrable_of_hasCompactSupport φ.property.mul_right)
    ((φ.val.continuous.mul hf).integrable_of_hasCompactSupport φ.property.mul_right)
    (fun x _ => ((φ.val.smooth 1).differentiable (by simp) x).hasFDerivAt.hasLineDerivAt _)
    (fun x _ => weightedSmearingPairingReal_hasLineDerivAt m hm hr hb hp s t γ j x)
  simp only [ContinuousLinearMap.mul_apply',mul_neg,integral_neg] at h
  exact neg_injective h

/-- The literal finite-band weak electron identity. This combines the
finite-H1 divergence with compact-test integration by parts. -/
theorem weightedSmearing_band_integration_by_parts
    (s t : PhononNumberFormGraph) (c L M : ℝ) (hL : 0 < L) (hLM : L ≤ M)
    (φ : StrongCoupling.Analysis.Sobolev.Test) :
    (∫ x, φ.val x * ⟪numberDomainEmbedding (1/2) (by norm_num) s,
      configurationWeightedAnnihilationHalfMap m hm hr hb hp
        (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x (physicalInverseNormCutoffSmearing c M (hL.trans_le hLM)-
          physicalInverseNormCutoffSmearing c L hL)) t⟫_ℂ) =
    ∑ j : Fin 3, ∫ x, (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j φ).val x *
      ⟪numberDomainEmbedding (1/2) (by norm_num) s,
        configurationWeightedAnnihilationHalfMap m hm hr hb hp
          (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x (inverseNormCutoffDivergenceField c L M hL j)) t⟫_ℂ := by
  let d (j : Fin 3) := (inverseNormCutoffDivergenceSobolev c L M hL j).val (StrongCoupling.Analysis.Sobolev.firstIndex j)
  have hi (j : Fin 3) : Integrable (fun x => φ.val x *
      weightedSmearingPairingReal m hm hr hb hp s t (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x (d j))) volume :=
    (φ.val.continuous.mul (weightedSmearingPairingReal_translation_continuous m hm hr hb hp s t (d j))).integrable_of_hasCompactSupport
      φ.property.mul_right
  have he : (∫ x, φ.val x * weightedSmearingPairingReal m hm hr hb hp s t
      (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x (physicalInverseNormCutoffSmearing c M (hL.trans_le hLM)-physicalInverseNormCutoffSmearing c L hL))) =
      ∑ j : Fin 3, ∫ x, (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j φ).val x *
        weightedSmearingPairingReal m hm hr hb hp s t
          (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x (inverseNormCutoffDivergenceField c L M hL j)) := by
    calc
      _ = ∫ x, ∑ j : Fin 3, φ.val x * weightedSmearingPairingReal m hm hr hb hp s t
          (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x (d j)) := by
        rw [← inverseNormCutoffDivergence_sum c L M hL hLM]
        congr 1
        funext x
        simp only [map_sum,Finset.mul_sum,d]
      _ = ∑ j : Fin 3, ∫ x, φ.val x * weightedSmearingPairingReal m hm hr hb hp s t
          (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x (d j)) := integral_finsetSum _ (fun j _ => hi j)
      _ = _ := Finset.sum_congr rfl (fun j _ => by
        simpa only [d,inverseNormCutoffDivergenceSobolev_zeroth] using
          weightedSmearingPairingReal_integration_by_parts m hm hr hb hp s t
            (inverseNormCutoffDivergenceSobolev c L M hL j) j φ)
  simpa only [weightedSmearingPairingReal_apply] using he

end Spatial.Bosons

end
end

section

/-! The original electron coordinate momentum on the verified smooth
product core, and its bound by the original kinetic modulus. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Bosons
open Spatial.Analysis

/-- Coordinate momentum is controlled by the original full kinetic action. -/
theorem electronMomentumCoordinate_modulus_bound (j : Fin 3)
    (u : freeMomentumModulus.domain) :
    ∃ hu : u.val ∈ (electronMomentumCoordinate j).domain,
      ‖electronMomentumCoordinate j ⟨u.val,hu⟩‖ ≤ ‖freeMomentumModulus u‖ := by
  change ∃ hu : u.val ∈ (physicalSectorMultiplier (fun _ p => p j)).domain,
    ‖physicalSectorMultiplier (fun _ p => p j) ⟨u.val,hu⟩‖ ≤
      ‖physicalSectorMultiplier (fun _ p => ‖p‖) u‖
  simpa only [one_mul] using physicalSectorMultiplier_domination
    (fun _ p => p j) (fun _ p => ‖p‖) (fun _ => electronCoordinate_measurable j)
    (C := 1) zero_le_one (fun _ p => by
      simpa only [one_mul,abs_norm] using electronCoordinate_abs_le p j) u

private theorem compactTest_momentum_fourier (φ : StrongCoupling.Analysis.Sobolev.Test) (j : Fin 3) :
    physicalFourierUnitary ((-Complex.I) • StrongCoupling.Analysis.Sobolev.Test.toLp 2
      (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j φ)) =ᵐ[volume]
      fun p => (p j : ℂ)*physicalFourierUnitary (StrongCoupling.Analysis.Sobolev.Test.toLp 2 φ) p := by
  have h := (StrongCoupling.Analysis.Sobolev.weak_coordinate_identity_iff_fourier j (StrongCoupling.Analysis.Sobolev.Test.toLp 2 φ)
    (StrongCoupling.Analysis.Sobolev.Test.toLp 2 (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j φ))).mp
      (fun ψ => StrongCoupling.Analysis.Sobolev.Test.inner_toLp_coordinateDerivative j ψ φ)
  have hFourier : physicalFourierUnitary (H := ℂ) = MathPhys.L2.physicalFourier (EuclideanSpace ℝ (Fin 3)) ℂ := Spatial.Coordinates.physicalFourier_eq
  rw [← hFourier] at h
  rw [map_smul]
  filter_upwards [h,Lp.coeFn_smul (-Complex.I)
    (physicalFourierUnitary (StrongCoupling.Analysis.Sobolev.Test.toLp 2 (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j φ)))]
      with p hp hs
  rw [hs]
  change (-Complex.I)*physicalFourierUnitary (StrongCoupling.Analysis.Sobolev.Test.toLp 2 (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j φ)) p = _
  rw [← hp]
  ring_nf
  norm_num [Complex.I_sq]

/-- On actual smooth-electron/Fock products the coordinate action is -i
 times the electron derivative. The Fock carrier includes its scalar vacuum. -/
theorem electronMomentumCoordinate_product_graph (j : Fin 3)
    (φ : StrongCoupling.Analysis.Sobolev.Test) (v : BosonicFockSpace) :
    ((ContinuousLinearMap.toSpanSingleton ℂ v).compLp (StrongCoupling.Analysis.Sobolev.Test.toLp 2 φ),
      (ContinuousLinearMap.toSpanSingleton ℂ v).compLp
        ((-Complex.I) • StrongCoupling.Analysis.Sobolev.Test.toLp 2 (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j φ))) ∈
      (electronMomentumCoordinate j).graph := by
  apply smoothProduct_multiplier_graph
  intro n
  filter_upwards [smoothProduct_fourier_coordinates_ae (StrongCoupling.Analysis.Sobolev.Test.toLp 2 φ) v n,
    smoothProduct_fourier_coordinates_ae
      ((-Complex.I) • StrongCoupling.Analysis.Sobolev.Test.toLp 2 (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j φ)) v n,
    compactTest_momentum_fourier φ j] with p hp hd hφ
  rw [hp,hd,hφ,smul_smul]

end Spatial.Bosons

end
end
