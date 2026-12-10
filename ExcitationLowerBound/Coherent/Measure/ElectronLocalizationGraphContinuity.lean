import ExcitationLowerBound.Coherent.Measure.PhysicalElectronSobolevGraph
import ExcitationLowerBound.Electron.Localization.ElectronLocalizationMomentumDomination
import StrongCoupling.Analysis.Sobolev.Embedding
import StrongCoupling.Analysis.Sobolev.FirstOrder
import StrongCoupling.Analysis.Sobolev.Identities
import StrongCoupling.Analysis.Sobolev.ProductRule
import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Spatial.Analysis.SmoothTestDensity

/-!
# Electron Localization Graph Continuity
-/

section

/-! Vector electron localization by the existing scalar weak product rule.
Residual testing commutes with the same scalar multiplier on the actual L² classes. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ContDiff Topology
namespace Spatial.Analysis
variable {R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]

omit [CompleteSpace R] in
private theorem residualElectronCoefficient_multiplier (r : R)
    (b : Spatial.EuclideanSpace3 → ℂ) (hb : Measurable b) {C : ℝ}
    (hC : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3), ‖b x‖ ≤ C)
    (U : Lp R 2 (volume : Measure Spatial.EuclideanSpace3)) :
    residualElectronBasisCoefficient r (boundedMultiplier b hb hC U) =
      boundedMultiplier b hb hC (residualElectronBasisCoefficient r U) := by
  apply Lp.ext
  filter_upwards [(innerSL ℂ r).coeFn_compLpL (boundedMultiplier b hb hC U),
    boundedMultiplier_ae b hb hC U,
    boundedMultiplier_ae b hb hC (residualElectronBasisCoefficient r U),
    (innerSL ℂ r).coeFn_compLpL U] with x ho hu hm hc
  change residualElectronBasisCoefficient r (boundedMultiplier b hb hC U) x = ⟪r,boundedMultiplier b hb hC U x⟫_ℂ at ho
  change residualElectronBasisCoefficient r U x = ⟪r,U x⟫_ℂ at hc
  rw [ho,← hu,← hm,hc,inner_smul_right,smul_eq_mul]

/-- The existing scalar product rule, tested against an arbitrary residual vector. -/
theorem residualElectron_weak_product_rule (j : Fin 3) (b : Spatial.EuclideanSpace3 → ℂ)
    (hb : ContDiff ℝ ∞ b) {C D : ℝ}
    (hC : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3), ‖b x‖ ≤ C)
    (hD : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3), ‖StrongCoupling.Analysis.Sobolev.coordinateCoefficientDerivative b j x‖ ≤ D)
    (U V : Lp R 2 (volume : Measure Spatial.EuclideanSpace3))
    (hweak : ∀ (φ : StrongCoupling.Analysis.Sobolev.Test) (r : R),
      ⟪residualElectronBasisLift r (StrongCoupling.Analysis.Sobolev.Test.toLp 2 φ),V⟫_ℂ =
        -⟪residualElectronBasisLift r
          (StrongCoupling.Analysis.Sobolev.Test.toLp 2 (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j φ)),U⟫_ℂ) :
    ∀ (φ : StrongCoupling.Analysis.Sobolev.Test) (r : R),
      ⟪residualElectronBasisLift r (StrongCoupling.Analysis.Sobolev.Test.toLp 2 φ),
        boundedMultiplier b hb.continuous.measurable hC V +
          boundedMultiplier (StrongCoupling.Analysis.Sobolev.coordinateCoefficientDerivative b j)
            (StrongCoupling.Analysis.Sobolev.contDiff_coordinateCoefficientDerivative b hb j).continuous.measurable hD U⟫_ℂ =
      -⟪residualElectronBasisLift r
        (StrongCoupling.Analysis.Sobolev.Test.toLp 2 (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j φ)),
        boundedMultiplier b hb.continuous.measurable hC U⟫_ℂ := by
  intro φ r
  have hscalar : ∀ ψ : StrongCoupling.Analysis.Sobolev.Test,
      ⟪StrongCoupling.Analysis.Sobolev.Test.toLp 2 ψ,residualElectronBasisCoefficient r V⟫_ℂ =
        -⟪StrongCoupling.Analysis.Sobolev.Test.toLp 2 (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j ψ),
          residualElectronBasisCoefficient r U⟫_ℂ := by
    intro ψ
    simpa only [← residualElectronBasisCoefficient_pairing] using hweak ψ r
  have h := StrongCoupling.Analysis.Sobolev.weak_coordinate_product_rule j b hb hC hD
    (residualElectronBasisCoefficient r U) (residualElectronBasisCoefficient r V) hscalar φ
  simp_rw [residualElectronBasisCoefficient_pairing,map_add,
    residualElectronCoefficient_multiplier]
  exact h

/-- The value and three weak derivatives define exactly the physical H¹ graph. -/
theorem residualElectronFirstCoordinates_mem_of_weak
    (U : Lp R 2 (volume : Measure Spatial.EuclideanSpace3))
    (D : Fin 3 → Lp R 2 (volume : Measure Spatial.EuclideanSpace3))
    (hD : ∀ (j : Fin 3) (φ : StrongCoupling.Analysis.Sobolev.Test) (r : R),
      ⟪residualElectronBasisLift r (StrongCoupling.Analysis.Sobolev.Test.toLp 2 φ),D j⟫_ℂ =
        -⟪residualElectronBasisLift r
          (StrongCoupling.Analysis.Sobolev.Test.toLp 2 (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j φ)),U⟫_ℂ) :
    residualElectronFirstCoordinates U D ∈ residualElectronSobolevGraph R := by
  apply (mem_residualElectronSobolevGraph _).mpr
  intro β φ r
  obtain ⟨o,rfl⟩ := StrongCoupling.Analysis.Sobolev.firstOrderIndexEquiv.surjective β
  cases o with
  | none =>
      change ⟪residualElectronBasisLift r (StrongCoupling.Analysis.Sobolev.Test.toLp 2 φ),
        residualElectronFirstCoordinates U D (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)⟫_ℂ =
        (-1:ℂ)^(StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1).degree * ⟪residualElectronBasisLift r
          (StrongCoupling.Analysis.Sobolev.Test.toLp 2 (StrongCoupling.Analysis.Sobolev.testDerivative (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) φ)),
          residualElectronFirstCoordinates U D (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)⟫_ℂ
      rw [StrongCoupling.Analysis.Sobolev.testDerivative_zero]
      simp [StrongCoupling.Analysis.Sobolev.MultiIndex.degree,StrongCoupling.Analysis.Sobolev.MultiIndex.zero]
  | some j =>
      change ⟪residualElectronBasisLift r (StrongCoupling.Analysis.Sobolev.Test.toLp 2 φ),
        residualElectronFirstCoordinates U D (StrongCoupling.Analysis.Sobolev.firstIndex j)⟫_ℂ =
        (-1:ℂ)^(StrongCoupling.Analysis.Sobolev.firstIndex j).degree * ⟪residualElectronBasisLift r
          (StrongCoupling.Analysis.Sobolev.Test.toLp 2 (StrongCoupling.Analysis.Sobolev.testDerivative (StrongCoupling.Analysis.Sobolev.firstIndex j) φ)),
          residualElectronFirstCoordinates U D (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)⟫_ℂ
      rw [residualElectronFirstCoordinates_first,residualElectronFirstCoordinates_zero,StrongCoupling.Analysis.Sobolev.testDerivative_firstIndex]
      have hd : (StrongCoupling.Analysis.Sobolev.firstIndex j).degree = 1 := by
        unfold StrongCoupling.Analysis.Sobolev.firstIndex
        rw [StrongCoupling.Analysis.Sobolev.MultiIndex.degree_increment]
        simp [StrongCoupling.Analysis.Sobolev.MultiIndex.degree,StrongCoupling.Analysis.Sobolev.MultiIndex.zero]
      simpa only [hd,pow_one,neg_one_mul] using hD j φ r

private theorem firstIndex_degree (j : Fin 3) : (StrongCoupling.Analysis.Sobolev.firstIndex j).degree = 1 := by
  unfold StrongCoupling.Analysis.Sobolev.firstIndex
  rw [StrongCoupling.Analysis.Sobolev.MultiIndex.degree_increment]
  simp [StrongCoupling.Analysis.Sobolev.MultiIndex.degree,StrongCoupling.Analysis.Sobolev.MultiIndex.zero]

theorem residualElectronSobolev_first_identity (G : ResidualElectronSobolevSpace R)
    (j : Fin 3) (φ : StrongCoupling.Analysis.Sobolev.Test) (r : R) :
    ⟪residualElectronBasisLift r (StrongCoupling.Analysis.Sobolev.Test.toLp 2 φ),G.val (StrongCoupling.Analysis.Sobolev.firstIndex j)⟫_ℂ =
      -⟪residualElectronBasisLift r (StrongCoupling.Analysis.Sobolev.Test.toLp 2 (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j φ)),
        G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)⟫_ℂ := by
  have h := (mem_residualElectronSobolevGraph G.val).mp G.property (StrongCoupling.Analysis.Sobolev.firstIndex j) φ r
  simpa only [StrongCoupling.Analysis.Sobolev.testDerivative_firstIndex,firstIndex_degree,pow_one,neg_one_mul] using h

/-- Multiplication by a bounded smooth coefficient on the actual physical H¹
space, with the already verified weak product formula in all three directions. -/
def residualElectronSobolevMultiplication (b : Spatial.EuclideanSpace3 → ℂ)
    (hb : ContDiff ℝ ∞ b) {C : ℝ} {D : Fin 3 → ℝ}
    (hC : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3), ‖b x‖ ≤ C)
    (hD : ∀ j : Fin 3, ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      ‖StrongCoupling.Analysis.Sobolev.coordinateCoefficientDerivative b j x‖ ≤ D j)
    (G : ResidualElectronSobolevSpace R) : ResidualElectronSobolevSpace R :=
  ⟨residualElectronFirstCoordinates
    (boundedMultiplier b hb.continuous.measurable hC (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)))
    (fun j => boundedMultiplier b hb.continuous.measurable hC (G.val (StrongCoupling.Analysis.Sobolev.firstIndex j)) +
      boundedMultiplier (StrongCoupling.Analysis.Sobolev.coordinateCoefficientDerivative b j)
        (StrongCoupling.Analysis.Sobolev.contDiff_coordinateCoefficientDerivative b hb j).continuous.measurable (hD j)
        (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))),
    residualElectronFirstCoordinates_mem_of_weak _ _ (fun j =>
      residualElectron_weak_product_rule j b hb hC (hD j) _ _
        (fun φ r => residualElectronSobolev_first_identity G j φ r))⟩

/-- Parameter continuity for the two uniformly bounded localization
multipliers (profile and its derivative), directly in the required L² norm. -/
theorem continuous_electron_boundedMultiplier_parameter
    (b : Spatial.EuclideanSpace3 → Spatial.EuclideanSpace3 → ℂ)
    (hb : Continuous (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 => b p.1 p.2))
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ y x, ‖b y x‖ ≤ C)
    (U : Lp R 2 (volume : Measure Spatial.EuclideanSpace3)) :
    Continuous (fun y => boundedMultiplier (b y)
      (hb.comp (continuous_const.prodMk continuous_id)).measurable
      (Eventually.of_forall (hC y)) U) := by
  let B (y : Spatial.EuclideanSpace3) : Lp R 2 (volume : Measure Spatial.EuclideanSpace3) :=
    boundedMultiplier (b y) (hb.comp (continuous_const.prodMk continuous_id)).measurable
      (Eventually.of_forall (hC y)) U
  apply continuous_iff_continuousAt.mpr
  intro y₀
  change Tendsto B (𝓝 y₀) (𝓝 (B y₀))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let f (y x : Spatial.EuclideanSpace3) : ℝ := ‖b y x • U x - b y₀ x • U x‖^2
  have hbm (y) : AEStronglyMeasurable (fun x => b y x) volume :=
    (hb.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hf (y) : AEStronglyMeasurable (f y) volume :=
    (((hbm y).smul (Lp.memLp U).aestronglyMeasurable).sub
      ((hbm y₀).smul (Lp.memLp U).aestronglyMeasurable)).norm.pow 2
  have hbnd (y) : ∀ᵐ x ∂volume, ‖f y x‖ ≤ (2*C)^2*‖U x‖^2 := by
    filter_upwards [] with x
    have h : ‖b y x • U x-b y₀ x • U x‖ ≤ 2*C*‖U x‖ := by
      have ht := norm_sub_le (b y x • U x) (b y₀ x • U x)
      simp only [norm_smul] at ht
      nlinarith [mul_le_mul_of_nonneg_right (hC y x) (norm_nonneg (U x)),
        mul_le_mul_of_nonneg_right (hC y₀ x) (norm_nonneg (U x))]
    change ‖‖b y x • U x-b y₀ x • U x‖^2‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h 2
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun y => f y x) (𝓝 y₀) (𝓝 (0:ℝ)) := by
    filter_upwards [] with x
    have ht : Tendsto (fun y => b y x • U x) (𝓝 y₀) (𝓝 (b y₀ x • U x)) :=
      ((hb.comp (continuous_id.prodMk continuous_const)).continuousAt).smul_const (U x)
    have hc : Tendsto (fun _ : Spatial.EuclideanSpace3 => b y₀ x • U x)
        (𝓝 y₀) (𝓝 (b y₀ x • U x)) := tendsto_const_nhds
    simpa only [sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] using (ht.sub hc).norm.pow 2
  have hint := tendsto_integral_filter_of_dominated_convergence (fun x => (2*C)^2*‖U x‖^2)
    (Eventually.of_forall hf) (Eventually.of_forall hbnd)
    (((memLp_two_iff_integrable_sq_norm (Lp.memLp U).aestronglyMeasurable).mp (Lp.memLp U)).const_mul ((2*C)^2)) hlim
  have he (y) : ‖B y-B y₀‖^2 = ∫ x, f y x ∂volume := by
    rw [l2_norm_sq (𝕜 := ℂ)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (B y) (B y₀),
      boundedMultiplier_ae (b y) (hb.comp (continuous_const.prodMk continuous_id)).measurable
        (Eventually.of_forall (hC y)) U,
      boundedMultiplier_ae (b y₀) (hb.comp (continuous_const.prodMk continuous_id)).measurable
        (Eventually.of_forall (hC y₀)) U] with x hs hy h₀
    change (B y-B y₀) x = B y x - B y₀ x at hs
    change b y x • U x = B y x at hy
    change b y₀ x • U x = B y₀ x at h₀
    rw [hs,← hy,← h₀]
  have hs : Tendsto (fun y => ‖B y-B y₀‖^2) (𝓝 y₀) (𝓝 (0:ℝ)) := by
    simpa only [he,integral_zero] using hint
  simpa only [Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero] using hs.sqrt

/-- Continuity in the actual four-component graph follows from the two
bounded multiplier families, without an inverse-coordinate construction. -/
theorem continuous_residualElectronSobolevMultiplication_family
    (b : Spatial.EuclideanSpace3 → Spatial.EuclideanSpace3 → ℂ)
    (hb : ∀ y, ContDiff ℝ ∞ (b y))
    (hjoint : Continuous (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 => b p.1 p.2))
    (hderiv : ∀ j : Fin 3, Continuous (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      StrongCoupling.Analysis.Sobolev.coordinateCoefficientDerivative (b p.1) j p.2))
    {C : ℝ} {D : Fin 3 → ℝ} (hC0 : 0 ≤ C) (hD0 : ∀ j, 0 ≤ D j)
    (hC : ∀ y x, ‖b y x‖ ≤ C)
    (hD : ∀ j y x, ‖StrongCoupling.Analysis.Sobolev.coordinateCoefficientDerivative (b y) j x‖ ≤ D j)
    (G : ResidualElectronSobolevSpace R) :
    Continuous (fun y => residualElectronSobolevMultiplication (b y) (hb y)
      (Eventually.of_forall (hC y)) (fun j => Eventually.of_forall (hD j y)) G) := by
  let M (y : Spatial.EuclideanSpace3) := residualElectronSobolevMultiplication (b y) (hb y)
    (Eventually.of_forall (hC y)) (fun j => Eventually.of_forall (hD j y)) G
  have hzero : Continuous (fun y => (M y).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) := by
    simp only [M,residualElectronSobolevMultiplication,residualElectronFirstCoordinates_zero]
    exact continuous_electron_boundedMultiplier_parameter b hjoint hC0 hC _
  have hfirst (j : Fin 3) : Continuous (fun y => (M y).val (StrongCoupling.Analysis.Sobolev.firstIndex j)) := by
    simp only [M,residualElectronSobolevMultiplication,residualElectronFirstCoordinates_first]
    exact (continuous_electron_boundedMultiplier_parameter b hjoint hC0 hC _).add
      (continuous_electron_boundedMultiplier_parameter
        (fun y x => StrongCoupling.Analysis.Sobolev.coordinateCoefficientDerivative (b y) j x) (hderiv j) (hD0 j) (hD j) _)
  have hcomp (β : StrongCoupling.Analysis.Sobolev.MultiIndex 1) : Continuous (fun y => (M y).val β) := by
    obtain ⟨o,rfl⟩ := StrongCoupling.Analysis.Sobolev.firstOrderIndexEquiv.surjective β
    cases o with
    | none => exact hzero
    | some j => exact hfirst j
  have hall : Continuous (fun y => (M y).val) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi hcomp)
  exact hall.subtype_mk _

end Spatial.Analysis

end
end

section

/-! Uniform profile bounds and continuity of the original localized physical
H¹ state at every center, including its genuine weak derivatives. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ContDiff Topology
namespace Spatial.Analysis

/-- The original real derivative, with its exact complex scalar embedding. -/
theorem electronLocalization_complex_coordinateDerivative (L : ℝ) (y x : Spatial.EuclideanSpace3)
    (j : Fin 3) :
    StrongCoupling.Analysis.Sobolev.coordinateCoefficientDerivative (fun z => (electronLocalizationCoefficient L y z:ℂ)) j x =
      (electronLocalizationCoefficientDerivative L j y x:ℂ) := by
  have hr : HasFDerivAt (electronLocalizationCoefficient L y)
      (fderiv ℝ (electronLocalizationCoefficient L y) x) x :=
    ((electronLocalizationCoefficient_contDiff L y).differentiable (by simp) x).hasFDerivAt
  have hc := Complex.ofRealCLM.hasFDerivAt.comp x hr
  change fderiv ℝ (fun z => (electronLocalizationCoefficient L y z:ℂ)) x (momentumAxis j) = _
  change fderiv ℝ (Complex.ofRealCLM ∘ electronLocalizationCoefficient L y) x (momentumAxis j) = _
  rw [hc.fderiv]
  change (fderiv ℝ (electronLocalizationCoefficient L y) x (momentumAxis j):ℂ) = _
  rw [electronLocalizationCoefficient_fderiv]

private theorem continuous_localization_complex_derivative (L : ℝ) (j : Fin 3) :
    Continuous (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      StrongCoupling.Analysis.Sobolev.coordinateCoefficientDerivative (fun z => (electronLocalizationCoefficient L p.1 z:ℂ)) j p.2) := by
  simp_rw [electronLocalization_complex_coordinateDerivative]
  apply Complex.continuous_ofReal.comp
  unfold electronLocalizationCoefficientDerivative
  have ha : Continuous (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      L⁻¹ • (p.2-p.1)) := by fun_prop
  exact continuous_const.mul ((electronLocalizationProfileDerivative_continuous j).comp ha)

/-- The same bounds hold at all centers, for the profile and each first derivative. -/
theorem exists_electronLocalization_graph_bounds (L : ℝ) :
    ∃ C : ℝ, ∃ D : Fin 3 → ℝ, 0 ≤ C ∧ (∀ j, 0 ≤ D j) ∧
      (∀ y x : Spatial.EuclideanSpace3, ‖(electronLocalizationCoefficient L y x:ℂ)‖ ≤ C) ∧
      (∀ j : Fin 3, ∀ y x : Spatial.EuclideanSpace3,
        ‖StrongCoupling.Analysis.Sobolev.coordinateCoefficientDerivative (fun z => (electronLocalizationCoefficient L y z:ℂ)) j x‖ ≤ D j) := by
  obtain ⟨C,hC0,hC⟩ := exists_electronLocalizationProfile_bound
  have hK (j : Fin 3) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x : Spatial.EuclideanSpace3,
      |electronLocalizationProfileDerivative j x| ≤ K := by
    obtain ⟨B,hB⟩ := (electronLocalizationProfileDerivative_hasCompactSupport j).exists_bound_of_continuous
      (electronLocalizationProfileDerivative_continuous j)
    refine ⟨max B 0,le_max_right _ _,fun x => ?_⟩
    have hx : |electronLocalizationProfileDerivative j x| ≤ B := by
      simpa only [Real.norm_eq_abs] using hB x
    exact hx.trans (le_max_left _ _)
  choose K hK0 hK using hK
  refine ⟨|dilationAmplitude L| * C,fun j => |dilationAmplitude L*L⁻¹| * K j,
    mul_nonneg (abs_nonneg _) hC0,fun j => mul_nonneg (abs_nonneg _) (hK0 j),?_,?_⟩
  · intro y x
    rw [Complex.norm_real,Real.norm_eq_abs,electronLocalizationCoefficient,abs_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)
  · intro j y x
    rw [electronLocalization_complex_coordinateDerivative,Complex.norm_real,Real.norm_eq_abs,
      electronLocalizationCoefficientDerivative,abs_mul]
    exact mul_le_mul_of_nonneg_left (hK j _) (abs_nonneg _)

open Spatial.Bosons

/-- The localized original electron–phonon vector is continuous at every center
in the actual complete electron H¹ graph, with its exact product derivatives. -/
theorem exists_continuous_localized_electronGraph (L : ℝ)
    (G : ResidualElectronSobolevSpace BosonicFockSpace) :
    ∃ H : Spatial.EuclideanSpace3 → ResidualElectronSobolevSpace BosonicFockSpace,
      Continuous H ∧ ∀ y,
        (H y).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) = electronLocalization L y (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) ∧
        ∀ j : Fin 3, (H y).val (StrongCoupling.Analysis.Sobolev.firstIndex j) =ᵐ[volume]
          (fun x => (electronLocalizationCoefficient L y x:ℂ) • G.val (StrongCoupling.Analysis.Sobolev.firstIndex j) x +
            (electronLocalizationCoefficientDerivative L j y x:ℂ) • G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) x) := by
  obtain ⟨C,D,hC0,hD0,hC,hD⟩ := exists_electronLocalization_graph_bounds L
  let b (y x : Spatial.EuclideanSpace3) : ℂ := electronLocalizationCoefficient L y x
  have hb (y) : ContDiff ℝ ∞ (b y) :=
    Complex.ofRealCLM.contDiff.comp (electronLocalizationCoefficient_contDiff L y)
  let H (y : Spatial.EuclideanSpace3) := residualElectronSobolevMultiplication (b y) (hb y)
    (Eventually.of_forall (hC y)) (fun j => Eventually.of_forall (hD j y)) G
  have hcont : Continuous H := continuous_residualElectronSobolevMultiplication_family b hb
    (Complex.continuous_ofReal.comp (electronLocalizationCoefficient_continuous L))
    (continuous_localization_complex_derivative L) hC0 hD0 hC hD G
  refine ⟨H,hcont,fun y => ⟨?_,fun j => ?_⟩⟩
  · change residualElectronFirstCoordinates _ _ (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) = _
    rw [residualElectronFirstCoordinates_zero]
    apply Lp.ext
    filter_upwards [boundedMultiplier_ae (b y) (hb y).continuous.measurable
      (Eventually.of_forall (hC y)) (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)),
      electronLocalization_ae L y (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))] with x hm hl
    exact hm.symm.trans hl.symm
  · change residualElectronFirstCoordinates _ _ (StrongCoupling.Analysis.Sobolev.firstIndex j) =ᵐ[volume] _
    rw [residualElectronFirstCoordinates_first]
    filter_upwards [Lp.coeFn_add
      (boundedMultiplier (b y) (hb y).continuous.measurable (Eventually.of_forall (hC y))
        (G.val (StrongCoupling.Analysis.Sobolev.firstIndex j)))
      (boundedMultiplier (StrongCoupling.Analysis.Sobolev.coordinateCoefficientDerivative (b y) j)
        (StrongCoupling.Analysis.Sobolev.contDiff_coordinateCoefficientDerivative (b y) (hb y) j).continuous.measurable
        (Eventually.of_forall (hD j y)) (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))),
      boundedMultiplier_ae (b y) (hb y).continuous.measurable (Eventually.of_forall (hC y))
        (G.val (StrongCoupling.Analysis.Sobolev.firstIndex j)),
      boundedMultiplier_ae (StrongCoupling.Analysis.Sobolev.coordinateCoefficientDerivative (b y) j)
        (StrongCoupling.Analysis.Sobolev.contDiff_coordinateCoefficientDerivative (b y) (hb y) j).continuous.measurable
        (Eventually.of_forall (hD j y)) (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))] with x ha hm hd
    rw [ha,Pi.add_apply,← hm,← hd]
    rw [electronLocalization_complex_coordinateDerivative]

end Spatial.Analysis

end
end
