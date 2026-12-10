import ExcitationLowerBound.Center.Measure.CollectiveCenterWorkingRadius
import ExcitationLowerBound.Center.Partition.IntegratedCenterLocalization
import ExcitationLowerBound.Ground.Displacement.ConfigurationLocalizationIdentity
import ExcitationLowerBound.Ground.Displacement.NumberProfileConstantFieldLocalization
import ExcitationLowerBound.Ground.Displacement.PekarResidualElectronGap
import ExcitationLowerBound.Ground.Preparation.BoundedDensityKernels
import ExcitationLowerBound.Ground.Preparation.PhysicalAlphaGraphNorms
import ExcitationLowerBound.Tube.Partition.RealConfigurationKernel
import StrongCoupling.Analysis.Riesz.Coulomb
import StrongCoupling.Analysis.Riesz.Polarization
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Fock.Amplification

/-!
# Centered Support
-/

section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators SpatialInteraction.GrossTransform

/-- Specialization of the verified original singular full-space IMS to
literal number profiles; operators are identified by their actual kernels. -/
theorem numberProfile_fullIMS :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) (ha : 1 ≤ α)
      (χ η : ℝ → ℝ) (hχ : ∀ t, |χ t| ≤ 1) (hη : ∀ t, |η t| ≤ 1)
      (hpart : ∀ t, χ t^2+η t^2=1) (Lχ Lη : ℝ≥0)
      (hLχ : LipschitzWith Lχ χ) (hLη : LipschitzWith Lη η) (M : ℝ), 1 ≤ M →
      ∀ u : FreeFormDomain,
      |(fullSpacePhysicalForm α ha
          (show freeFormOperator.domain from numberProfileFormInput χ hχ M u)
          (show freeFormOperator.domain from numberProfileFormInput χ hχ M u)).re+
        (fullSpacePhysicalForm α ha
          (show freeFormOperator.domain from numberProfileFormInput η hη M u)
          (show freeFormOperator.domain from numberProfileFormInput η hη M u)).re-
        (fullSpacePhysicalForm α ha (show freeFormOperator.domain from u)
          (show freeFormOperator.domain from u)).re| ≤
      C*(((Lχ:ℝ)^2+(Lη:ℝ)^2)/M^2)*
        (‖freeMomentumModulus ⟨u.val,freeForm_momentum_mem
          (show freeFormOperator.domain from u)⟩‖^2+
         α⁻¹^2*‖physicalNumberPower (1/2) (uniformRootInput u)‖^2+‖u.val‖^2) := by
  obtain ⟨C,hC,hfull,hfiber⟩ := configurationLocalizationIdentity.{0}
  refine ⟨C,hC,?_⟩
  intro α ha χ η hχ hη hpart Lχ Lη hLχ hLη M hM u
  let a : ∀ n, Coordinates n → ℝ := fun n _ => χ ((n:ℝ)/M)
  let b : ∀ n, Coordinates n → ℝ := fun n _ => η ((n:ℝ)/M)
  let κ := ((Lχ:ℝ)^2+(Lη:ℝ)^2)/M^2
  have hκ : 0 ≤ κ := by dsimp only [κ]; positivity
  have hinc (n : ℕ) : |χ (((n:ℝ)+1)/M)-χ ((n:ℝ)/M)|^2+
      |η (((n:ℝ)+1)/M)-η ((n:ℝ)/M)|^2 ≤ κ := by
    have hx := numberProfile_neighbor_bound χ M Lχ hLχ hM n
    have hy := numberProfile_neighbor_bound η M Lη hLη hM n
    have hx' : 0 ≤ (Lχ:ℝ)/M := div_nonneg Lχ.coe_nonneg (by linarith)
    have hy' : 0 ≤ (Lη:ℝ)/M := div_nonneg Lη.coe_nonneg (by linarith)
    have hxs := (sq_le_sq₀ (abs_nonneg _) hx').mpr hx
    have hys := (sq_le_sq₀ (abs_nonneg _) hy').mpr hy
    exact (add_le_add hxs hys).trans_eq (by dsimp only [κ]; ring)
  obtain ⟨X,Y,hX,hY,hn,hims⟩ := hfull α ha κ hκ a b
    (fun _ => measurable_const) (fun _ => measurable_const) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun n => ae_of_all _ (fun _ => hpart ((n:ℝ)/M)))
    (fun n => ae_of_all _ (fun _ => by simpa only [a,b,Nat.cast_add,Nat.cast_one] using hinc n))
  have hXe : X=numberProfileMultiplier χ hχ M := configurationMultiplier_kernel_unique a X _ hX
    (realConfigurationMultiplier_kernel _ _ _ _)
  have hYe : Y=numberProfileMultiplier η hη M := configurationMultiplier_kernel_unique b Y _ hY
    (realConfigurationMultiplier_kernel _ _ _ _)
  obtain ⟨v,w,hv,hw,hbound⟩ := hims u
  rw [hXe] at hv
  rw [hYe] at hw
  have hv' : v=numberProfileFormInput χ hχ M u := Subtype.ext hv
  have hw' : w=numberProfileFormInput η hη M u := Subtype.ext hw
  rw [hv',hw'] at hbound
  exact hbound

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- Original residual density fields add whenever the original physical
pointwise norm densities add; proved through the retained Riesz realization. -/
theorem pekarPhysicalResidualDensityField_partition {I : Type*} [Countable I]
    (b : HilbertBasis I ℂ BosonicFockSpace)
    (G H K : ResidualElectronSobolevSpace BosonicFockSpace)
    (hpart : (fun x => residualElectronDensity (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) x+residualElectronDensity (H.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) x) =ᵐ[volume]
      residualElectronDensity (K.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))) :
    pekarPhysicalResidualDensityField b G+pekarPhysicalResidualDensityField b H=
      pekarPhysicalResidualDensityField b K := by
  obtain ⟨hg1,hg3,hg⟩ := pekarPhysicalResidualDensityField_eq_riesz b G
  obtain ⟨hh1,hh3,hh⟩ := pekarPhysicalResidualDensityField_eq_riesz b H
  obtain ⟨hk1,hk3,hk⟩ := pekarPhysicalResidualDensityField_eq_riesz b K
  rw [hg,hh,hk,← StrongCoupling.Analysis.Riesz.densityValue_add hg1 hg3 hh1 hh3]
  exact rieszRealDensityValue_congr_ae _ _ (hg1.add hh1) (hg3.add hh3) hk1 hk3 hpart

/-- Pointwise physical norm partition for the same original phonon maps;
no probability normalization or replacement density is used. -/
theorem residualElectronDensity_amplified_partition
    (X Y : BosonicFockSpace →L[ℂ] BosonicFockSpace)
    (hpart : ∀ v, ‖X v‖^2+‖Y v‖^2=‖v‖^2)
    (G H K : ResidualElectronSobolevSpace BosonicFockSpace)
    (hG : G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)=amplify volume X (K.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)))
    (hH : H.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)=amplify volume Y (K.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))) :
    (fun x => residualElectronDensity (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) x+residualElectronDensity (H.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) x) =ᵐ[volume]
      residualElectronDensity (K.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) := by
  filter_upwards [amplify_ae volume X (K.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)),
    amplify_ae volume Y (K.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))] with x hx hy
  unfold residualElectronDensity
  rw [hG,hH,hx,hy]
  exact hpart _

end Spatial.Analysis

end
end

section

noncomputable section
open Filter TopologicalSpace
open scoped Topology ENNReal
namespace Spatial.Analysis

/-- The existing countable Hilbert direct sum is separable when its summands
are separable; the proof uses its original single-coordinate maps and sums. -/
theorem separableSpace_lp_two (E : ℕ → Type*) [∀ n, NormedAddCommGroup (E n)]
    [∀ n, NormedSpace ℂ (E n)] [∀ n, SeparableSpace (E n)] : SeparableSpace (lp E 2) := by
  let S : Set (lp E 2) := ⋃ n, Set.range (lp.singleContinuousLinearMap ℂ E 2 n)
  have hS : IsSeparable S := IsSeparable.iUnion (fun n =>
    isSeparable_range (lp.singleContinuousLinearMap ℂ E 2 n).continuous)
  have hspan : IsSeparable (closure (Submodule.span ℂ S : Set (lp E 2))) := hS.span.closure
  have hclosure : closure (Submodule.span ℂ S : Set (lp E 2))=Set.univ := by
    apply Set.eq_univ_of_forall
    intro u
    apply isClosed_closure.mem_of_tendsto (lp.hasSum_single (by norm_num : (2:ℝ≥0∞) ≠ ⊤) u)
    apply Eventually.of_forall
    intro s
    apply subset_closure
    apply Submodule.sum_mem
    intro n _
    apply Submodule.subset_span
    exact Set.mem_iUnion.mpr ⟨n,⟨u n,rfl⟩⟩
  rw [hclosure] at hspan
  exact isSeparable_univ_iff.mp hspan

end Spatial.Analysis
namespace Spatial.Bosons

instance sectorSecondCountableTopology (n : ℕ) : SecondCountableTopology (Sector n) := by
  cases n with
  | zero => exact inferInstanceAs (SecondCountableTopology ℂ)
  | succ n =>
    have : MeasureTheory.IsSeparable (sectorMeasure (n+1)) := inferInstance
    have : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
    have : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
    have : SecondCountableTopology (AmbientSector (n+1)) := by
      unfold AmbientSector
      infer_instance
    exact inferInstanceAs (SecondCountableTopology (symmetricSector (n+1)))

/-- Separability of the original Fock carrier, with its scalar vacuum. -/
instance bosonicFockSpaceSeparable : SeparableSpace BosonicFockSpace :=
  Spatial.Analysis.separableSpace_lp_two Sector

end Spatial.Bosons
namespace Spatial.Analysis

/-- Every orthonormal family in a separable Hilbert space has countable index. -/
theorem orthonormal_countable_index {I H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [SeparableSpace H] (b : I → H) (hb : Orthonormal ℂ b) : Countable I := by
  have hdist (i j : I) (hij : i ≠ j) : 1 ≤ dist (b i) (b j) := by
    have h := norm_sub_sq (𝕜 := ℂ) (b i) (b j)
    rw [hb.norm_eq_one i,hb.norm_eq_one j,hb.inner_eq_zero hij] at h
    simp only [one_pow,RCLike.zero_re,mul_zero,sub_zero] at h
    rw [dist_eq_norm]
    nlinarith only [h,norm_nonneg (b i-b j)]
  have hdisjoint : Pairwise (fun i j => Disjoint (Metric.ball (b i) (1/3:ℝ)) (Metric.ball (b j) (1/3:ℝ))) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hi hj
    have h₁ : dist (b i) z < (1/3:ℝ) := by simpa only [Metric.mem_ball,dist_comm] using hi
    have h₂ : dist z (b j) < (1/3:ℝ) := hj
    have ht := dist_triangle (b i) z (b j)
    have hd := hdist i j hij
    linarith only [h₁,h₂,ht,hd]
  exact hdisjoint.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball)
    (fun i => ⟨b i,by simp⟩)

/-- A countable Hilbert basis exists on the same original Fock space. -/
theorem exists_countableFockHilbertBasis :
    ∃ I : Type, Countable I ∧ Nonempty (HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) := by
  obtain ⟨S,b,hb⟩ := exists_hilbertBasis ℂ Spatial.Bosons.BosonicFockSpace
  exact ⟨S,orthonormal_countable_index b b.orthonormal,⟨b⟩⟩

def fockHilbertBasisIndex : Type := exists_countableFockHilbertBasis.choose

instance fockHilbertBasisIndexCountable : Countable fockHilbertBasisIndex :=
  exists_countableFockHilbertBasis.choose_spec.1

def unshiftedFockHilbertBasis : HilbertBasis fockHilbertBasisIndex ℂ Spatial.Bosons.BosonicFockSpace :=
  Classical.choice exists_countableFockHilbertBasis.choose_spec.2

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators

/-- Energy of the original physical form after its actual constant Weyl map. -/
def constantWeylPhysicalEnergy (α : ℝ) (ha : 1 ≤ α) (f : OneBoson) (u : FreeFormDomain) : ℝ :=
  (fullSpacePhysicalForm α ha
    (show freeFormOperator.domain from constantWeylFormInput f u)
    (show freeFormOperator.domain from constantWeylFormInput f u)).re

/-- Original constant-smearing annihilation pairing on the actual Bochner graph. -/
def physicalConstantAnnihilationPairing (g : OneBoson) (u : FreeFormDomain) : ℂ :=
  inner ℂ u.val ((ordinaryAnnihilationHalfMap g).compLpL 2 volume (unshiftedNumberGraphFamily u))

/-- exact shifted localization identity: original density and scalar terms
split, leaving the native singular IMS error plus the literal constant-field
annihilation error. No bottom or energy assumption is used. -/
theorem numberProfile_shiftedEnergy_localization_identity
    (α : ℝ) (ha : 1 ≤ α) (f : OneBoson)
    (χ η : ℝ → ℝ) (hχ : ∀ t, |χ t| ≤ 1) (hη : ∀ t, |η t| ≤ 1)
    (hpart : ∀ t, χ t^2+η t^2=1) (M : ℝ) (u : FreeFormDomain) :
    let X := numberProfileFormInput χ hχ M u
    let Y := numberProfileFormInput η hη M u
    constantWeylPhysicalEnergy α ha f X+constantWeylPhysicalEnergy α ha f Y-
      constantWeylPhysicalEnergy α ha f u =
    (fullSpacePhysicalForm α ha (show freeFormOperator.domain from X)
      (show freeFormOperator.domain from X)).re+
    (fullSpacePhysicalForm α ha (show freeFormOperator.domain from Y)
      (show freeFormOperator.domain from Y)).re-
    (fullSpacePhysicalForm α ha (show freeFormOperator.domain from u)
      (show freeFormOperator.domain from u)).re +
    2*α⁻¹^2*(physicalConstantAnnihilationPairing f X+
      physicalConstantAnnihilationPairing f Y-physicalConstantAnnihilationPairing f u).re := by
  let X := numberProfileFormInput χ hχ M u
  let Y := numberProfileFormInput η hη M u
  obtain ⟨G,hG,hgradG⟩ := exists_freeForm_electronGradient u
  obtain ⟨H,hH,hgradH⟩ := exists_freeForm_electronGradient X
  obtain ⟨K,hK,hgradK⟩ := exists_freeForm_electronGradient Y
  have hH' : H.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)=
      amplify volume (numberProfileMultiplier χ hχ M) (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) := by
    rw [hH,hG]
    rfl
  have hK' : K.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)=
      amplify volume (numberProfileMultiplier η hη M) (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) := by
    rw [hK,hG]
    rfl
  have hdensity := pekarPhysicalResidualDensityField_partition unshiftedFockHilbertBasis H K G
    (residualElectronDensity_amplified_partition _ _
      (numberProfile_partition_norm χ η hχ hη hpart M) H K G hH' hK')
  have hd := congrArg (fun v : OneBoson => (((α⁻¹:ℝ):ℂ)*inner ℂ v f).re) hdensity
  simp only [inner_add_left,mul_add,Complex.add_re] at hd
  have hn := numberProfile_full_partition_norm χ η hχ hη hpart M u.val
  change ‖X.val‖^2+‖Y.val‖^2=‖u.val‖^2 at hn
  have hs := congrArg (fun t : ℝ => α⁻¹^2*‖f‖^2*t) hn
  rw [mul_add] at hs
  have hu := fullSpacePhysicalForm_weyl unshiftedFockHilbertBasis α ha u G hG f
  have hx := fullSpacePhysicalForm_weyl unshiftedFockHilbertBasis α ha X H hH f
  have hy := fullSpacePhysicalForm_weyl unshiftedFockHilbertBasis α ha Y K hK f
  dsimp only [constantWeylPhysicalEnergy,physicalConstantAnnihilationPairing]
  rw [hx,hy,hu]
  simp only [Complex.add_re,Complex.sub_re]
  dsimp only [X,Y] at hs ⊢
  nlinarith only [hs,hd]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators SpatialInteraction.GrossTransform

/-- Source normalized centered preparation with the inner tube chosen after
the classical centering-polynomial overlap tolerance. -/
theorem exists_integratedCenterLocalization_radius (δ : ℝ) (hδ : 0 < δ)
    (hδtube : δ ≤ collectiveCenterWorkingRadius/4) :
    ∃ C₁ C A : ℝ, 0 < C₁ ∧ 0 < C ∧ 1 ≤ A ∧
    ∀ (α : ℝ) (hα : 1 ≤ α), A ≤ α → ∃ z : FreeFormDomain,
      ‖z.val‖=1 ∧
      (fullSpacePhysicalForm α hα (show freeFormOperator.domain from z)
        (show freeFormOperator.domain from z)).re ≤ fullSpacePhysicalBottom α hα+C*α⁻¹^2 ∧
      (∀ n : ℕ, C₁*α^2 < (n:ℝ) → bochnerCoordinate volume Sector n z.val=0) ∧
      JointConfigurationSupported z.val {c |
        empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c < δ ∧
        ‖collectiveCenter (scaledEmpiricalConfigurationMeasure α c.2)‖ ≤ α⁻¹} := by
  obtain ⟨C₁,D,A₀,hC₁,hD,hA₀,hprep⟩ := exists_approximateGroundStatePreparation_radius δ hδ
  obtain ⟨ι,B,_⟩ := exists_hilbertBasis ℂ OneBoson
  obtain ⟨C,hC,hcenter⟩ := exists_centered_component_cost B D
  let R := collectiveCenterWorkingRadius
  have hR : 0 < R := collectiveCenterWorkingRadius_pos
  let A := max A₀ (4/R+1)
  refine ⟨C₁,D+C,A,hC₁,add_pos hD hC,hA₀.trans (le_max_left _ _),?_⟩
  intro α hα hlarge
  have ha : 0 < α := by linarith
  have hi : 0 ≤ α⁻¹ := inv_nonneg.mpr ha.le
  have hi1 : α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hα
  have hi2 : α⁻¹^2 ≤ 1 := pow_le_one₀ hi hi1
  have hi4 : α⁻¹^4 ≤ 1 := pow_le_one₀ hi hi1
  have hsmall : α⁻¹^2 < collectiveCenterWorkingRadius/4 := by
    have hlargeR : 4/R+1 ≤ α := (le_max_right _ _).trans hlarge
    have hc : (R/4)*(4/R)=1 := by field_simp
    have hm := mul_le_mul_of_nonneg_left hlargeR (div_pos hR (by norm_num : (0:ℝ)<4)).le
    have ht : 1 < (R/4)*α := by nlinarith
    have hinv : α⁻¹ < R/4 := (inv_lt_iff_one_lt_mul₀ ha).mpr ht
    have hisq : α⁻¹^2 ≤ α⁻¹ := by nlinarith [mul_nonneg hi (sub_nonneg.mpr hi1)]
    exact hisq.trans_lt hinv
  obtain ⟨u,hu,hEu,hwindow,hsupport⟩ := hprep α hα ((le_max_left _ _).trans hlarge)
  have hcap : (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u)
      (show freeFormOperator.domain from u)).re ≤ StrongCoupling.Pekar.massEnergy 1+D := by
    have he := fullSpacePhysicalBottom_le_ePek α hα
    have hd := mul_le_mul_of_nonneg_left hi4 hD.le
    linarith only [hEu,he,hd]
  have hB : 0 ≤ C₁*α^2 := mul_nonneg hC₁.le (sq_nonneg _)
  have hcut := cutoff_of_physicalSectorWindow (C₁*α^2) hB u.val hwindow
  obtain ⟨z,hz,hEz,hzCut,hzSupport⟩ := hcenter α hα δ hδtube hsmall
    ⌊C₁*α^2⌋₊ u hu hcap hsupport hcut
  refine ⟨z,hz,?_,(physicalSectorWindow_iff_cutoff (C₁*α^2) hB z.val).mpr hzCut,hzSupport⟩
  have hrate : α⁻¹^4 ≤ α⁻¹^2 := by
    nlinarith [mul_nonneg (sq_nonneg α⁻¹) (sub_nonneg.mpr hi2)]
  have hd := mul_le_mul_of_nonneg_left hrate hD.le
  linarith only [hEu,hEz,hd]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- Actual centered configuration support gives the same AE event for the
original Born law; the original measurable center extension justifies it. -/
theorem jointConfigurationSupported_ae_centered (α δ a : ℝ) (hδ : 0 < δ)
    (hδtube : δ ≤ collectiveCenterTubeRadius) (U : ElectronPhononSpace)
    (hsupport : JointConfigurationSupported U {c |
      empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c < δ ∧
      ‖collectiveCenter (scaledEmpiricalConfigurationMeasure α c.2)‖ ≤ a}) :
    ∀ᵐ c ∂jointConfigurationMeasure U,
      empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c < δ ∧
      ‖collectiveCenter (scaledEmpiricalConfigurationMeasure α c.2)‖ ≤ a := by
  let S : Set JointConfiguration := {c |
    empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c < δ ∧
    ‖jointCollectiveCenter α δ c‖ ≤ a}
  have hS : MeasurableSet S :=
    (measurableSet_lt (empiricalOrbitDistance_measurable α (fieldDensityMeasure StrongCoupling.Pekar.centeredField))
      measurable_const).inter
      (measurableSet_le (jointCollectiveCenter_measurable α δ hδ hδtube).norm measurable_const)
  have hsup : JointConfigurationSupported U S := by
    intro n
    filter_upwards [hsupport n] with Y hY
    intro hnot
    apply hY
    intro hc
    apply hnot
    exact ⟨hc.1,(congrArg norm (jointCollectiveCenter_eq α δ ⟨n,Y⟩ hc.1)).trans_le hc.2⟩
  filter_upwards [jointConfigurationSupported_ae U S hS hsup] with c hc
  refine ⟨hc.1,?_⟩
  rw [← jointCollectiveCenter_eq α δ c hc.1]
  exact hc.2

end Spatial.Analysis

end
end
