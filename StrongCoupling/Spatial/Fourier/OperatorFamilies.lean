import StrongCoupling.Spatial.Basic
import StrongCoupling.Spatial.Fock.CanonicalCommutationRelations
import StrongCoupling.Spatial.Fourier.FieldInvariance

/-!
# Operator Families
-/

section

/-! MaximalRestrictions: source-normalized sector operations and their actual maximal
operators, restricted continuously to the same number graph carrier. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace SpatialInteraction
open Spatial Spatial.Bosons Spatial.Forms

theorem smeared_sector_pairing (f : Spatial.OnePhonon) (n : ℕ)
    (w : Spatial.Bosons.Sector n) (u : Spatial.Bosons.Sector (n+1)) :
    ⟪Spatial.Bosons.sectorCreation Spatial.Bosons.ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f) n w,u⟫_ℂ =
      ⟪w,Spatial.Bosons.sectorAnnihilation Spatial.Bosons.ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f) n u⟫_ℂ :=
  Spatial.Bosons.sectorCreation_pairing Spatial.Bosons.ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f) n w u

theorem smeared_adjoint_pairing (f : Spatial.OnePhonon) (w u : NumberFormSpace) :
    ⟪creationRestriction f w,numberFormEmbedding u⟫_ℂ =
      ⟪numberFormEmbedding w,annihilationRestriction f u⟫_ℂ := by
  exact Spatial.Bosons.ccr_graph_pair_creation f (numberFormEmbedding w) (creationRestriction f w)
    (numberFormEmbedding u) (annihilationRestriction f u)
    ((Spatial.Bosons.ordinaryCreation f).mem_graph
      (Spatial.Bosons.ordinaryCreationRootInput f (numberFormRootInput w)))
    ((Spatial.Bosons.ordinaryAnnihilation f).mem_graph
      (Spatial.Bosons.ordinaryAnnihilationRootInput f (numberFormRootInput u)))

theorem smeared_creation_norm_identity (f : Spatial.OnePhonon) (u : NumberFormSpace) :
    ‖creationRestriction f u‖ ^ 2 = ‖annihilationRestriction f u‖ ^ 2 +
      ‖f‖ ^ 2 * ‖numberFormEmbedding u‖ ^ 2 := by
  exact Spatial.Bosons.ordinaryCreation_norm_identity f
    (Spatial.Bosons.ordinaryAnnihilationRootInput f (numberFormRootInput u))
    (Spatial.Bosons.ordinaryCreationRootInput f (numberFormRootInput u)).property

theorem smeared_annihilation_norm_sq (f : Spatial.OnePhonon) (u : NumberFormSpace) :
    ‖annihilationRestriction f u‖ ^ 2 ≤
      ‖f‖ ^ 2 * (∑' m : ℕ, (m : ℝ) * ‖numberFormEmbedding u m‖ ^ 2) := by
  have h := annihilationRestriction_sharp_bound f u
  change ‖annihilationRestriction f u‖ ≤ _ at h
  have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr h
  rw [mul_pow, numberFormRoot_norm] at hs
  exact hs

theorem smeared_creation_graph_bound (f : Spatial.OnePhonon) :
    ‖creationRestriction f‖ ≤ ‖f‖ := creationRestriction_opNorm f

theorem smeared_annihilation_graph_bound (f : Spatial.OnePhonon) :
    ‖annihilationRestriction f‖ ≤ ‖f‖ := annihilationRestriction_opNorm f

/-- This exact sector formula retains the source factor sqrt(n+1), including
the scalar vacuum output n=0. -/
theorem smeared_annihilation_sector_contraction (f : Spatial.OnePhonon) (n : ℕ)
    (u : Spatial.Bosons.Sector (n+1)) :
    Spatial.Bosons.sectorAnnihilation Spatial.Bosons.ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f) n u =
      Spatial.Bosons.contraction volume f ((Real.sqrt (n+1 : ℕ) : ℂ) • sectorCurrying n u) :=
  ordinarySectorAnnihilation_contraction f n u

theorem smeared_annihilation_integrable (f : Spatial.OnePhonon) (u : NumberFormSpace) :
    Integrable (fun k => (starRingEnd ℂ) (f k) • annihilationField u k) volume :=
  annihilationRestriction_integrable f u

theorem smeared_annihilation_integral (f : Spatial.OnePhonon) (u : NumberFormSpace) :
    annihilationRestriction f u = ∫ k, (starRingEnd ℂ) (f k) • annihilationField u k :=
  annihilationRestriction_integral f u

theorem ambient_contraction_sections (f : Spatial.OnePhonon) (n : ℕ)
    (u : Spatial.Bosons.AmbientSector (n+1)) :
    ∀ᵐ K ∂Spatial.Bosons.sectorMeasure n,
      Integrable (fun k : Spatial.EuclideanSpace3 => (starRingEnd ℂ) (f k) *
        u ((Spatial.Bosons.splitCoordinates n 0).symm (k,K))) volume ∧
      Spatial.Bosons.contraction volume f (ambientCurrying n u) K =
        ∫ k : Spatial.EuclideanSpace3, (starRingEnd ℂ) (f k) *
          u ((Spatial.Bosons.splitCoordinates n 0).symm (k,K)) := by
  let v := Spatial.Bosons.splitUnitary n 0 u
  let w := Spatial.Bosons.swapProduct volume (Spatial.Bosons.sectorMeasure n) v
  have hw : w =ᵐ[(Spatial.Bosons.sectorMeasure n).prod (volume : Measure Spatial.EuclideanSpace3)]
      (fun p => u ((Spatial.Bosons.splitCoordinates n 0).symm (p.2,p.1))) :=
    (Spatial.Bosons.swapProduct_ae volume (Spatial.Bosons.sectorMeasure n) v).trans
      ((Measure.measurePreserving_swap (μ := Spatial.Bosons.sectorMeasure n)
        (ν := (volume : Measure Spatial.EuclideanSpace3))).quasiMeasurePreserving.ae
          (Spatial.Bosons.splitUnitary_ae n 0 u))
  have hsections := Measure.ae_ae_of_ae_prod hw
  have he : Spatial.Bosons.contraction volume f (ambientCurrying n u) =
      Spatial.Bosons.spectatorContraction (Spatial.Bosons.sectorMeasure n) volume f w :=
    contraction_inverseProduct_swap volume (Spatial.Bosons.sectorMeasure n) f v
  rw [he]
  filter_upwards [hsections, Spatial.Bosons.product_slice_memLp (Spatial.Bosons.sectorMeasure n) volume w,
    Spatial.Bosons.spectatorContractionClass_ae (Spatial.Bosons.sectorMeasure n) volume f w] with K hK hmem hvalue
  have hi := Spatial.Bosons.slice_contraction_integrable volume f hmem
  have hprod : (fun k : Spatial.EuclideanSpace3 => (starRingEnd ℂ) (f k) • w (K,k)) =ᵐ[volume]
      (fun k => (starRingEnd ℂ) (f k) * u ((Spatial.Bosons.splitCoordinates n 0).symm (k,K))) := by
    filter_upwards [hK] with k hk
    rw [hk, smul_eq_mul]
  refine ⟨hi.congr hprod, ?_⟩
  exact hvalue.trans (integral_congr_ae hprod)

theorem smeared_annihilation_sector_integral (f : Spatial.OnePhonon) (n : ℕ)
    (u : Spatial.Bosons.Sector (n+1)) :
    ∀ᵐ K ∂Spatial.Bosons.sectorMeasure n,
      Integrable (fun k : Spatial.EuclideanSpace3 => (starRingEnd ℂ) (f k) *
        Spatial.Bosons.sectorInclusion n u ((Spatial.Bosons.splitCoordinates n 0).symm (k,K))) volume ∧
      physicalSector n
        (Spatial.Bosons.sectorAnnihilation Spatial.Bosons.ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f) n u) K =
        (Real.sqrt (n+1 : ℕ) : ℂ) * (∫ k : Spatial.EuclideanSpace3, (starRingEnd ℂ) (f k) *
          Spatial.Bosons.sectorInclusion n u ((Spatial.Bosons.splitCoordinates n 0).symm (k,K))) := by
  let J : Spatial.Bosons.Sector n →ₗᵢ[ℂ] Spatial.Bosons.AmbientSector n := physicalSector n
  have hJ : Spatial.Bosons.amplify volume J.toContinuousLinearMap (sectorCurrying n u) =
      rawSectorCurrying n u := by
    apply Lp.ext
    filter_upwards [Spatial.Bosons.amplify_ae volume J.toContinuousLinearMap (sectorCurrying n u),
      sectorCurrying_kernelRepresentative_ae n u] with k hk hr
    exact hk.trans ((kernelRepresentative_physical n _).symm.trans hr)
  have he : physicalSector n
      (Spatial.Bosons.sectorAnnihilation Spatial.Bosons.ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f) n u) =
      (Real.sqrt (n+1 : ℕ) : ℂ) •
        Spatial.Bosons.contraction volume f (ambientCurrying n (Spatial.Bosons.sectorInclusion n u)) := by
    rw [ordinarySectorAnnihilation_contraction]
    change J.toContinuousLinearMap (Spatial.Bosons.contraction volume f
      ((Real.sqrt (n+1 : ℕ) : ℂ) • sectorCurrying n u)) = _
    rw [contraction_natural, map_smul, hJ, map_smul]
    rfl
  rw [he]
  filter_upwards [ambient_contraction_sections f n (Spatial.Bosons.sectorInclusion n u),
    Lp.coeFn_smul (Real.sqrt (n+1 : ℕ) : ℂ)
      (Spatial.Bosons.contraction volume f (ambientCurrying n (Spatial.Bosons.sectorInclusion n u)))] with K hK hs
  refine ⟨hK.1, ?_⟩
  simpa only [Pi.smul_apply, smul_eq_mul, hK.2] using hs

end SpatialInteraction

end
end

section

/-! SmearedIntegral: the source's smeared operators are exactly the retained restrictions.
The varying-creation expression is a conjugate-dual load. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace SpatialInteraction
open Spatial Spatial.Bosons Spatial.Forms

theorem smeared_operator_integral (f : Spatial.OnePhonon) (u : NumberFormSpace) :
    Integrable (fun k => (starRingEnd ℂ) (f k) • annihilationField u k) volume ∧
    annihilationRestriction f u = ∫ k, (starRingEnd ℂ) (f k) • annihilationField u k :=
  ⟨smeared_annihilation_integrable f u, smeared_annihilation_integral f u⟩

theorem smeared_operator_annihilation_bound (f : Spatial.OnePhonon) (u : NumberFormSpace) :
    ‖annihilationRestriction f u‖ ≤ ‖f‖ *
      ‖Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2) (numberFormRootInput u)‖ :=
  annihilationRestriction_sharp_bound f u

theorem smeared_operator_creation_bound (f : Spatial.OnePhonon) (u : NumberFormSpace) :
    ‖creationRestriction f u‖ ≤ ‖f‖ *
      ‖Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector (1/2)
        (Spatial.Bosons.shiftedNumberInput Spatial.Bosons.Sector (1/2) (by positivity) (numberFormRootInput u))‖ :=
  creationRestriction_sharp_bound f u

def varyingCreationLoad (G : Lp Spatial.Bosons.BosonicFockSpace 2 (volume : Measure Spatial.EuclideanSpace3)) :
    ConjugateLoad NumberFormSpace := (innerSLFlip ℂ G).comp annihilationField

theorem varyingCreationLoad_integrable
    (G : Lp Spatial.Bosons.BosonicFockSpace 2 (volume : Measure Spatial.EuclideanSpace3)) (w : NumberFormSpace) :
    Integrable (fun k => ⟪annihilationField w k,G k⟫_ℂ) volume :=
  L2.integrable_inner (𝕜 := ℂ) (annihilationField w) G

theorem varyingCreationLoad_integral
    (G : Lp Spatial.Bosons.BosonicFockSpace 2 (volume : Measure Spatial.EuclideanSpace3)) (w : NumberFormSpace) :
    varyingCreationLoad G w = ∫ k, ⟪annihilationField w k,G k⟫_ℂ := by
  change ⟪annihilationField w,G⟫_ℂ = _
  exact L2.inner_def _ _

theorem varyingCreationLoad_bound
    (G : Lp Spatial.Bosons.BosonicFockSpace 2 (volume : Measure Spatial.EuclideanSpace3)) (w : NumberFormSpace) :
    ‖varyingCreationLoad G w‖ ≤
      ‖Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2) (numberFormRootInput w)‖ * ‖G‖ := by
  have hn : ‖annihilationField w‖ =
      ‖Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2) (numberFormRootInput w)‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (annihilationField_norm_sq w)
  change ‖⟪annihilationField w,G⟫_ℂ‖ ≤ _
  exact (norm_inner_le_norm (annihilationField w) G).trans_eq (by rw [hn])

end SpatialInteraction

end
end

section

/-! OperatorFamilies: actual L² fields acted on by bounded operator families.
Second countability belongs to the momentum domain, never to the operator space. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal

namespace Spatial.Analysis
section OperatorFields
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

theorem continuousOperatorField_stronglyMeasurable (K : Set Spatial.EuclideanSpace3)
    (T : Spatial.EuclideanSpace3 → V →L[ℂ] W) (hT : ContinuousOn T K)
    (F : Lp V 2 (volume.restrict K)) :
    StronglyMeasurable (fun k : K => T k (F k)) := by
  have hTc : Continuous (fun k : K => T k) :=
    continuousOn_iff_continuous_domRestrict.mp hT
  have hTs := hTc.stronglyMeasurable
  have hFs : StronglyMeasurable (fun k : K => F (k : Spatial.EuclideanSpace3)) :=
    (Lp.stronglyMeasurable F).comp_measurable measurable_subtype_coe
  exact (ContinuousLinearMap.id ℂ (V →L[ℂ] W)).continuous₂.comp_stronglyMeasurable
    (hTs.prodMk hFs)

theorem operatorField_memLp (K : Set Spatial.EuclideanSpace3) (hK : MeasurableSet K)
    (T : Spatial.EuclideanSpace3 → V →L[ℂ] W) (hT : AEStronglyMeasurable T (volume.restrict K))
    (M : ℝ) (hM : ∀ k ∈ K, ‖T k‖ ≤ M) (F : Lp V 2 (volume.restrict K)) :
    MemLp (fun k => T k (F k)) 2 (volume.restrict K) := by
  have hm := (ContinuousLinearMap.id ℂ (V →L[ℂ] W)).aestronglyMeasurable_comp₂
    hT (Lp.memLp F).aestronglyMeasurable
  apply (Lp.memLp F).of_le_mul hm
  filter_upwards [self_mem_ae_restrict hK] with k hk
  exact ((T k).le_opNorm (F k)).trans
    (mul_le_mul_of_nonneg_right (hM k hk) (norm_nonneg _))

def operatorFieldValue (K : Set Spatial.EuclideanSpace3) (hK : MeasurableSet K)
    (T : Spatial.EuclideanSpace3 → V →L[ℂ] W) (hT : AEStronglyMeasurable T (volume.restrict K))
    (M : ℝ) (hM : ∀ k ∈ K, ‖T k‖ ≤ M) (F : Lp V 2 (volume.restrict K)) :
    Lp W 2 (volume.restrict K) :=
  (operatorField_memLp K hK T hT M hM F).toLp _

theorem operatorFieldValue_ae (K : Set Spatial.EuclideanSpace3) (hK : MeasurableSet K)
    (T : Spatial.EuclideanSpace3 → V →L[ℂ] W) (hT : AEStronglyMeasurable T (volume.restrict K))
    (M : ℝ) (hM : ∀ k ∈ K, ‖T k‖ ≤ M) (F : Lp V 2 (volume.restrict K)) :
    operatorFieldValue K hK T hT M hM F =ᵐ[volume.restrict K] (fun k => T k (F k)) :=
  (operatorField_memLp K hK T hT M hM F).coeFn_toLp

/-- This source norm bound retains the empty-set case even when M is negative. -/
theorem operatorFieldValue_norm (K : Set Spatial.EuclideanSpace3) (hK : MeasurableSet K)
    (T : Spatial.EuclideanSpace3 → V →L[ℂ] W) (hT : AEStronglyMeasurable T (volume.restrict K))
    (M : ℝ) (hM : ∀ k ∈ K, ‖T k‖ ≤ M) (F : Lp V 2 (volume.restrict K)) :
    ‖operatorFieldValue K hK T hT M hM F‖ ≤ M * ‖F‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [operatorFieldValue_ae K hK T hT M hM F,
    self_mem_ae_restrict hK] with k hk hmem
  rw [hk]
  exact ((T k).le_opNorm (F k)).trans
    (mul_le_mul_of_nonneg_right (hM k hmem) (norm_nonneg _))

theorem operatorFieldValue_representative (K : Set Spatial.EuclideanSpace3) (hK : MeasurableSet K)
    (T : Spatial.EuclideanSpace3 → V →L[ℂ] W) (hT : AEStronglyMeasurable T (volume.restrict K))
    (M : ℝ) (hM : ∀ k ∈ K, ‖T k‖ ≤ M) (F : Lp V 2 (volume.restrict K))
    (f : Spatial.EuclideanSpace3 → V) (hf : (F : Spatial.EuclideanSpace3 → V) =ᵐ[volume.restrict K] f) :
    operatorFieldValue K hK T hT M hM F =ᵐ[volume.restrict K] (fun k => T k (f k)) :=
  (operatorFieldValue_ae K hK T hT M hM F).trans
    (hf.mono (fun k hk => congrArg (T k) hk))

def operatorFieldLinear (K : Set Spatial.EuclideanSpace3) (hK : MeasurableSet K)
    (T : Spatial.EuclideanSpace3 → V →L[ℂ] W) (hT : AEStronglyMeasurable T (volume.restrict K))
    (M : ℝ) (hM : ∀ k ∈ K, ‖T k‖ ≤ M) :
    Lp V 2 (volume.restrict K) →ₗ[ℂ] Lp W 2 (volume.restrict K) where
  toFun := operatorFieldValue K hK T hT M hM
  map_add' F G := by
    apply Lp.ext
    filter_upwards [operatorFieldValue_ae K hK T hT M hM (F+G),
      operatorFieldValue_ae K hK T hT M hM F, operatorFieldValue_ae K hK T hT M hM G,
      Lp.coeFn_add F G,
      Lp.coeFn_add (operatorFieldValue K hK T hT M hM F) (operatorFieldValue K hK T hT M hM G)]
      with k hs hf hg hin hout
    simp only [Pi.add_apply] at hin hout
    rw [hs, hin, hout, map_add, ← hf, ← hg]
  map_smul' c F := by
    apply Lp.ext
    filter_upwards [operatorFieldValue_ae K hK T hT M hM (c • F),
      operatorFieldValue_ae K hK T hT M hM F, Lp.coeFn_smul c F,
      Lp.coeFn_smul c (operatorFieldValue K hK T hT M hM F)] with k hs hf hin hout
    simp only [Pi.smul_apply] at hin hout
    simp only [RingHom.id_apply]
    rw [hs, hin, hout, map_smul, ← hf]

def operatorFieldAction (K : Set Spatial.EuclideanSpace3) (hK : MeasurableSet K)
    (T : Spatial.EuclideanSpace3 → V →L[ℂ] W) (hT : AEStronglyMeasurable T (volume.restrict K))
    (M : ℝ) (hM : ∀ k ∈ K, ‖T k‖ ≤ M) :
    Lp V 2 (volume.restrict K) →L[ℂ] Lp W 2 (volume.restrict K) :=
  (operatorFieldLinear K hK T hT M hM).mkContinuous M
    (operatorFieldValue_norm K hK T hT M hM)

def continuousOperatorFieldAction (K : Set Spatial.EuclideanSpace3) (hK : MeasurableSet K)
    (T : Spatial.EuclideanSpace3 → V →L[ℂ] W) (hT : ContinuousOn T K)
    (M : ℝ) (hM : ∀ k ∈ K, ‖T k‖ ≤ M) :
    Lp V 2 (volume.restrict K) →L[ℂ] Lp W 2 (volume.restrict K) :=
  operatorFieldAction K hK T (hT.aestronglyMeasurable hK) M hM

theorem continuousOperatorFieldAction_ae (K : Set Spatial.EuclideanSpace3) (hK : MeasurableSet K)
    (T : Spatial.EuclideanSpace3 → V →L[ℂ] W) (hT : ContinuousOn T K)
    (M : ℝ) (hM : ∀ k ∈ K, ‖T k‖ ≤ M) (F : Lp V 2 (volume.restrict K)) :
    continuousOperatorFieldAction K hK T hT M hM F =ᵐ[volume.restrict K] (fun k => T k (F k)) :=
  operatorFieldValue_ae K hK T (hT.aestronglyMeasurable hK) M hM F

theorem continuousOperatorFieldAction_norm (K : Set Spatial.EuclideanSpace3) (hK : MeasurableSet K)
    (T : Spatial.EuclideanSpace3 → V →L[ℂ] W) (hT : ContinuousOn T K)
    (M : ℝ) (hM : ∀ k ∈ K, ‖T k‖ ≤ M) (F : Lp V 2 (volume.restrict K)) :
    ‖continuousOperatorFieldAction K hK T hT M hM F‖ ≤ M * ‖F‖ := by
  change ‖operatorFieldValue K hK T (hT.aestronglyMeasurable hK) M hM F‖ ≤ M * ‖F‖
  exact operatorFieldValue_norm K hK T (hT.aestronglyMeasurable hK) M hM F

theorem continuousOperatorFieldAction_representative (K : Set Spatial.EuclideanSpace3) (hK : MeasurableSet K)
    (T : Spatial.EuclideanSpace3 → V →L[ℂ] W) (hT : ContinuousOn T K)
    (M : ℝ) (hM : ∀ k ∈ K, ‖T k‖ ≤ M) (F : Lp V 2 (volume.restrict K))
    (f : Spatial.EuclideanSpace3 → V) (hf : (F : Spatial.EuclideanSpace3 → V) =ᵐ[volume.restrict K] f) :
    continuousOperatorFieldAction K hK T hT M hM F =ᵐ[volume.restrict K] (fun k => T k (f k)) :=
  operatorFieldValue_representative K hK T (hT.aestronglyMeasurable hK) M hM F f hf

section Limits
variable {ι : Type*} (l : Filter ι) [NeBot l] [IsCountablyGenerated l]

theorem limitOperatorFamily_aestronglyMeasurable (K : Set Spatial.EuclideanSpace3) (hK : MeasurableSet K)
    (T : ι → Spatial.EuclideanSpace3 → V →L[ℂ] W) (S : Spatial.EuclideanSpace3 → V →L[ℂ] W)
    (hT : ∀ i, ContinuousOn (T i) K)
    (hlim : ∀ k ∈ K, Tendsto (fun i => T i k) l (𝓝 (S k))) :
    AEStronglyMeasurable S (volume.restrict K) := by
  apply aestronglyMeasurable_of_tendsto_ae l (f := T)
  · intro i
    exact (hT i).aestronglyMeasurable hK
  · filter_upwards [self_mem_ae_restrict hK] with k hk
    exact hlim k hk

theorem limitOperatorField_stronglyMeasurable (K : Set Spatial.EuclideanSpace3)
    (T : ι → Spatial.EuclideanSpace3 → V →L[ℂ] W) (S : Spatial.EuclideanSpace3 → V →L[ℂ] W)
    (hT : ∀ i, ContinuousOn (T i) K)
    (hlim : ∀ k ∈ K, Tendsto (fun i => T i k) l (𝓝 (S k)))
    (F : Lp V 2 (volume.restrict K)) :
    StronglyMeasurable (fun k : K => S k (F k)) := by
  have hs : StronglyMeasurable (fun k : K => S k) := by
    apply stronglyMeasurable_of_tendsto l (f := fun i (k : K) => T i k)
    · intro i
      exact (continuousOn_iff_continuous_domRestrict.mp (hT i)).stronglyMeasurable
    · exact tendsto_pi_nhds.mpr (fun k : K => hlim k k.property)
  have hF : StronglyMeasurable (fun k : K => F (k : Spatial.EuclideanSpace3)) :=
    (Lp.stronglyMeasurable F).comp_measurable measurable_subtype_coe
  exact (ContinuousLinearMap.id ℂ (V →L[ℂ] W)).continuous₂.comp_stronglyMeasurable
    (hs.prodMk hF)

theorem limitOperatorFamily_bound (K : Set Spatial.EuclideanSpace3)
    (T : ι → Spatial.EuclideanSpace3 → V →L[ℂ] W) (S : Spatial.EuclideanSpace3 → V →L[ℂ] W)
    (hlim : ∀ k ∈ K, Tendsto (fun i => T i k) l (𝓝 (S k)))
    (M : ℝ) (hM : ∀ i, ∀ k ∈ K, ‖T i k‖ ≤ M) :
    ∀ k ∈ K, ‖S k‖ ≤ M := by
  intro k hk
  exact le_of_tendsto (hlim k hk).norm (Eventually.of_forall (fun i => hM i k hk))

/-- The same class construction for pointwise operator-norm limits; both natural
sequences and the real ultraviolet-cutoff filter are supported. -/
def limitOperatorFieldAction (K : Set Spatial.EuclideanSpace3) (hK : MeasurableSet K)
    (T : ι → Spatial.EuclideanSpace3 → V →L[ℂ] W) (S : Spatial.EuclideanSpace3 → V →L[ℂ] W)
    (hT : ∀ i, ContinuousOn (T i) K)
    (hlim : ∀ k ∈ K, Tendsto (fun i => T i k) l (𝓝 (S k)))
    (M : ℝ) (hM : ∀ i, ∀ k ∈ K, ‖T i k‖ ≤ M) :
    Lp V 2 (volume.restrict K) →L[ℂ] Lp W 2 (volume.restrict K) :=
  operatorFieldAction K hK S (limitOperatorFamily_aestronglyMeasurable l K hK T S hT hlim)
    M (limitOperatorFamily_bound l K T S hlim M hM)

theorem limitOperatorFieldAction_ae (K : Set Spatial.EuclideanSpace3) (hK : MeasurableSet K)
    (T : ι → Spatial.EuclideanSpace3 → V →L[ℂ] W) (S : Spatial.EuclideanSpace3 → V →L[ℂ] W)
    (hT : ∀ i, ContinuousOn (T i) K)
    (hlim : ∀ k ∈ K, Tendsto (fun i => T i k) l (𝓝 (S k)))
    (M : ℝ) (hM : ∀ i, ∀ k ∈ K, ‖T i k‖ ≤ M) (F : Lp V 2 (volume.restrict K)) :
    limitOperatorFieldAction l K hK T S hT hlim M hM F =ᵐ[volume.restrict K] (fun k => S k (F k)) :=
  operatorFieldValue_ae K hK S (limitOperatorFamily_aestronglyMeasurable l K hK T S hT hlim)
    M (limitOperatorFamily_bound l K T S hlim M hM) F

theorem limitOperatorFieldAction_norm (K : Set Spatial.EuclideanSpace3) (hK : MeasurableSet K)
    (T : ι → Spatial.EuclideanSpace3 → V →L[ℂ] W) (S : Spatial.EuclideanSpace3 → V →L[ℂ] W)
    (hT : ∀ i, ContinuousOn (T i) K)
    (hlim : ∀ k ∈ K, Tendsto (fun i => T i k) l (𝓝 (S k)))
    (M : ℝ) (hM : ∀ i, ∀ k ∈ K, ‖T i k‖ ≤ M) (F : Lp V 2 (volume.restrict K)) :
    ‖limitOperatorFieldAction l K hK T S hT hlim M hM F‖ ≤ M * ‖F‖ := by
  change ‖operatorFieldValue K hK S
    (limitOperatorFamily_aestronglyMeasurable l K hK T S hT hlim)
      M (limitOperatorFamily_bound l K T S hlim M hM) F‖ ≤ M * ‖F‖
  exact operatorFieldValue_norm K hK S
    (limitOperatorFamily_aestronglyMeasurable l K hK T S hT hlim)
      M (limitOperatorFamily_bound l K T S hlim M hM) F

theorem limitOperatorFieldAction_representative (K : Set Spatial.EuclideanSpace3) (hK : MeasurableSet K)
    (T : ι → Spatial.EuclideanSpace3 → V →L[ℂ] W) (S : Spatial.EuclideanSpace3 → V →L[ℂ] W)
    (hT : ∀ i, ContinuousOn (T i) K)
    (hlim : ∀ k ∈ K, Tendsto (fun i => T i k) l (𝓝 (S k)))
    (M : ℝ) (hM : ∀ i, ∀ k ∈ K, ‖T i k‖ ≤ M) (F : Lp V 2 (volume.restrict K))
    (f : Spatial.EuclideanSpace3 → V) (hf : (F : Spatial.EuclideanSpace3 → V) =ᵐ[volume.restrict K] f) :
    limitOperatorFieldAction l K hK T S hT hlim M hM F =ᵐ[volume.restrict K] (fun k => S k (f k)) :=
  operatorFieldValue_representative K hK S
    (limitOperatorFamily_aestronglyMeasurable l K hK T S hT hlim)
      M (limitOperatorFamily_bound l K T S hlim M hM) F f hf

end Limits

end OperatorFields
end Spatial.Analysis

end
end
