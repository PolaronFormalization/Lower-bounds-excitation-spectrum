import StrongCoupling.Spatial.Fourier.ProductContraction
import StrongCoupling.Spatial.Probability.FiniteBoundedLipschitzDistance
import StrongCoupling.Spatial.Probability.FiniteCutoffCompression
import StrongCoupling.Spatial.Probability.FiniteCutoffExtraction
import StrongCoupling.Spatial.Regularity.TailAnnihilation

/-!
# Density Kernel Products
-/

section

/-! Exact block factorization of the original particle configuration space.
The first m coordinates are residual and the last k are extracted, as in
`finiteCutoffExtraction`. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Bosons

/-- Literal split into the first m and last k original coordinates. -/
def configurationBlockCoordinates (m k : ℕ) :
    Coordinates (m+k) ≃ᵐ Coordinates m × Coordinates k :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin (m+k) => Spatial.EuclideanSpace3)
    (finSumFinEquiv : Fin m ⊕ Fin k ≃ Fin (m+k))).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin k => Spatial.EuclideanSpace3))

theorem configurationBlockCoordinates_apply (m k : ℕ) (Y : Coordinates (m+k)) :
    configurationBlockCoordinates m k Y =
      (fun i => Y (Fin.castAdd k i),fun j => Y (Fin.natAdd m j)) := rfl

theorem configurationBlockCoordinates_preserving (m k : ℕ) :
    MeasurePreserving (configurationBlockCoordinates m k) (sectorMeasure (m+k))
      ((sectorMeasure m).prod (sectorMeasure k)) :=
  (measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin k => (volume : Measure Spatial.EuclideanSpace3))).comp
    ((measurePreserving_piCongrLeft (fun _ : Fin (m+k) => (volume : Measure Spatial.EuclideanSpace3))
      (finSumFinEquiv : Fin m ⊕ Fin k ≃ Fin (m+k))).symm _)

theorem configurationBlockCoordinates_symm_first (m k : ℕ) (p : Coordinates m × Coordinates k)
    (i : Fin m) : (configurationBlockCoordinates m k).symm p (Fin.castAdd k i) = p.1 i :=
  congrArg (fun q : Coordinates m × Coordinates k => q.1 i)
    ((configurationBlockCoordinates m k).apply_symm_apply p)

theorem configurationBlockCoordinates_symm_last (m k : ℕ) (p : Coordinates m × Coordinates k)
    (i : Fin k) : (configurationBlockCoordinates m k).symm p (Fin.natAdd m i) = p.2 i :=
  congrArg (fun q : Coordinates m × Coordinates k => q.2 i)
    ((configurationBlockCoordinates m k).apply_symm_apply p)

/-- Original scalar configuration L², pulled back to the literal block product. -/
def configurationBlockPullback (m k : ℕ) : AmbientSector (m+k) ≃ₗᵢ[ℂ]
    Lp ℂ 2 ((sectorMeasure m).prod (sectorMeasure k)) :=
  pullbackUnitary (configurationBlockCoordinates m k).symm
    ((configurationBlockCoordinates_preserving m k).symm _)

theorem configurationBlockPullback_ae (m k : ℕ) (u : AmbientSector (m+k)) :
    configurationBlockPullback m k u =ᵐ[(sectorMeasure m).prod (sectorMeasure k)]
      (fun p => u ((configurationBlockCoordinates m k).symm p)) :=
  pullbackUnitary_ae _ _ _

/-- The actual Bochner residual-coordinate family of extracted configuration
vectors. Its inverse is the existing product unitary and literal block pullback. -/
def configurationBlockUnitary (m k : ℕ) : AmbientSector (m+k) ≃ₗᵢ[ℂ]
    Lp (AmbientSector k) 2 (sectorMeasure m) :=
  (configurationBlockPullback m k).trans (productUnitary (sectorMeasure m) (sectorMeasure k)).symm

theorem product_configurationBlockUnitary (m k : ℕ) (u : AmbientSector (m+k)) :
    productUnitary (sectorMeasure m) (sectorMeasure k) (configurationBlockUnitary m k u) =
      configurationBlockPullback m k u :=
  (productUnitary (sectorMeasure m) (sectorMeasure k)).apply_symm_apply _

/-- Original raw tensors split into the original residual/extracted tensors. -/
theorem configurationBlockPullback_rawTensor (m k : ℕ) (f : Fin (m+k) → OneBoson) :
    configurationBlockPullback m k (rawTensor (m+k) f) =
      productFunction (sectorMeasure m) (sectorMeasure k)
        (rawTensor m (fun i => f (Fin.castAdd k i)))
        (rawTensor k (fun j => f (Fin.natAdd m j))) := by
  apply Lp.ext
  have hq := ((configurationBlockCoordinates_preserving m k).symm _).quasiMeasurePreserving.ae
    (rawTensor_ae (m+k) f)
  have hf := (Measure.quasiMeasurePreserving_fst (μ := sectorMeasure m) (ν := sectorMeasure k)).ae
    (rawTensor_ae m (fun i => f (Fin.castAdd k i)))
  have hg := (Measure.quasiMeasurePreserving_snd (μ := sectorMeasure m) (ν := sectorMeasure k)).ae
    (rawTensor_ae k (fun j => f (Fin.natAdd m j)))
  filter_upwards [configurationBlockPullback_ae m k (rawTensor (m+k) f),hq,hf,hg,
    productFunction_ae (sectorMeasure m) (sectorMeasure k)
      (rawTensor m (fun i => f (Fin.castAdd k i)))
      (rawTensor k (fun j => f (Fin.natAdd m j)))] with p hp hq hf hg ht
  rw [hp,hq,ht,hf,hg]
  unfold rawTensorRep
  rw [Fin.prod_univ_add]
  simp only [configurationBlockCoordinates_symm_first,configurationBlockCoordinates_symm_last,smul_eq_mul]

theorem configurationBlockUnitary_rawTensor (m k : ℕ) (f : Fin (m+k) → OneBoson) :
    configurationBlockUnitary m k (rawTensor (m+k) f) =
      tensorEmbedding (sectorMeasure m) (rawTensor m (fun i => f (Fin.castAdd k i)))
        (rawTensor k (fun j => f (Fin.natAdd m j))) := by
  apply (productUnitary (sectorMeasure m) (sectorMeasure k)).injective
  rw [product_configurationBlockUnitary,configurationBlockPullback_rawTensor,productUnitary_tensor]

/-- Literal extracted-kernel multiplication is the original L² amplification
of M_F under this exact block factorization, retaining F's pointwise values. -/
theorem configurationBlockUnitary_kernelMultiplier {k : ℕ}
    (m : ℕ) (F : Coordinates k → ℝ) (hF : Measurable F)
    (A : ℝ) (hbound : ∀ x, |F x| ≤ A) (u : AmbientSector (m+k)) :
    configurationBlockUnitary m k (extractedKernelMultiplier F hF A hbound m u) =
      amplify (sectorMeasure m) (Spatial.Analysis.densityKernelMultiplier F hF hbound)
        (configurationBlockUnitary m k u) := by
  let a := fun z : Coordinates k => (F z:ℂ)
  have ha : Measurable a := Complex.continuous_ofReal.measurable.comp hF
  have hb : ∀ᵐ z ∂sectorMeasure k, ‖a z‖ ≤ A :=
    Eventually.of_forall (fun z => by simpa only [a,Complex.norm_real,Real.norm_eq_abs] using hbound z)
  apply (productUnitary (sectorMeasure m) (sectorMeasure k)).injective
  rw [product_configurationBlockUnitary]
  change configurationBlockPullback m k (extractedKernelMultiplier F hF A hbound m u) =
    productUnitary (sectorMeasure m) (sectorMeasure k)
      (amplify (sectorMeasure m) (Spatial.Analysis.boundedMultiplier a ha hb) (configurationBlockUnitary m k u))
  rw [tailAnnihilation_product_multiplier,product_configurationBlockUnitary]
  apply Lp.ext
  have hu := ((configurationBlockCoordinates_preserving m k).symm _).quasiMeasurePreserving.ae
    (extractedKernelMultiplier_ae F hF A hbound m u)
  have hm := Spatial.Analysis.boundedMultiplier_ae (fun p : Coordinates m × Coordinates k => a p.2)
    (ha.comp measurable_snd) ((Measure.quasiMeasurePreserving_snd (μ := sectorMeasure m) (ν := sectorMeasure k)).ae hb)
    (configurationBlockPullback m k u)
  filter_upwards [configurationBlockPullback_ae m k (extractedKernelMultiplier F hF A hbound m u),hu,
    configurationBlockPullback_ae m k u,hm] with p hM hu hU hP
  have hc : (fun j => (configurationBlockCoordinates m k).symm p (Fin.natAdd m j)) = p.2 :=
    funext (configurationBlockCoordinates_symm_last m k p)
  rw [hc] at hu
  change a p.2 • configurationBlockPullback m k u p =
    tailAnnihilationProductMultiplier (sectorMeasure m) (sectorMeasure k) a ha hb (configurationBlockPullback m k u) p at hP
  rw [hM,←hu,←hU,hP]

end Spatial.Bosons

end
end

section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Analysis
open Spatial.Bosons

def densityKernelProduct {k l : ℕ} (F : Coordinates k → ℝ) (G : Coordinates l → ℝ)
    (Z : Coordinates (k+l)) : ℝ :=
  F (fun i => Z (Fin.castAdd l i))*G (fun j => Z (Fin.natAdd k j))

theorem densityKernelProduct_measurable {k l : ℕ} (F : Coordinates k → ℝ) (G : Coordinates l → ℝ)
    (hF : Measurable F) (hG : Measurable G) : Measurable (densityKernelProduct F G) :=
  (hF.comp (Measurable.of_eval (fun i => measurable_pi_apply (Fin.castAdd l i)))).mul
    (hG.comp (Measurable.of_eval (fun j => measurable_pi_apply (Fin.natAdd k j))))

theorem densityKernelProduct_continuous {k l : ℕ} (F : Coordinates k → ℝ) (G : Coordinates l → ℝ)
    (hF : Continuous F) (hG : Continuous G) : Continuous (densityKernelProduct F G) :=
  (hF.comp (continuous_pi (fun i => continuous_apply (Fin.castAdd l i)))).mul
    (hG.comp (continuous_pi (fun j => continuous_apply (Fin.natAdd k j))))

theorem densityKernelProduct_translation_invariant {k l : ℕ} (F : Coordinates k → ℝ) (G : Coordinates l → ℝ)
    (hF : ∀ (Y : Coordinates k) (q : Spatial.EuclideanSpace3), F (fun i => Y i+q) = F Y)
    (hG : ∀ (Y : Coordinates l) (q : Spatial.EuclideanSpace3), G (fun i => Y i+q) = G Y)
    (Z : Coordinates (k+l)) (q : Spatial.EuclideanSpace3) :
    densityKernelProduct F G (fun i => Z i+q) = densityKernelProduct F G Z := by
  change F (fun i => Z (Fin.castAdd l i)+q)*G (fun j => Z (Fin.natAdd k j)+q) =
    F (fun i => Z (Fin.castAdd l i))*G (fun j => Z (Fin.natAdd k j))
  rw [hF (fun i => Z (Fin.castAdd l i)) q,hG (fun j => Z (Fin.natAdd k j)) q]

theorem densityKernelProduct_unit_bounds {k l : ℕ} (F : Coordinates k → ℝ) (G : Coordinates l → ℝ)
    (hF : ∀ Y, 0 ≤ F Y ∧ F Y ≤ 1) (hG : ∀ Y, 0 ≤ G Y ∧ G Y ≤ 1)
    (Z : Coordinates (k+l)) : 0 ≤ densityKernelProduct F G Z ∧ densityKernelProduct F G Z ≤ 1 := by
  have hf := hF (fun i => Z (Fin.castAdd l i))
  have hg := hG (fun j => Z (Fin.natAdd k j))
  refine ⟨mul_nonneg hf.1 hg.1,?_⟩
  change F (fun i => Z (Fin.castAdd l i))*G (fun j => Z (Fin.natAdd k j)) ≤ 1
  simpa only [one_mul] using mul_le_mul hf.2 hg.2 hg.1 zero_le_one

theorem configurationBlockCoordinates_preserving_measure (k l : ℕ)
    (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν] :
    MeasurePreserving (configurationBlockCoordinates k l) (Measure.pi (fun _ : Fin (k+l) => ν))
      ((Measure.pi (fun _ : Fin k => ν)).prod (Measure.pi (fun _ : Fin l => ν))) :=
  (measurePreserving_sumPiEquivProdPi (fun _ : Fin k ⊕ Fin l => ν)).comp
    ((measurePreserving_piCongrLeft (fun _ : Fin (k+l) => ν)
      (finSumFinEquiv : Fin k ⊕ Fin l ≃ Fin (k+l))).symm _)

/-- Exact scalar product of polynomial moments on the original block
coordinates, including all diagonal values and every repeated empirical index. -/
theorem densityPolynomialObservable_block_product {k l : ℕ} (F : Coordinates k → ℝ) (G : Coordinates l → ℝ)
    (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν] :
    densityPolynomialObservable (densityKernelProduct F G) ν =
      densityPolynomialObservable F ν*densityPolynomialObservable G ν := by
  exact ((configurationBlockCoordinates_preserving_measure k l ν).integral_comp'
    (fun p : Coordinates k × Coordinates l => F p.1*G p.2)).trans (integral_prod_mul F G)

theorem densityPolynomialObservable_square {k : ℕ} (F : Coordinates k → ℝ)
    (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν] :
    densityPolynomialObservable (densityKernelProduct F F) ν = (densityPolynomialObservable F ν)^2 := by
  rw [densityPolynomialObservable_block_product]
  ring

end Spatial.Analysis

end
end
