import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Spatial.Analysis.FourierIntegralCompatibility
import StrongCoupling.Spatial.Analysis.SmoothTestDensity

/-!
# Physical Fourier Representation
-/

section

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal
namespace Spatial.Analysis

section HilbertValued
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Reflection of the actual `L²` classes; it is only an adapter of the existing
measure-preserving composition isometry. -/
def physicalFourierReflection :
    Lp H 2 (volume : Measure Spatial.EuclideanSpace3) →ₗᵢ[ℂ]
      Lp H 2 (volume : Measure Spatial.EuclideanSpace3) :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x : Spatial.EuclideanSpace3 => -x)
    (Measure.measurePreserving_neg volume)

lemma physicalFourierReflection_ae (u : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)) :
    physicalFourierReflection u =ᵐ[volume] fun x => u (-x) :=
  Lp.coeFn_compMeasurePreserving u (Measure.measurePreserving_neg volume)

/-- The inverse ordinary integral is the reflected forward ordinary integral, with
exactly the same physical normalization constant. -/
lemma physicalFourierInvIntegral_eq_forward_neg (f : Spatial.EuclideanSpace3 → H)
    (x : Spatial.EuclideanSpace3) :
    physicalFourierInvIntegral f x = physicalFourierIntegral f (-x) := rfl

/-- The corresponding equality of unitary operators, established on Schwartz maps
and extended by their existing `L²` density. -/
lemma physicalFourier_inverse_eq_reflection
    (u : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)) :
    physicalFourierUnitary.symm u = physicalFourierReflection (physicalFourierUnitary u) := by
  have hd := SchwartzMap.denseRange_toLpCLM (E := Spatial.EuclideanSpace3) (F := H) (p := 2)
    (μ := (volume : Measure Spatial.EuclideanSpace3)) (by norm_num)
  refine hd.induction_on u (isClosed_eq physicalFourierUnitary.symm.continuous
    (physicalFourierReflection.continuous.comp physicalFourierUnitary.continuous)) ?_
  intro f
  apply Lp.ext
  have hforward := (Measure.measurePreserving_neg (volume : Measure Spatial.EuclideanSpace3)).quasiMeasurePreserving.ae (physicalFourier_schwartz_ae f)
  filter_upwards [physicalFourierInv_schwartz_ae f,
    physicalFourierReflection_ae (physicalFourierUnitary (f.toLp 2)), hforward]
    with x hin href hf
  exact hin.trans (hf.symm.trans href.symm)

lemma physicalFourierInvIntegral_continuous (f : Spatial.EuclideanSpace3 → H)
    (hf : Integrable f volume) : Continuous (physicalFourierInvIntegral f) :=
  (physicalFourierIntegral_continuous f hf).comp continuous_neg

lemma physicalFourierInvIntegral_norm_bound (f : Spatial.EuclideanSpace3 → H)
    (hf : Integrable f volume) (x : Spatial.EuclideanSpace3) :
    ‖physicalFourierInvIntegral f x‖ ≤
      dilationAmplitude (2 * Real.pi) * ∫ k, ‖f k‖ ∂volume :=
  physicalFourierIntegral_norm_bound f hf (-x)

lemma physicalFourierIntegral_bounded (f : Spatial.EuclideanSpace3 → H)
    (hf : Integrable f volume) : Bornology.IsBounded (range (physicalFourierIntegral f)) := by
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨dilationAmplitude (2 * Real.pi) * ∫ x, ‖f x‖ ∂volume, ?_⟩
  rintro z ⟨x, rfl⟩
  exact physicalFourierIntegral_norm_bound f hf x

lemma physicalFourierInvIntegral_bounded (f : Spatial.EuclideanSpace3 → H)
    (hf : Integrable f volume) : Bornology.IsBounded (range (physicalFourierInvIntegral f)) := by
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨dilationAmplitude (2 * Real.pi) * ∫ x, ‖f x‖ ∂volume, ?_⟩
  rintro z ⟨x, rfl⟩
  exact physicalFourierInvIntegral_norm_bound f hf x

/-- The inverse physical unitary has the ordinary positive-phase representative on `L¹ ∩ L²`. -/
lemma physicalFourierInvIntegral_compat (f : Spatial.EuclideanSpace3 → H)
    (hf : Integrable f volume) (h₂ : MemLp f 2 (volume : Measure Spatial.EuclideanSpace3)) :
    physicalFourierInvIntegral f =ᵐ[volume] physicalFourierUnitary.symm (h₂.toLp f) := by
  rw [physicalFourier_inverse_eq_reflection]
  have hneg :=
    (Measure.measurePreserving_neg (volume : Measure Spatial.EuclideanSpace3)).quasiMeasurePreserving.ae
      (physicalFourierIntegral_compat f hf h₂)
  filter_upwards [hneg, physicalFourierReflection_ae (physicalFourierUnitary (h₂.toLp f))]
    with x hforward hreflect
  change physicalFourierIntegral f (-x) = _
  exact hforward.trans hreflect.symm

lemma physicalFourierInvIntegral_memLp (f : Spatial.EuclideanSpace3 → H)
    (hf : Integrable f volume) (h₂ : MemLp f 2 (volume : Measure Spatial.EuclideanSpace3)) :
    MemLp (physicalFourierInvIntegral f) 2 (volume : Measure Spatial.EuclideanSpace3) :=
  (Lp.memLp (physicalFourierUnitary.symm (h₂.toLp f))).ae_eq
    (physicalFourierInvIntegral_compat f hf h₂).symm

lemma physicalFourierInvIntegral_toLp (f : Spatial.EuclideanSpace3 → H)
    (hf : Integrable f volume) (h₂ : MemLp f 2 (volume : Measure Spatial.EuclideanSpace3)) :
    (physicalFourierInvIntegral_memLp f hf h₂).toLp (physicalFourierInvIntegral f) =
      physicalFourierUnitary.symm (h₂.toLp f) :=
  Lp.ext ((physicalFourierInvIntegral_memLp f hf h₂).coeFn_toLp.trans
    (physicalFourierInvIntegral_compat f hf h₂))

lemma physicalFourierInvIntegral_norm_eq (f : Spatial.EuclideanSpace3 → H)
    (hf : Integrable f volume) (h₂ : MemLp f 2 (volume : Measure Spatial.EuclideanSpace3)) :
    ‖(physicalFourierInvIntegral_memLp f hf h₂).toLp (physicalFourierInvIntegral f)‖ =
      ‖h₂.toLp f‖ := by
  rw [physicalFourierInvIntegral_toLp f hf h₂, LinearIsometryEquiv.norm_map]

end HilbertValued

/-- The canonical compact test core uses the already constructed Schwartz forward map. -/
lemma physicalFourier_compactTest (φ : StrongCoupling.Analysis.Sobolev.Test) :
    physicalFourierUnitary (StrongCoupling.Analysis.Sobolev.Test.toLp 2 φ) =
      (schwartzPhysicalFourier φ.val).toLp 2 volume :=
  physicalFourier_schwartz φ.val

lemma physicalFourierInv_compactTest (φ : StrongCoupling.Analysis.Sobolev.Test) :
    physicalFourierUnitary.symm (StrongCoupling.Analysis.Sobolev.Test.toLp 2 φ) =
      (schwartzPhysicalFourierInv φ.val).toLp 2 volume :=
  physicalFourierInv_schwartz φ.val

/-- Agreement on the canonical core determines a continuous extension uniquely. -/
lemma physicalFourier_continuous_extension_unique (T : Spatial.OnePhonon → Spatial.OnePhonon)
    (hT : Continuous T)
    (hcore : ∀ φ : StrongCoupling.Analysis.Sobolev.Test,
      T (StrongCoupling.Analysis.Sobolev.Test.toLp 2 φ) = (schwartzPhysicalFourier φ.val).toLp 2 volume) :
    T = physicalFourierUnitary := by
  apply Continuous.ext_on (StrongCoupling.Analysis.Sobolev.Test.denseRange_toLp 2 (by norm_num))
    hT physicalFourierUnitary.continuous
  rintro u ⟨φ, rfl⟩
  exact (hcore φ).trans (physicalFourier_compactTest φ).symm

lemma physicalFourierInv_continuous_extension_unique (T : Spatial.OnePhonon → Spatial.OnePhonon)
    (hT : Continuous T)
    (hcore : ∀ φ : StrongCoupling.Analysis.Sobolev.Test,
      T (StrongCoupling.Analysis.Sobolev.Test.toLp 2 φ) = (schwartzPhysicalFourierInv φ.val).toLp 2 volume) :
    T = physicalFourierUnitary.symm := by
  apply Continuous.ext_on (StrongCoupling.Analysis.Sobolev.Test.denseRange_toLp 2 (by norm_num))
    hT physicalFourierUnitary.symm.continuous
  rintro u ⟨φ, rfl⟩
  exact (hcore φ).trans (physicalFourierInv_compactTest φ).symm

end Spatial.Analysis

end
end
