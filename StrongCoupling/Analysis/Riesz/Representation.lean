module

public import StrongCoupling.Analysis.Riesz.Compatibility
public import StrongCoupling.Analysis.FourierDilation
public import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Inverse physical Fourier transform

The physically normalized inverse is the reflected forward transform.
The identity on Schwartz functions extends to L² by density and identifies
the continuous integral representative for every L¹ ∩ L² input.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2 MeasureTheory Filter Set StrongCoupling.Analysis.Sobolev
open scoped FourierTransform

namespace StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 ℝ³ ℂ volume

/-- Apply the same dilation as in the forward transform to the inverse transform. -/
def schwartzFourierInv (f : SchwartzMap ℝ³ ℂ) : SchwartzMap ℝ³ ℂ :=
  schwartzDilation (2 * Real.pi) fourierScale_pos (𝓕⁻ f)

lemma physicalFourierInv_schwartz (f : SchwartzMap ℝ³ ℂ) :
    (physicalFourier ℝ³ ℂ).symm (f.toLp 2 volume) = (schwartzFourierInv f).toLp 2 volume := by
  apply (physicalFourier ℝ³ ℂ).injective
  rw [LinearIsometryEquiv.apply_symm_apply, schwartzFourierInv, ← dilation_schwartz,
    physicalFourier_dilation, physicalFourier_schwartz, schwartzFourier,
    FourierTransform.fourier_fourierInv_eq, ← dilation_schwartz]
  apply (dilation (2 * Real.pi) fourierScale_pos).injective
  exact (dilationMap_inverse _ fourierScale_pos _).symm

lemma schwartzFourierInv_apply (f : SchwartzMap ℝ³ ℂ) (x : ℝ³) :
    schwartzFourierInv f x = inverseFourierIntegral f x := by
  rw [schwartzFourierInv, schwartzDilation_apply, inverseFourierIntegral,
    fourierIntegral_eq_scaled_fourier, smul_neg]
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg]

lemma physicalFourierInv_schwartz_ae (f : SchwartzMap ℝ³ ℂ) :
    (physicalFourier ℝ³ ℂ).symm (f.toLp 2 volume) =ᵐ[volume] inverseFourierIntegral f := by
  rw [physicalFourierInv_schwartz]
  filter_upwards [(schwartzFourierInv f).coeFn_toLp 2 volume] with x hx
  exact hx.trans (schwartzFourierInv_apply f x)

/-- Reflection of L² classes by the measure-preserving map x ↦ −x. -/
def physicalFourierReflection :
    L²₃ →ₗᵢ[ℂ]
      L²₃ :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ³ => -x)
    (Measure.measurePreserving_neg volume)

lemma physicalFourierReflection_ae (u : L²₃) :
    physicalFourierReflection u =ᵐ[volume] fun x => u (-x) :=
  Lp.coeFn_compMeasurePreserving u (Measure.measurePreserving_neg volume)

/-- The inverse ordinary integral is the reflected forward ordinary integral, with
exactly the same physical normalization constant. -/
lemma inverseFourierIntegral_eq_forward_neg (f : ℝ³ → ℂ)
    (x : ℝ³) :
    inverseFourierIntegral f x = fourierIntegral f (-x) := rfl

/-- The corresponding equality of unitary operators, established on Schwartz maps
and extended by their existing `L²` density. -/
lemma physicalFourier_inverse_eq_reflection
    (u : L²₃) :
    (physicalFourier ℝ³ ℂ).symm u = physicalFourierReflection ((physicalFourier ℝ³ ℂ) u) := by
  have hd := SchwartzMap.denseRange_toLpCLM (E := ℝ³) (F := ℂ) (p := 2)
    (μ := (volume : Measure ℝ³)) (by norm_num)
  refine hd.induction_on u (isClosed_eq (physicalFourier ℝ³ ℂ).symm.continuous
    (physicalFourierReflection.continuous.comp (physicalFourier ℝ³ ℂ).continuous)) ?_
  intro f
  apply Lp.ext
  have hforward := (Measure.measurePreserving_neg (volume : Measure ℝ³)).quasiMeasurePreserving.ae (physicalFourier_schwartz_ae f)
  filter_upwards [physicalFourierInv_schwartz_ae f,
    physicalFourierReflection_ae ((physicalFourier ℝ³ ℂ) (f.toLp 2)), hforward]
    with x hin href hf
  exact hin.trans (hf.symm.trans href.symm)

lemma inverseFourierIntegral_continuous (f : ℝ³ → ℂ)
    (hf : Integrable f volume) : Continuous (inverseFourierIntegral f) :=
  (fourierIntegral_continuous f hf).comp continuous_neg

lemma inverseFourierIntegral_norm_bound (f : ℝ³ → ℂ)
    (hf : Integrable f volume) (x : ℝ³) :
    ‖inverseFourierIntegral f x‖ ≤
      dilationAmplitude ℝ³ (2 * Real.pi) * ∫ k, ‖f k‖ ∂volume :=
  fourierIntegral_norm_bound f hf (-x)

lemma fourierIntegral_bounded (f : ℝ³ → ℂ)
    (hf : Integrable f volume) : Bornology.IsBounded (range (fourierIntegral f)) := by
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨dilationAmplitude ℝ³ (2 * Real.pi) * ∫ x, ‖f x‖ ∂volume, ?_⟩
  rintro z ⟨x, rfl⟩
  exact fourierIntegral_norm_bound f hf x

lemma inverseFourierIntegral_bounded (f : ℝ³ → ℂ)
    (hf : Integrable f volume) : Bornology.IsBounded (range (inverseFourierIntegral f)) := by
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨dilationAmplitude ℝ³ (2 * Real.pi) * ∫ x, ‖f x‖ ∂volume, ?_⟩
  rintro z ⟨x, rfl⟩
  exact inverseFourierIntegral_norm_bound f hf x

/-- The inverse physical unitary has the ordinary positive-phase representative on `L¹ ∩ L²`. -/
lemma inverseFourierIntegral_compat (f : ℝ³ → ℂ)
    (hf : Integrable f volume) (h₂ : MemLp f 2 (volume : Measure ℝ³)) :
    inverseFourierIntegral f =ᵐ[volume] (physicalFourier ℝ³ ℂ).symm (h₂.toLp f) := by
  rw [physicalFourier_inverse_eq_reflection]
  have hneg :=
    (Measure.measurePreserving_neg (volume : Measure ℝ³)).quasiMeasurePreserving.ae
      (fourierIntegral_compat f hf h₂)
  filter_upwards [hneg, physicalFourierReflection_ae ((physicalFourier ℝ³ ℂ) (h₂.toLp f))]
    with x hforward hreflect
  change fourierIntegral f (-x) = _
  exact hforward.trans hreflect.symm

lemma inverseFourierIntegral_memLp (f : ℝ³ → ℂ)
    (hf : Integrable f volume) (h₂ : MemLp f 2 (volume : Measure ℝ³)) :
    MemLp (inverseFourierIntegral f) 2 (volume : Measure ℝ³) :=
  (Lp.memLp ((physicalFourier ℝ³ ℂ).symm (h₂.toLp f))).ae_eq
    (inverseFourierIntegral_compat f hf h₂).symm

lemma inverseFourierIntegral_toLp (f : ℝ³ → ℂ)
    (hf : Integrable f volume) (h₂ : MemLp f 2 (volume : Measure ℝ³)) :
    (inverseFourierIntegral_memLp f hf h₂).toLp (inverseFourierIntegral f) =
      (physicalFourier ℝ³ ℂ).symm (h₂.toLp f) :=
  Lp.ext ((inverseFourierIntegral_memLp f hf h₂).coeFn_toLp.trans
    (inverseFourierIntegral_compat f hf h₂))

lemma inverseFourierIntegral_norm_eq (f : ℝ³ → ℂ)
    (hf : Integrable f volume) (h₂ : MemLp f 2 (volume : Measure ℝ³)) :
    ‖(inverseFourierIntegral_memLp f hf h₂).toLp (inverseFourierIntegral f)‖ =
      ‖h₂.toLp f‖ := by
  rw [inverseFourierIntegral_toLp f hf h₂, LinearIsometryEquiv.norm_map]

/-- The forward unitary agrees with the Schwartz transform on compact tests. -/
lemma physicalFourier_compactTest (φ : Test) :
    (physicalFourier ℝ³ ℂ) (Test.toLp 2 φ) =
      (schwartzFourier φ.val).toLp 2 volume :=
  physicalFourier_schwartz φ.val

lemma physicalFourierInv_compactTest (φ : Test) :
    (physicalFourier ℝ³ ℂ).symm (Test.toLp 2 φ) =
      (schwartzFourierInv φ.val).toLp 2 volume :=
  physicalFourierInv_schwartz φ.val

/-- Agreement on the canonical core determines a continuous extension uniquely. -/
lemma physicalFourier_continuous_extension_unique (T : L²₃ → L²₃)
    (hT : Continuous T)
    (hcore : ∀ φ : Test,
      T (Test.toLp 2 φ) = (schwartzFourier φ.val).toLp 2 volume) :
    T = (physicalFourier ℝ³ ℂ) := by
  apply Continuous.ext_on (Test.denseRange_toLp 2 (by norm_num))
    hT (physicalFourier ℝ³ ℂ).continuous
  rintro u ⟨φ, rfl⟩
  exact (hcore φ).trans (physicalFourier_compactTest φ).symm

lemma physicalFourierInv_continuous_extension_unique (T : L²₃ → L²₃)
    (hT : Continuous T)
    (hcore : ∀ φ : Test,
      T (Test.toLp 2 φ) = (schwartzFourierInv φ.val).toLp 2 volume) :
    T = (physicalFourier ℝ³ ℂ).symm := by
  apply Continuous.ext_on (Test.denseRange_toLp 2 (by norm_num))
    hT (physicalFourier ℝ³ ℂ).symm.continuous
  rintro u ⟨φ, rfl⟩
  exact (hcore φ).trans (physicalFourierInv_compactTest φ).symm

end StrongCoupling.Analysis.Riesz
