module

public import MathPhys.Analysis.Fourier.Map
public import MathPhys.Analysis.Measure.MultiplierContinuity

/-!
# Fourier modulation and translation

Multiplication by `exp(-i k · x)` translates the physical Fourier
transform from `p` to `p+k`. The identity is proved first on Schwartz
functions and then on all of L² by density. The normalization is the
physical convention fixed in `Physical`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace

namespace MathPhys.L2

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Multiplication by the negative physical plane wave. -/
def modulation (k : V) : Lp H 2 (volume : Measure V) →L[ℂ] Lp H 2 (volume : Measure V) :=
  boundedMultiplier (fourierPhase k) (fourierPhase_continuous k).measurable
    (Eventually.of_forall (fun x => (fourierPhase_norm k x).le))

theorem modulation_ae (k : V) (u : Lp H 2 (volume : Measure V)) :
    modulation k u =ᵐ[volume] fun x => fourierPhase k x • u x :=
  (boundedMultiplier_ae _ _ _ u).symm

/-- Translation by `y`, acting as `u(x-y)`. -/
def translation (y : V) : Lp H 2 (volume : Measure V) →ₗᵢ[ℂ] Lp H 2 (volume : Measure V) :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x : V => x - y) (measurePreserving_sub_right volume y)

theorem translation_ae (y : V) (u : Lp H 2 (volume : Measure V)) :
    translation y u =ᵐ[volume] fun x => u (x - y) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_sub_right volume y)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem fourierPhase_temperate (k : V) : (fourierPhase k).HasTemperateGrowth := by
  have he : fourierPhase k = fun x => Complex.exp ((↑(-⟪x, k⟫_ℝ) : ℂ) * Complex.I) := by
    ext x
    simp only [fourierPhase, Complex.ofReal_neg]
  rw [he]
  exact Complex.hasTemperateGrowth_exp_mul_I.comp (by fun_prop)

/-- Modulation preserves the Schwartz space. -/
def schwartzModulation (k : V) : SchwartzMap V H →L[ℂ] SchwartzMap V H :=
  SchwartzMap.smulLeftCLM H (fourierPhase k)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem schwartzModulation_apply (k : V) (f : SchwartzMap V H) (x : V) :
    schwartzModulation k f x = fourierPhase k x • f x :=
  SchwartzMap.smulLeftCLM_apply_apply (fourierPhase_temperate k) f x

theorem modulation_schwartz (k : V) (f : SchwartzMap V H) :
    modulation k (f.toLp 2 (volume : Measure V)) = (schwartzModulation k f).toLp 2 volume := by
  apply Lp.ext
  filter_upwards [modulation_ae k (f.toLp 2 volume), f.coeFn_toLp 2 (volume : Measure V),
    (schwartzModulation k f).coeFn_toLp 2 (volume : Measure V)] with x hm hf hs
  rw [hm, hf, hs, schwartzModulation_apply]

theorem fourierIntegral_modulation (k : V) (f : V → H) (p : V) :
    fourierIntegral (fun x => fourierPhase k x • f x) p = fourierIntegral f (p + k) := by
  unfold fourierIntegral
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => by
    simp only [fourierPhase, inner_add_right, Complex.ofReal_add, neg_add,
      add_mul, Complex.exp_add, mul_smul])

variable [CompleteSpace H]

/-- Physical Fourier modulation, valid on the complete L² space. -/
theorem physicalFourier_modulation (k : V) (u : Lp H 2 (volume : Measure V)) :
    physicalFourier V H (modulation k u) = translation (-k) (physicalFourier V H u) := by
  have hd := SchwartzMap.denseRange_toLpCLM (E := V) (F := H) (p := 2)
    (μ := (volume : Measure V)) (by norm_num)
  refine hd.induction_on u (isClosed_eq
    ((physicalFourier V H).continuous.comp (modulation k).continuous)
    ((translation (-k)).continuous.comp (physicalFourier V H).continuous)) ?_
  intro f
  change physicalFourier V H (modulation k (f.toLp 2 volume)) =
    translation (-k) (physicalFourier V H (f.toLp 2 volume))
  rw [modulation_schwartz]
  apply Lp.ext
  filter_upwards [physicalFourier_schwartz_ae (schwartzModulation k f),
    translation_ae (-k) (physicalFourier V H (f.toLp 2 volume)),
    (measurePreserving_sub_right (volume : Measure V) (-k)).quasiMeasurePreserving.ae
      (physicalFourier_schwartz_ae f)] with p hm ht hf
  rw [hm, ht, hf, sub_neg_eq_add]
  have he : (schwartzModulation k f : V → H) = fun x => fourierPhase k x • f x :=
    funext (schwartzModulation_apply k f)
  rw [he, fourierIntegral_modulation]

theorem physicalFourier_modulation_ae (k : V) (u : Lp H 2 (volume : Measure V)) :
    physicalFourier V H (modulation k u) =ᵐ[volume] fun p => physicalFourier V H u (p + k) := by
  rw [physicalFourier_modulation]
  simpa only [sub_neg_eq_add] using translation_ae (-k) (physicalFourier V H u)

end MathPhys.L2
