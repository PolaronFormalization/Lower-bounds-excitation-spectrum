module

public import MathPhys.Analysis.Fourier.Physical

/-!
# Fourier transform and bounded maps of the value space

The physical Fourier transform commutes with every fixed bounded complex
linear map of its Hilbert-valued coefficients. The proof first commutes
that map with the Bochner integral on Schwartz functions and then uses
L² density. The inverse Fourier transform satisfies the same identity.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace MathPhys.L2

variable {V E F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem fourierPhase_continuous (p : V) : Continuous (fourierPhase p) := by
  unfold fourierPhase
  fun_prop

omit [CompleteSpace E] in
theorem fourierPhase_smul_integrable (f : V → E) (hf : Integrable f volume) (p : V) :
    Integrable (fun x => fourierPhase p x • f x) volume := by
  apply hf.norm.mono' ((fourierPhase_continuous p).aestronglyMeasurable.smul hf.1)
  exact Eventually.of_forall (fun x => by
    change ‖fourierPhase p x • f x‖ ≤ ‖f x‖
    rw [norm_smul, fourierPhase_norm, one_mul])

/-- Bounded maps commute with the physical Fourier integral of an integrable function. -/
theorem fourierIntegral_map (T : E →L[ℂ] F) (f : V → E) (hf : Integrable f volume) (p : V) :
    fourierIntegral (fun x => T (f x)) p = T (fourierIntegral f p) := by
  unfold fourierIntegral
  rw [map_smul, ← T.integral_comp_comm (fourierPhase_smul_integrable f hf p)]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => (T.map_smul _ _).symm)

omit [CompleteSpace E] [CompleteSpace F] in
theorem schwartz_map_toLp (T : E →L[ℂ] F) (f : SchwartzMap V E) :
    (f.postcompCLM T).toLp 2 (volume : Measure V) = T.compLp (f.toLp 2 volume) := by
  apply Lp.ext
  filter_upwards [(f.postcompCLM T).coeFn_toLp 2 (volume : Measure V),
    T.coeFn_compLp (f.toLp 2 (volume : Measure V)), f.coeFn_toLp 2 (volume : Measure V)]
    with x hx hy hf
  rw [hx, hy, hf]
  rfl

/-- Fourier transform commutes with a fixed bounded map of the Hilbert-valued coefficients. -/
theorem physicalFourier_map (T : E →L[ℂ] F) (u : Lp E 2 (volume : Measure V)) :
    physicalFourier V F (T.compLp u) = T.compLp (physicalFourier V E u) := by
  have hd := SchwartzMap.denseRange_toLpCLM (E := V) (F := E) (p := 2)
    (μ := (volume : Measure V)) (by norm_num)
  refine hd.induction_on u (isClosed_eq
    ((physicalFourier V F).continuous.comp (T.compLpL 2 volume).continuous)
    ((T.compLpL 2 volume).continuous.comp (physicalFourier V E).continuous)) ?_
  intro f
  change physicalFourier V F (T.compLp (f.toLp 2 volume)) =
    T.compLp (physicalFourier V E (f.toLp 2 volume))
  rw [← schwartz_map_toLp]
  apply Lp.ext
  filter_upwards [physicalFourier_schwartz_ae (f.postcompCLM T),
    T.coeFn_compLp (physicalFourier V E (f.toLp 2 volume)), physicalFourier_schwartz_ae f]
    with p hf ht hi
  rw [hf, ht, hi]
  exact fourierIntegral_map T (f : V → E) f.integrable p

/-- The inverse physical Fourier transform satisfies the same naturality identity. -/
theorem physicalFourier_symm_map (T : E →L[ℂ] F) (u : Lp E 2 (volume : Measure V)) :
    (physicalFourier V F).symm (T.compLp u) =
      T.compLp ((physicalFourier V E).symm u) := by
  apply (physicalFourier V F).injective
  rw [LinearIsometryEquiv.apply_symm_apply, physicalFourier_map,
    LinearIsometryEquiv.apply_symm_apply]

end MathPhys.L2
