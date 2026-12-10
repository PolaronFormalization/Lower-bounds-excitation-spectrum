module

public import StrongCoupling.Analysis.Riesz.Transform
public import StrongCoupling.Analysis.Riesz.Approximation

/-!
# Agreement of the physical Fourier transforms on L¹ ∩ L²

A single sequence of compact tests approximates the input in both norms.
The integral transforms converge at every momentum by the L¹ bound.
The unitary images have a subsequence converging almost everywhere by
the L² isometry. Uniqueness of the limit identifies the representatives.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2 MeasureTheory Filter StrongCoupling.Analysis.Sobolev
open scoped ENNReal Topology

namespace StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma integral_sub_le (φ : Test) (f : ℝ³ → ℂ) (hf : MemLp f 1 volume) (p : ℝ³) :
    ‖fourierIntegral φ.val p - fourierIntegral f p‖ ≤
      dilationAmplitude ℝ³ (2 * Real.pi) * ‖Test.toLp 1 φ - hf.toLp f‖ := by
  have hi := memLp_one_iff_integrable.mp hf
  have he : fourierIntegral (fun x => φ.val x - f x) p =
      fourierIntegral φ.val p - fourierIntegral f p := by
    simp only [fourierIntegral, smul_sub, integral_sub
      (fourierPhase_smul_integrable _ φ.val.integrable p)
      (fourierPhase_smul_integrable _ hi p)]
  rw [← he, L1.norm_eq_integral_norm]
  refine (fourierIntegral_norm_bound _ (φ.val.integrable.sub hi) p).trans_eq ?_
  congr 1
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (Test.toLp 1 φ) (hf.toLp f),
      Test.toLp_ae 1 φ, hf.coeFn_toLp] with x hs hφ hx
  simp only [hs, Pi.sub_apply, hφ, hx]

theorem fourierIntegral_compat (f : ℝ³ → ℂ) (hf : Integrable f volume)
    (h₂ : MemLp f 2 volume) :
    fourierIntegral f =ᵐ[volume] physicalFourier ℝ³ ℂ (h₂.toLp f) := by
  let p : Bool → ℝ≥0∞ := fun b => if b then 1 else 2
  have : ∀ b, Fact (1 ≤ p b) := by intro b; cases b <;> dsimp [p] <;> infer_instance
  have hp : ∀ b, p b ≠ ⊤ := by intro b; cases b <;> simp [p]
  have h : ∀ b, MemLp f (p b) volume := by
    rintro (_ | _)
    · exact h₂
    · exact memLp_one_iff_integrable.mpr hf
  obtain ⟨φ, hφ⟩ := exists_simultaneous_compactSchwartzTest_approximation p hp f h
  have h₁ : Tendsto (fun n => Test.toLp 1 (φ n)) atTop
      (𝓝 ((h true).toLp f)) := hφ true
  have hL : Tendsto (fun n => physicalFourier ℝ³ ℂ (Test.toLp 2 (φ n))) atTop
      (𝓝 (physicalFourier ℝ³ ℂ (h₂.toLp f))) :=
    ((physicalFourier ℝ³ ℂ).continuous.tendsto _).comp (hφ false)
  obtain ⟨σ, hσ, hlim⟩ := exists_strictMono_tendsto_ae_of_tendsto_L2 hL
  filter_upwards [hlim, ae_all_iff.mpr (fun n => physicalFourier_schwartz_ae (φ n).val)]
    with k hk he
  refine tendsto_nhds_unique ?_ hk
  have hn := (tendsto_iff_norm_sub_tendsto_zero.mp h₁).const_mul
    (dilationAmplitude ℝ³ (2 * Real.pi))
  rw [mul_zero] at hn
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun n => norm_nonneg _) ?_ (hn.comp hσ.tendsto_atTop)
  intro n
  exact (congrArg (fun z : ℂ => ‖z - fourierIntegral f k‖) (he (σ n))).le.trans
    (integral_sub_le (φ (σ n)) f (h true) k)

lemma fourierIntegral_memLp (f : ℝ³ → ℂ) (hf : Integrable f volume)
    (h₂ : MemLp f 2 (volume : Measure ℝ³)) :
    MemLp (fourierIntegral f) 2 (volume : Measure ℝ³) :=
  (Lp.memLp ((physicalFourier ℝ³ ℂ) (h₂.toLp f))).ae_eq (fourierIntegral_compat f hf h₂).symm

lemma fourierIntegral_toLp (f : ℝ³ → ℂ) (hf : Integrable f volume)
    (h₂ : MemLp f 2 (volume : Measure ℝ³)) :
    (fourierIntegral_memLp f hf h₂).toLp (fourierIntegral f) =
      (physicalFourier ℝ³ ℂ) (h₂.toLp f) :=
  Lp.ext ((MemLp.coeFn_toLp _).trans (fourierIntegral_compat f hf h₂))

lemma fourierIntegral_norm_eq (f : ℝ³ → ℂ) (hf : Integrable f volume)
    (h₂ : MemLp f 2 (volume : Measure ℝ³)) :
    ‖(fourierIntegral_memLp f hf h₂).toLp (fourierIntegral f)‖ = ‖h₂.toLp f‖ := by
  rw [fourierIntegral_toLp f hf h₂,LinearIsometryEquiv.norm_map]

end StrongCoupling.Analysis.Riesz
