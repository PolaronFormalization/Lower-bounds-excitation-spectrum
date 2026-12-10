module

public import StrongCoupling.Classical.Functional
public import StrongCoupling.Classical.Minimizers
public import StrongCoupling.Classical.Minimizers.Centered
public import StrongCoupling.Classical.Reflection
public import StrongCoupling.Classical.Functional.SecondVariation

/-!
# Ground states of the three Pekar problems

A normalized minimizing electron is unique up to phase and translation.
A minimizing field is a translate of the centered field. In a minimizing
pair the translations coincide, while the phase acts only on the electron.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory StrongCoupling.Analysis.Sobolev

namespace StrongCoupling.Pekar

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ volume

/-- A constant phase leaves the minimizing field unchanged. -/
theorem optimalField_phase (θ : ℝ) (u : WeakSpace 1) :
    optimalField (Complex.exp ((θ : ℂ) * Complex.I) • u) = optimalField u :=
  optimalField_eq_of_density_ae
    (electronDensity_unit_smul_ae _ (Complex.norm_exp_ofReal_mul_I θ) u)

theorem fieldEnergy_centeredField : fieldEnergy centeredField = massEnergy 1 :=
  fieldEnergy_optimalField_of_minimizer centeredMinimizer_mass centeredMinimizer_energy

/-- All field minimizers are translates of the same real field. -/
theorem field_minimizer_iff_translate (η : L²₃) :
    fieldEnergy η = massEnergy 1 ↔ ∃ a : ℝ³, η = lpTranslation 2 a centeredField := by
  constructor
  · intro h
    obtain ⟨u, hm, he, rfl⟩ := (fieldEnergy_eq_massEnergy_iff η).mp h
    obtain ⟨θ, a, rfl⟩ := (minimizer_iff_translate_centered u).mp ⟨hm, he⟩
    exact ⟨a, (optimalField_phase _ _).trans (optimalField_translate _ _)⟩
  · rintro ⟨a, rfl⟩
    exact (fieldEnergy_translate _ _).trans fieldEnergy_centeredField

/-- A pair minimizes precisely when both components use the same translation. -/
theorem joint_minimizer_iff (u : WeakSpace 1) (η : L²₃) :
    (‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1 ∧ jointEnergy u η = massEnergy 1) ↔
      ∃ (θ : ℝ) (a : ℝ³),
        u = Complex.exp ((θ : ℂ) * Complex.I) • translate 1 a centeredMinimizer ∧
        η = lpTranslation 2 a centeredField := by
  constructor
  · rintro ⟨hm, hj⟩
    have he : electronEnergy u = massEnergy 1 := by
      apply le_antisymm ((electronEnergy_le_jointEnergy u η).trans_eq hj)
      simpa only [hm, one_pow, one_mul] using electronEnergy_ge_cubic_mass u
    have hη := (jointEnergy_eq_electronEnergy_iff u η).mp (hj.trans he.symm)
    obtain ⟨θ, a, hu⟩ := (minimizer_iff_translate_centered u).mp ⟨hm, he⟩
    refine ⟨θ, a, hu, ?_⟩
    rw [hη, hu, optimalField_phase, optimalField_translate]
    rfl
  · rintro ⟨θ, a, hu, hη⟩
    obtain ⟨hm, he⟩ := (minimizer_iff_translate_centered u).mpr ⟨θ, a, hu⟩
    refine ⟨hm, Eq.trans ((jointEnergy_eq_electronEnergy_iff u η).mpr ?_) he⟩
    rw [hη, hu, optimalField_phase, optimalField_translate]
    rfl

end StrongCoupling.Pekar
