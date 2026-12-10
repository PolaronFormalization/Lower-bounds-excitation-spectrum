module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Embedding
public import StrongCoupling.Analysis.Sobolev.Modulus
public import StrongCoupling.Analysis.Sobolev.Test
public import StrongCoupling.Analysis.Sobolev.Translation
public import StrongCoupling.Analysis.Sobolev.WeakGraph
public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Functional.Polarization
public import StrongCoupling.Classical.Minimizers.Existence
public import StrongCoupling.Classical.Minimizers.Translation
public import StrongCoupling.Classical.Reflection.MinimizerModulus
public import StrongCoupling.Classical.Reflection.StrictPositivity
public import StrongCoupling.Classical.Uniqueness.Phase
public import StrongCoupling.Classical.Uniqueness.Radial
public import StrongCoupling.Classical.Uniqueness.Symmetry

/-!
# Compactness and uniqueness modulo translation and phase
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter
namespace StrongCoupling.Pekar

lemma real_minimizers_representative_translate (u v : RealWeakSpace 1)
    (hmassu : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergyu : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1)
    (hposu : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re)
    (hmassv : ‖v.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergyv : electronEnergy (RealWeakSpace.toComplex v) = massEnergy 1)
    (hposv : ∀ᵐ x ∂volume, 0 ≤ (v.val (MultiIndex.zero 1) x).re)
    (x : ℝ³) :
    minimizerRepresentative (RealWeakSpace.toComplex u) x =
      minimizerRepresentative (RealWeakSpace.toComplex v)
        (x - (minimizerBarycenter u - minimizerBarycenter v)) := by
  have he := congrFun (minimizerRepresentative_centered_eq u v
    hmassu henergyu hposu hmassv henergyv hposv) (x - minimizerBarycenter u)
  have hx : x - minimizerBarycenter u + minimizerBarycenter v =
      x - (minimizerBarycenter u - minimizerBarycenter v) := by abel
  simpa only [sub_add_cancel, hx] using he

lemma real_minimizers_translate (u v : RealWeakSpace 1)
    (hmassu : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergyu : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1)
    (hposu : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re)
    (hmassv : ‖v.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergyv : electronEnergy (RealWeakSpace.toComplex v) = massEnergy 1)
    (hposv : ∀ᵐ x ∂volume, 0 ≤ (v.val (MultiIndex.zero 1) x).re) :
    u.val (MultiIndex.zero 1) =
      lpTranslation 2 (minimizerBarycenter u - minimizerBarycenter v)
        (v.val (MultiIndex.zero 1)) := by
  let a := minimizerBarycenter u - minimizerBarycenter v
  have hv := (measurePreserving_sub_right (volume : Measure ℝ³) a).quasiMeasurePreserving.ae
      (minimizerRepresentative_ae (RealWeakSpace.toComplex v) hmassv henergyv)
  apply Lp.ext
  filter_upwards [minimizerRepresentative_ae (RealWeakSpace.toComplex u) hmassu henergyu,
    lpTranslation_ae 2 a (v.val (MultiIndex.zero 1)), hv] with x hx ht hy
  change u.val (MultiIndex.zero 1) x =
    (lpTranslation 2 a (v.val (MultiIndex.zero 1))) x
  change v.val (MultiIndex.zero 1) (x - a) =
    minimizerRepresentative (RealWeakSpace.toComplex v) (x - a) at hy
  change u.val (MultiIndex.zero 1) x =
    minimizerRepresentative (RealWeakSpace.toComplex u) x at hx
  rw [hx, ht, hy]
  exact real_minimizers_representative_translate u v hmassu henergyu hposu hmassv henergyv hposv x

/-- The exact orbit relation for any two original complex minimizers. -/
theorem minimizers_translation_phase (u v : WeakSpace 1)
    (hmassu : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergyu : electronEnergy u = massEnergy 1)
    (hmassv : ‖v.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergyv : electronEnergy v = massEnergy 1) :
    ∃ (θ : ℝ) (a : ℝ³),
      u.val (MultiIndex.zero 1) =
        Complex.exp ((θ : ℂ) * Complex.I) • lpTranslation 2 a (v.val (MultiIndex.zero 1)) ∧
      ∀ x, minimizerRepresentative u x =
        Complex.exp ((θ : ℂ) * Complex.I) * minimizerRepresentative v (x - a) := by
  obtain ⟨ru, θu, hmu, heu, hpu, hru, hcu, hfu⟩ :=
    exists_minimizer_constant_phase u hmassu henergyu
  obtain ⟨rv, θv, hmv, hev, hpv, hrv, hcv, hfv⟩ :=
    exists_minimizer_constant_phase v hmassv henergyv
  have hposru : ∀ᵐ x ∂volume, 0 ≤ (ru.val (MultiIndex.zero 1) x).re := by
    filter_upwards [minimizerRepresentative_ae (RealWeakSpace.toComplex ru) hmu heu] with x hx
    change ru.val (MultiIndex.zero 1) x =
      minimizerRepresentative (RealWeakSpace.toComplex ru) x at hx
    rw [hx]
    exact (hpu x).le
  have hposrv : ∀ᵐ x ∂volume, 0 ≤ (rv.val (MultiIndex.zero 1) x).re := by
    filter_upwards [minimizerRepresentative_ae (RealWeakSpace.toComplex rv) hmv hev] with x hx
    change rv.val (MultiIndex.zero 1) x =
      minimizerRepresentative (RealWeakSpace.toComplex rv) x at hx
    rw [hx]
    exact (hpv x).le
  let a := minimizerBarycenter ru - minimizerBarycenter rv
  have htrans := real_minimizers_translate ru rv hmu heu hposru hmv hev hposrv
  have hphase : Complex.exp (((θu - θv : ℝ) : ℂ) * Complex.I) *
      Complex.exp ((θv : ℂ) * Complex.I) = Complex.exp ((θu : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    apply congrArg Complex.exp
    push_cast
    ring
  refine ⟨θu - θv, a, ?_, ?_⟩
  · rw [hcu, hcv, (lpTranslation 2 a).map_smul, smul_smul, hphase, htrans]
  · intro x
    rw [hfu, hfv]
    have ht := real_minimizers_representative_translate ru rv hmu heu hposru hmv hev hposrv x
    rw [ht, ← mul_assoc, hphase]

/-- The same orbit identity holds in the H¹ graph, by uniqueness
of weak derivatives of its zeroth L² class. -/
theorem minimizers_sobolev_translation_phase (u v : WeakSpace 1)
    (hmassu : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergyu : electronEnergy u = massEnergy 1)
    (hmassv : ‖v.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergyv : electronEnergy v = massEnergy 1) :
    ∃ (θ : ℝ) (a : ℝ³),
      u = Complex.exp ((θ : ℂ) * Complex.I) • translate 1 a v := by
  obtain ⟨θ, a, hclass, _⟩ := minimizers_translation_phase u v hmassu henergyu hmassv henergyv
  refine ⟨θ, a, ?_⟩
  apply weakSpace_zeroth_injective 1
  change u.val (MultiIndex.zero 1) =
    Complex.exp ((θ : ℂ) * Complex.I) • (translate 1 a v).val (MultiIndex.zero 1)
  rw [translate_zeroth]
  exact hclass

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
namespace StrongCoupling.Pekar

lemma electronDensity_unit_smul_ae (c : ℂ) (hc : ‖c‖ = 1) (u : WeakSpace 1) :
    electronDensity (c • u) =ᵐ[volume] electronDensity u := by
  filter_upwards [Lp.coeFn_smul c (u.val (MultiIndex.zero 1))] with x hx
  change ‖((c • u).val (MultiIndex.zero 1)) x‖ ^ 2 =
    ‖u.val (MultiIndex.zero 1) x‖ ^ 2
  change ‖(c • u.val (MultiIndex.zero 1)) x‖ ^ 2 = _
  rw [hx]
  change ‖c • (u.val (MultiIndex.zero 1) x)‖ ^ 2 = _
  rw [norm_smul, hc, one_mul]

lemma electronEnergy_unit_smul (c : ℂ) (hc : ‖c‖ = 1) (u : WeakSpace 1) :
    electronEnergy (c • u) = electronEnergy u := by
  have hfield : optimalField (c • u) = optimalField u :=
    optimalField_eq_of_density_ae (electronDensity_unit_smul_ae c hc u)
  have hg : gradientNorm (c • u) = gradientNorm u := by
    unfold gradientNorm
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    change ‖c • u.val (firstIndex j)‖ ^ 2 = ‖u.val (firstIndex j)‖ ^ 2
    rw [norm_smul, hc, one_mul]
  unfold electronEnergy
  rw [hg, hfield]

/-- Every phase and translate of an normalized minimizer is again
an normalized minimizer. -/
theorem minimizer_phase_translation (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    (θ : ℝ) (a : ℝ³) :
    ‖(Complex.exp ((θ : ℂ) * Complex.I) • translate 1 a u).val
        (MultiIndex.zero 1)‖ ^ 2 = 1 ∧
      electronEnergy (Complex.exp ((θ : ℂ) * Complex.I) • translate 1 a u) = massEnergy 1 := by
  have hc : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  constructor
  · change ‖Complex.exp ((θ : ℂ) * Complex.I) •
      (translate 1 a u).val (MultiIndex.zero 1)‖ ^ 2 = 1
    rw [norm_smul, hc, one_mul, translate_zeroth, (lpTranslation 2 a).norm_map]
    exact hmass
  · rw [electronEnergy_unit_smul _ hc, electronEnergy_translate]
    exact henergy

/-- Relative to any normalized minimizer, the complete original
complex minimizer set is precisely its phase-translation orbit. -/
theorem minimizer_iff_translation_phase (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1) (v : WeakSpace 1) :
    (‖v.val (MultiIndex.zero 1)‖ ^ 2 = 1 ∧ electronEnergy v = massEnergy 1) ↔
      ∃ (θ : ℝ) (a : ℝ³),
        v = Complex.exp ((θ : ℂ) * Complex.I) • translate 1 a u := by
  constructor
  · rintro ⟨hm, he⟩
    exact minimizers_sobolev_translation_phase v u hm he hmass henergy
  · rintro ⟨θ, a, hv⟩
    rw [hv]
    exact minimizer_phase_translation u hmass henergy θ a

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
open scoped Topology
namespace StrongCoupling.Pekar

/-- Every original normalized minimizing sequence has a subsequence which,
after translations and one constant phase, converges strongly in H¹ to any
fixed original normalized minimizer. -/
theorem minimizing_sequence_compactness_modulo_orbit
    (ψ : WeakSpace 1)
    (hψmass : ‖ψ.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (hψenergy : electronEnergy ψ = massEnergy 1)
    (v : ℕ → WeakSpace 1)
    (hmass : ∀ n, ‖(v n).val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : Tendsto (fun n => electronEnergy (v n)) atTop (𝓝 (massEnergy 1))) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ (θ : ℝ) (q : ℕ → ℝ³),
      Tendsto (fun n => Complex.exp ((θ : ℂ) * Complex.I) •
        translate 1 (q n) (v (σ n))) atTop (𝓝 ψ) := by
  obtain ⟨σ, hσ, q, w, hwmass, hwenergy, ht⟩ :=
    minimizing_sequence_compactness v hmass henergy
  obtain ⟨θ, a, hw⟩ := minimizers_sobolev_translation_phase w ψ
    hwmass hwenergy hψmass hψenergy
  have hphase : Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) *
      Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    have he : (((-θ : ℝ) : ℂ) * Complex.I) + (θ : ℂ) * Complex.I = 0 := by
      push_cast
      ring
    rw [he, Complex.exp_zero]
  have hlimit : Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) •
      translate 1 (-a) w = ψ := by
    rw [hw, (translate 1 (-a)).map_smul,
      translate_neg_left, smul_smul, hphase, one_smul]
  have htrans := ((translate 1 (-a)).continuous.tendsto w).comp ht
  have hstrong := (tendsto_const_nhds
    (x := Complex.exp (((-θ : ℝ) : ℂ) * Complex.I))).smul htrans
  rw [hlimit] at hstrong
  refine ⟨σ, hσ, -θ, (fun n => -a + q n), ?_⟩
  simpa only [Function.comp_def, translate_add] using hstrong

end StrongCoupling.Pekar

end
