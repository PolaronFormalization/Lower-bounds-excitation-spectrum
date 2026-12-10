import ExcitationLowerBound.Electron.Cutoff.PhysicalNumberWindowCutoff
import ExcitationLowerBound.Envelope.BroadEnvelopeLowerTransfer
import ExcitationLowerBound.Moments.DensityPolynomialLinearity
import ExcitationLowerBound.Moments.ProbabilityQuadraticBounds
import ExcitationLowerBound.Moments.SingleOrbitDetection
import ExcitationLowerBound.Tube.Partition.FiberDensityPartitionCutoff
import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Probability.DensityKernelProducts

/-!
# Fiber Orbit Concentration
-/

section

/-!
# Variance of an invariant polynomial on the full empirical measure

We estimate the first and second powers on the same unnormalized measure.
The squared observable is represented by the product kernel on disjoint
blocks. Repeated particle indices in the empirical measure remain included.
-/

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- The reference moment may have either sign. -/
theorem centered_square_of_two_moments {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (f : X → ℝ) (a e : ℝ)
    (h₁ : Integrable f ν) (h₂ : Integrable (fun x => f x ^ 2) ν)
    (hμ : |(∫ x, f x ∂ν) - a| ≤ e)
    (hσ : |(∫ x, f x ^ 2 ∂ν) - a ^ 2| ≤ e) :
    Integrable (fun x => (f x - a) ^ 2) ν ∧
      (∫ x, (f x - a) ^ 2 ∂ν) ≤ (1 + 2 * |a|) * e := by
  have he : (fun x => (f x - a) ^ 2) = (fun x => f x ^ 2 - 2 * a * f x + a ^ 2) :=
    funext (fun x => by ring)
  have hi : Integrable (fun x => f x ^ 2 - 2 * a * f x) ν := h₂.sub (h₁.const_mul _)
  rw [he]
  refine ⟨hi.add (integrable_const _), ?_⟩
  rw [integral_add hi (integrable_const _), integral_sub h₂ (h₁.const_mul _),
    integral_const_mul, integral_const, probReal_univ, one_smul]
  have hb : -(a * ((∫ x, f x ∂ν) - a)) ≤ |a| * e := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hμ (abs_nonneg _)
  linarith only [hb, (abs_le.mp hσ).2]

/-- A bounded invariant statistic has square fluctuations of order
`max (√ε) (α^(-2/29))`, without any additional square-root loss. -/
theorem invariant_polynomial_variance {M k : ℕ} {C α ε : ℝ}
    (u : ElectronPhononSpace) [IsProbabilityMeasure (jointConfigurationMeasure u)]
    (hbudget : InvariantMomentBudget M C α ε u)
    (hk : 1 ≤ k) (hkM : k + k ≤ M) (F : Coordinates k → ℝ)
    (hF : Measurable F) (hb : ∀ Y, |F Y| ≤ 1)
    (hInv : ∀ (Y : Coordinates k) (q : Spatial.EuclideanSpace3), F (fun i => Y i + q) = F Y) :
    let m := densityPolynomialObservable F (fieldDensityMeasure StrongCoupling.Pekar.centeredField)
    let f := fun c : JointConfiguration =>
      densityPolynomialObservable F (scaledEmpiricalConfigurationMeasure α c.2)
    Integrable (fun c => (f c - m) ^ 2) (jointConfigurationMeasure u) ∧
      (∫ c, (f c - m) ^ 2 ∂jointConfigurationMeasure u) ≤
        (1 + 2 * |m|) * (C * max (Real.sqrt ε) (concentrationRate α)) := by
  intro m f
  have hPb : ∀ Y, |densityKernelProduct F F Y| ≤ 1 := by
    intro Y
    rw [densityKernelProduct, abs_mul]
    exact (mul_le_mul (hb _) (hb _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h₁ := hbudget k hk (by omega) F hF hInv 1 zero_le_one hb
  have h₂ := hbudget (k+k) (by omega) hkM (densityKernelProduct F F)
    (densityKernelProduct_measurable F F hF hF)
    (densityKernelProduct_translation_invariant F F hInv hInv) 1 zero_le_one hPb
  have hs (c : JointConfiguration) :
      densityPolynomialObservable (densityKernelProduct F F)
        (scaledEmpiricalConfigurationMeasure α c.2) = f c ^ 2 := by
    let : IsFiniteMeasure (scaledEmpiricalConfigurationMeasure α c.2) := by
      unfold scaledEmpiricalConfigurationMeasure
      infer_instance
    exact densityPolynomialObservable_square F _
  have hm : m = (‖StrongCoupling.Pekar.centeredField‖ ^ 2) ^ k * densityPolynomialObservable F pekarProbabilityDensity :=
    pekarDensityPolynomial_probability F
  have hm₂ : m ^ 2 = (‖StrongCoupling.Pekar.centeredField‖ ^ 2) ^ (k+k) *
      densityPolynomialObservable (densityKernelProduct F F) pekarProbabilityDensity := by
    rw [densityPolynomialObservable_square, hm, mul_pow, pow_add, sq ((‖StrongCoupling.Pekar.centeredField‖ ^ 2) ^ k)]
  simp only [hs, mul_one, ← hm₂] at h₂
  apply centered_square_of_two_moments _ f m _ h₁.1 h₂.1 _ h₂.2
  simpa only [mul_one, ← hm] using h₁.2

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis

/-- The exact final quarter-power rate, from the stronger maximum rate
already obtained by the simultaneous concentration construction. -/
theorem orbit_concentration_rate (α ε : ℝ) (hα : 1 ≤ α) (hε : 0 ≤ ε) :
    Real.sqrt (max (Real.sqrt ε) (concentrationRate α)) ≤
      ε^(1/4:ℝ)+α^(-1/29:ℝ) := by
  have hα0 : 0 ≤ α := (zero_le_one.trans hα)
  have he : Real.sqrt (Real.sqrt ε)=ε^(1/4:ℝ) := by
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_mul hε]
    norm_num
  have ha : Real.sqrt (concentrationRate α)=α^(-1/29:ℝ) := by
    rw [concentrationRate,Real.sqrt_eq_rpow,←Real.rpow_mul hα0]
    norm_num
  rcases le_total (Real.sqrt ε) (concentrationRate α) with h|h
  · rw [max_eq_right h,ha]
    exact le_add_of_nonneg_left (Real.rpow_nonneg hε _)
  · rw [max_eq_left h,he]
    exact le_add_of_nonneg_right (Real.rpow_nonneg hα0 _)

end Spatial.Analysis

end
end

section

/-!
# Concentration near the Pekar orbit

One invariant test and the total mass detect the exterior event. Their two
centered second moments suffice, including on the vacuum sector. This retains
the exponent in the simultaneous concentration estimate.
-/

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons
variable {I : Type*}

/-- Uniform full-space estimate in maximum form, for any integer cutoff. -/
theorem fullSpaceOrbitConcentration_max (B : HilbertBasis I ℂ OneBoson)
    (C₀ r : ℝ) (hC₀ : 0 ≤ C₀) (hr : 0 < r) :
    ∃ Cδ : ℝ, 0 < Cδ ∧ ∀ (α : ℝ) (hα : 1 ≤ α) (ε : ℝ), 0 ≤ ε → ε ≤ 1 →
      ∀ (N : ℕ), (N:ℝ) ≤ C₀*α^2 → ∀ (u : FreeFormDomain), ‖u.val‖ = 1 →
      (cutoff Sector N).compLp (u.val : ElectronPhononSpace) = u.val →
      (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u)
        (show freeFormOperator.domain from u)).re ≤ StrongCoupling.Pekar.massEnergy 1+ε →
      (jointConfigurationMeasure u.val).real
        {c | r < empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c} ≤
        Cδ * max (Real.sqrt ε) (concentrationRate α) := by
  have hpos : 0 < (fieldDensityMeasure StrongCoupling.Pekar.centeredField).real Set.univ := by
    rw [fieldDensityMeasure_mass]
    exact pekarChosenField_mass_pos
  obtain ⟨k, hk, F, hF, hb, hInv, c, hc, hgap⟩ :=
    finite_measure_orbit_detection (fieldDensityMeasure StrongCoupling.Pekar.centeredField) hpos r hr
  let M := max 2 (k + k)
  obtain ⟨C, hC, hstate⟩ := unshiftedMassMomentBudget B M (le_max_left _ _) C₀ hC₀
  let a := densityPolynomialObservable F (fieldDensityMeasure StrongCoupling.Pekar.centeredField)
  let K := (C * (1 + 2 * ‖StrongCoupling.Pekar.centeredField‖ ^ 2) + (1 + 2 * |a|) * C) / c ^ 2
  refine ⟨K, by dsimp only [K]; positivity, ?_⟩
  intro α hα ε hε0 hε1 N hN u hunit hcut henergy
  obtain ⟨hprob, hbudget, _, _, hSq, hV⟩ := hstate α hα ε hε0 hε1 N hN u hunit hcut henergy
  have hf := invariant_polynomial_variance u.val hbudget hk (le_max_right 2 (k + k)) F
    hF.measurable hb hInv
  have htail := probability_event_two_squares_bound (jointConfigurationMeasure u.val)
    {x | r < empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) x}
    (empiricalOrbitDistance_measurable α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) measurableSet_Ioi)
    (fun x => empiricalMass α x - ‖StrongCoupling.Pekar.centeredField‖ ^ 2)
    (fun x => densityPolynomialObservable F (scaledEmpiricalConfigurationMeasure α x.2) - a)
    hSq hf.1 c hc (by
      intro x hx
      have hfin : IsFiniteMeasure (scaledEmpiricalConfigurationMeasure α x.2) := by
        unfold scaledEmpiricalConfigurationMeasure
        infer_instance
      have h := hgap _ hfin hx
      rw [scaledEmpiricalConfigurationMeasure_mass, fieldDensityMeasure_mass] at h
      exact h)
  have hjoined := htail.trans (div_le_div_of_nonneg_right (add_le_add hV hf.2) (sq_nonneg _))
  exact hjoined.trans_eq (by dsimp only [K, a]; ring)

/-- The sharp sum estimate with a hard number cutoff. -/
theorem quantitativeFullOrbitConcentration_cutoff (B : HilbertBasis I ℂ OneBoson)
    (C₀ r : ℝ) (hC₀ : 0 ≤ C₀) (hr : 0 < r) :
    ∃ Cδ : ℝ, 0 < Cδ ∧ ∀ (α : ℝ) (hα : 1 ≤ α) (ε : ℝ), 0 ≤ ε → ε ≤ 1 →
      ∀ (N : ℕ), (N:ℝ) ≤ C₀*α^2 → ∀ (u : FreeFormDomain), ‖u.val‖ = 1 →
      (cutoff Sector N).compLp (u.val : ElectronPhononSpace) = u.val →
      (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u)
        (show freeFormOperator.domain from u)).re ≤ StrongCoupling.Pekar.massEnergy 1+ε →
      (jointConfigurationMeasure u.val).real
        {c | r < empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c} ≤
        Cδ * (Real.sqrt ε + α ^ (-2 / 29 : ℝ)) := by
  obtain ⟨C, hC, hconc⟩ := fullSpaceOrbitConcentration_max B C₀ r hC₀ hr
  refine ⟨C, hC, ?_⟩
  intro α hα ε hε0 hε1 N hN u hunit hcut henergy
  exact (hconc α hα ε hε0 hε1 N hN u hunit hcut henergy).trans
    (mul_le_mul_of_nonneg_left (max_le
      (le_add_of_nonneg_right (Real.rpow_nonneg (zero_le_one.trans hα) _))
      (le_add_of_nonneg_left (Real.sqrt_nonneg _))) hC.le)

/-- Quantitative concentration on the physical number window. -/
theorem quantitativeFullOrbitConcentration (B : HilbertBasis I ℂ OneBoson)
    (C₀ r : ℝ) (hC₀ : 0 ≤ C₀) (hr : 0 < r) :
    ∃ Cδ : ℝ, 0 < Cδ ∧ ∀ (α : ℝ) (hα : 1 ≤ α) (ε : ℝ), 0 ≤ ε → ε ≤ 1 →
      ∀ (u : FreeFormDomain), ‖u.val‖ = 1 →
      (∀ n : ℕ, C₀*α^2 < (n:ℝ) → bochnerCoordinate volume Sector n u.val = 0) →
      (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u)
        (show freeFormOperator.domain from u)).re ≤ StrongCoupling.Pekar.massEnergy 1+ε →
      (jointConfigurationMeasure u.val).real
        {c | r < empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c} ≤
        Cδ * (Real.sqrt ε + α ^ (-2 / 29 : ℝ)) := by
  obtain ⟨C,hC,hconc⟩ := quantitativeFullOrbitConcentration_cutoff B C₀ r hC₀ hr
  refine ⟨C,hC,?_⟩
  intro α hα ε hε0 hε1 u hunit hwindow henergy
  have hcap : 0 ≤ C₀*α^2 := mul_nonneg hC₀ (sq_nonneg _)
  exact hconc α hα ε hε0 hε1 ⌊C₀*α^2⌋₊ (Nat.floor_le hcap) u hunit
    (cutoff_of_physicalSectorWindow _ hcap u.val hwindow) henergy

/-- The weaker quarter-power bound follows on the same parameter range. -/
theorem fullSpaceOrbitConcentration_cutoff (B : HilbertBasis I ℂ OneBoson)
    (C₀ r : ℝ) (hC₀ : 0 ≤ C₀) (hr : 0 < r) :
    ∃ Cδ : ℝ, 0 < Cδ ∧ ∀ (α : ℝ) (hα : 1 ≤ α) (ε : ℝ), 0 ≤ ε → ε ≤ 1 →
      ∀ (N : ℕ), (N:ℝ) ≤ C₀*α^2 → ∀ (u : FreeFormDomain), ‖u.val‖ = 1 →
      (cutoff Sector N).compLp (u.val : ElectronPhononSpace) = u.val →
      (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u)
        (show freeFormOperator.domain from u)).re ≤ StrongCoupling.Pekar.massEnergy 1+ε →
      (jointConfigurationMeasure u.val).real
        {c | r < empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c} ≤
        Cδ*(ε^(1/4:ℝ)+α^(-1/29:ℝ)) := by
  obtain ⟨C, hC, hconc⟩ := fullSpaceOrbitConcentration_max B C₀ r hC₀ hr
  refine ⟨C, hC, ?_⟩
  intro α hα ε hε0 hε1 N hN u hunit hcut henergy
  let δ := max (Real.sqrt ε) (concentrationRate α)
  have hδ0 : 0 ≤ δ := (Real.sqrt_nonneg _).trans (le_max_left _ _)
  have hδ1 : δ ≤ 1 := max_le
    (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hε1)
    (concentration_scales_admissible α hα).2.2.2.2.2.1
  have hδ : δ ≤ Real.sqrt δ := Real.le_sqrt_of_sq_le (by nlinarith only [hδ0, hδ1])
  exact (hconc α hα ε hε0 hε1 N hN u hunit hcut henergy).trans
    (mul_le_mul_of_nonneg_left (hδ.trans (orbit_concentration_rate α ε hα hε0)) hC.le)

/-- Quarter-power corollary for the physical number window. -/
theorem fullSpaceOrbitConcentration (B : HilbertBasis I ℂ OneBoson)
    (C₀ r : ℝ) (hC₀ : 0 ≤ C₀) (hr : 0 < r) :
    ∃ Cδ : ℝ, 0 < Cδ ∧ ∀ (α : ℝ) (hα : 1 ≤ α) (ε : ℝ), 0 ≤ ε → ε ≤ 1 →
      ∀ (u : FreeFormDomain), ‖u.val‖ = 1 →
      (∀ n : ℕ, C₀*α^2 < (n:ℝ) → bochnerCoordinate volume Sector n u.val = 0) →
      (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u)
        (show freeFormOperator.domain from u)).re ≤ StrongCoupling.Pekar.massEnergy 1+ε →
      (jointConfigurationMeasure u.val).real
        {c | r < empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c} ≤
        Cδ*(ε^(1/4:ℝ)+α^(-1/29:ℝ)) := by
  obtain ⟨C,hC,hconc⟩ := fullSpaceOrbitConcentration_cutoff B C₀ r hC₀ hr
  refine ⟨C,hC,?_⟩
  intro α hα ε hε0 hε1 u hunit hwindow henergy
  have hcap : 0 ≤ C₀*α^2 := mul_nonneg hC₀ (sq_nonneg _)
  exact hconc α hα ε hε0 hε1 ⌊C₀*α^2⌋₊ (Nat.floor_le hcap) u hunit
    (cutoff_of_physicalSectorWindow _ hcap u.val hwindow) henergy

end Spatial.Analysis

end
end

section

/-!
# Quantitative concentration in the zero-momentum fiber

Apply the full-space bound to the broad envelope of radius α². Its energy
cost is independent of the state. After taking the square root, this cost
decays as α⁻² and is absorbed by the existing α^(-2/29) term.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*}

private theorem broadEnvelope_concentration_rate {α ε G : ℝ}
    (hα : 1 ≤ α) (hε : 0 ≤ ε) (hG : 0 ≤ G) :
    Real.sqrt (ε + ((α ^ 2)⁻¹) ^ 2 * G) + α ^ (-2 / 29 : ℝ) ≤
      (1 + Real.sqrt G) * (Real.sqrt ε + α ^ (-2 / 29 : ℝ)) := by
  have hα0 := zero_le_one.trans hα
  have hinv : (α ^ 2)⁻¹ ≤ α ^ (-2 / 29 : ℝ) := by
    rw [← Real.rpow_two, ← Real.rpow_neg hα0]
    exact Real.rpow_le_rpow_of_exponent_le hα (by norm_num)
  have hsq : Real.sqrt (ε + ((α ^ 2)⁻¹) ^ 2 * G) ≤
      Real.sqrt ε + (α ^ 2)⁻¹ * Real.sqrt G := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [add_sq, mul_pow, Real.sq_sqrt hε, Real.sq_sqrt hG]
    exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _
  linarith only [hsq, mul_le_mul_of_nonneg_right hinv (Real.sqrt_nonneg G),
    mul_nonneg (Real.sqrt_nonneg ε) (Real.sqrt_nonneg G)]

/-- The constants are uniform over all excesses up to one half and all
normalized fiber states satisfying the indicated cutoff and energy cap. -/
theorem quantitativeFiberOrbitConcentration (B : HilbertBasis J ℂ OneBoson)
    (C0 r : ℝ) (hC0 : 0 < C0) (hr : 0 < r) :
    ∃ C A : ℝ, 0 < C ∧ 1 ≤ A ∧ ∀ (α : ℝ) (ha : 1 ≤ α), A ≤ α →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 2 → ∀ u : (jointMomentumNumber B).domain, ‖u.val‖ = 1 →
      cutoff Sector ⌊C0 * α ^ 2⌋₊ u.val = u.val →
      (zeroMomentumPhysicalForm B α ha u u).re ≤ StrongCoupling.Pekar.massEnergy 1 + ε →
      (fiberConfigurationMeasure u.val).real
        {c | r < empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c} ≤
        C * (Real.sqrt ε + α ^ (-2 / 29 : ℝ)) := by
  let G := broadEnvelopeKineticConstant
  have hG : 0 ≤ G := broadEnvelopeKineticConstant_nonneg
  have hinv : Tendsto (fun α : ℝ => α⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have herror : Tendsto (fun α : ℝ => ((α ^ 2)⁻¹) ^ 2 * G) atTop (𝓝 0) := by
    simpa only [inv_pow, zero_pow (by decide : (2:ℕ) ≠ 0), zero_mul] using
      ((hinv.pow 2).pow 2).mul_const G
  obtain ⟨A, hA⟩ := eventually_atTop.1 ((tendsto_order.mp herror).2 (1 / 2) (by norm_num))
  obtain ⟨C, hC, hfull⟩ := quantitativeFullOrbitConcentration_cutoff B C0 r hC0.le hr
  refine ⟨C * (1 + Real.sqrt G), max 1 A, by positivity, le_max_left _ _, ?_⟩
  intro α ha hlarge ε hε hε' u hu hcut henergy
  let E := ε + ((α ^ 2)⁻¹) ^ 2 * G
  have hE : 0 ≤ E := add_nonneg hε (mul_nonneg (sq_nonneg _) hG)
  have hE' : E ≤ 1 := by
    have hsmall : ((α ^ 2)⁻¹) ^ 2 * G < 1 / 2 := hA α ((le_max_right _ _).trans hlarge)
    dsimp only [E]
    linarith only [hsmall, hε']
  have hR : 0 < α^2 := sq_pos_of_pos (lt_of_lt_of_le zero_lt_one ha)
  let z := broadEnvelopeFormInput B (α^2) hR u
  have hz : ‖z.val‖=1 := (broadEnvelopeFormInput_norm B (α^2) hR u).trans hu
  have hcutz : (cutoff Sector ⌊C0*α^2⌋₊).compLp z.val=z.val := by
    change (cutoff Sector ⌊C0*α^2⌋₊).compLp
      (broadEnvelopeVector B (StrongCoupling.Analysis.Sobolev.Test.toLp 2 (broadEnvelopeTest (α^2) hR)) u.val)=
      broadEnvelopeVector B (StrongCoupling.Analysis.Sobolev.Test.toLp 2 (broadEnvelopeTest (α^2) hR)) u.val
    rw [broadEnvelopeVector_cutoff,hcut]
  have henergyz : (fullSpacePhysicalForm α ha (show freeFormOperator.domain from z)
      (show freeFormOperator.domain from z)).re ≤ StrongCoupling.Pekar.massEnergy 1+E :=
    broadEnvelopeFormInput_energy_cap B α ha (α^2) hR ε u hu henergy
  have hN := Nat.floor_le (mul_nonneg hC0.le (sq_nonneg α))
  have htail := hfull α ha E hE hE' _ hN z hz hcutz henergyz
  have hprob : (jointConfigurationMeasure z.val).real
      {c | r<empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c}=
      (fiberConfigurationMeasure u.val).real
        {c | r<empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c} :=
    broadEnvelope_orbit_tail_probability B
      (StrongCoupling.Analysis.Sobolev.Test.toLp 2 (broadEnvelopeTest (α^2) hR)) (broadEnvelopeTest_norm (α^2) hR)
      u.val hu α r (fieldDensityMeasure StrongCoupling.Pekar.centeredField)
  rw [hprob] at htail
  rw [mul_assoc C]
  exact htail.trans (mul_le_mul_of_nonneg_left (broadEnvelope_concentration_rate ha hε hG) hC.le)

/-- Uniform convergence for any nonnegative excess tending to zero. -/
theorem fiberOrbitConcentration (B : HilbertBasis J ℂ OneBoson)
    (C0 r : ℝ) (hC0 : 0 < C0) (hr : 0 < r) (ε : ℝ → ℝ)
    (hε : ∀ α : ℝ, 1 ≤ α → 0 ≤ ε α) (hlim : Tendsto ε atTop (𝓝 0)) :
    ∀ η : ℝ, 0 < η → ∃ A : ℝ, 1 ≤ A ∧
      ∀ (α : ℝ) (ha : 1 ≤ α), A ≤ α → ∀ u : (jointMomentumNumber B).domain, ‖u.val‖=1 →
      cutoff Sector ⌊C0*α^2⌋₊ u.val=u.val →
      (zeroMomentumPhysicalForm B α ha u u).re ≤ StrongCoupling.Pekar.massEnergy 1+ε α →
      (fiberConfigurationMeasure u.val).real
        {c | r<empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c} < η := by
  obtain ⟨C, A, _, hA, hconc⟩ := quantitativeFiberOrbitConcentration B C0 r hC0 hr
  have hdecay : Tendsto (fun α : ℝ => α ^ (-2 / 29 : ℝ)) atTop (𝓝 0) := by
    simpa only [neg_div] using tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < (2:ℝ)/29)
  have hlim' : Tendsto (fun α => C * (Real.sqrt (ε α) + α ^ (-2 / 29 : ℝ))) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, add_zero, mul_zero] using (hlim.sqrt.add hdecay).const_mul C
  intro η hη
  obtain ⟨a, ha⟩ := eventually_atTop.1
    (((tendsto_order.mp hlim).2 (1 / 2) (by norm_num)).and ((tendsto_order.mp hlim').2 η hη))
  refine ⟨max A a, hA.trans (le_max_left _ _), ?_⟩
  intro α hα hlarge u hu hcut henergy
  obtain ⟨he, hsmall⟩ := ha α ((le_max_right _ _).trans hlarge)
  exact (hconc α hα ((le_max_left _ _).trans hlarge) (ε α) (hε α hα) he.le u hu hcut henergy).trans_lt hsmall

end Spatial.Analysis

end
end
