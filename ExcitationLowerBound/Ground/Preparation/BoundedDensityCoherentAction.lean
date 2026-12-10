import ExcitationLowerBound.Ground.Preparation.BoundedDensityKernels
import ExcitationLowerBound.Tube.Partition.RealConfigurationKernel
import StrongCoupling.Spatial.Analysis.BoundedMultiplierCongruence
import StrongCoupling.Spatial.Energy.ConfigurationWeightedFields
import StrongCoupling.Spatial.Fock.NumberConjugation
import StrongCoupling.Spatial.Fourier.Multipliers
import StrongCoupling.Spatial.Probability.EmpiricalDensityKernels

/-!
# Bounded Density Coherent Action
-/

section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Bosons

def centeredDensityCutoffSymbol (g : Spatial.EuclideanSpace3 → ℝ) (α c : ℝ) (N n : ℕ)
    (Y : Coordinates n) : ℝ := if n ≤ N then α⁻¹ ^ 2 * ∑ i, g (Y i) - c else 0

def centeredDensityCutoffBound (α c C : ℝ) (N : ℕ) : ℝ := α⁻¹ ^ 2 * (N : ℝ) * C + |c|

theorem centeredDensityCutoffBound_nonneg (α c C : ℝ) (hC : 0 ≤ C) (N : ℕ) :
    0 ≤ centeredDensityCutoffBound α c C N := by
  unfold centeredDensityCutoffBound
  positivity

theorem centeredDensityCutoffSymbol_measurable (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (α c : ℝ) (N n : ℕ) : Measurable (centeredDensityCutoffSymbol g α c N n) := by
  change Measurable (fun Y : Coordinates n => if n ≤ N then
    α⁻¹ ^ 2 * ∑ i : Fin n, g (Y i) - c else 0)
  by_cases hn : n ≤ N
  · simp only [ite_eq_left hn]
    fun_prop
  · simp only [ite_eq_right hn]
    exact measurable_const

theorem centeredDensityCutoffSymbol_bound (g : Spatial.EuclideanSpace3 → ℝ)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C) (α c : ℝ) (N n : ℕ) (Y : Coordinates n) :
    |centeredDensityCutoffSymbol g α c N n Y| ≤ centeredDensityCutoffBound α c C N := by
  by_cases hn : n ≤ N
  · rw [centeredDensityCutoffSymbol, ite_eq_left hn]
    have hs : |∑ i, g (Y i)| ≤ (n : ℝ) * C := by
      calc
        _ ≤ ∑ i, |g (Y i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin n, C := Finset.sum_le_sum (fun i _ => hb (Y i))
        _ = _ := by simp
    calc
      _ ≤ |α⁻¹ ^ 2 * ∑ i, g (Y i)| + |c| := by
        simpa only [Real.norm_eq_abs] using norm_sub_le (α⁻¹ ^ 2 * ∑ i, g (Y i)) c
      _ = α⁻¹ ^ 2 * |∑ i, g (Y i)| + |c| := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg α⁻¹)]
      _ ≤ α⁻¹ ^ 2 * ((n : ℝ) * C) + |c| :=
        add_le_add (mul_le_mul_of_nonneg_left hs (sq_nonneg α⁻¹)) le_rfl
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn : (n : ℝ) ≤ (N : ℝ)) hC) (sq_nonneg α⁻¹)
        change α⁻¹ ^ 2 * ((n : ℝ) * C) + |c| ≤ α⁻¹ ^ 2 * (N : ℝ) * C + |c|
        exact add_le_add (by simpa only [mul_assoc] using h) le_rfl
  · rw [centeredDensityCutoffSymbol, ite_eq_right hn, abs_zero]
    exact centeredDensityCutoffBound_nonneg α c C hC N

theorem centeredDensityCutoffSymbol_perm (g : Spatial.EuclideanSpace3 → ℝ)
    (α c : ℝ) (N n : ℕ) (τ : Equiv.Perm (Fin n)) (Y : Coordinates n) :
    centeredDensityCutoffSymbol g α c N n (fun i => Y (τ i)) = centeredDensityCutoffSymbol g α c N n Y := by
  by_cases hn : n ≤ N
  · simp only [centeredDensityCutoffSymbol, ite_eq_left hn]
    exact congrArg (fun s : ℝ => α⁻¹ ^ 2 * s - c) (Equiv.sum_comp τ (fun i => g (Y i)))
  · simp only [centeredDensityCutoffSymbol, ite_eq_right hn]

def centeredDensityCutoffAction (g : Spatial.EuclideanSpace3 → ℝ) (hg : Measurable g)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C) (α c : ℝ) (N : ℕ) :
    BosonicFockSpace →L[ℂ] BosonicFockSpace :=
  SpatialInteraction.boundedFockAction (centeredDensityCutoffSymbol g α c N)
    (centeredDensityCutoffSymbol_measurable g hg α c N) (centeredDensityCutoffBound α c C N)
    (centeredDensityCutoffBound_nonneg α c C hC N) (centeredDensityCutoffSymbol_bound g C hC hb α c N)
    (centeredDensityCutoffSymbol_perm g α c N)

theorem centeredDensityCutoffAction_kernel (g : Spatial.EuclideanSpace3 → ℝ) (hg : Measurable g)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C) (α c : ℝ) (N : ℕ)
    (u : BosonicFockSpace) (n : ℕ) :
    ∀ᵐ Y ∂sectorMeasure n,
      SpatialInteraction.physicalSector n (centeredDensityCutoffAction g hg C hC hb α c N u n) Y =
        (centeredDensityCutoffSymbol g α c N n Y : ℂ) • SpatialInteraction.physicalSector n (u n) Y :=
  (SpatialInteraction.boundedFockSector_ae _ _ _ _ _ n (u n)).symm

end Spatial.Bosons

end
end

section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Analysis
open Spatial.Bosons

theorem integral_scaledEmpiricalConfigurationMeasure {n : ℕ} (α : ℝ)
    (Y : Coordinates n) (g : Spatial.EuclideanSpace3 → ℝ) :
    (∫ y, g y ∂scaledEmpiricalConfigurationMeasure α Y) = α⁻¹ ^ 2 * ∑ i, g (Y i) := by
  rw [scaledEmpiricalConfigurationMeasure, empiricalConfigurationMeasure,
    integral_smul_nnreal_measure,
    integral_finsetSum_measure (fun i _ => integrable_dirac (by simp))]
  simp only [integral_dirac, NNReal.smul_def, smul_eq_mul,
    Real.coe_toNNReal _ (inv_nonneg.mpr (sq_nonneg α)), inv_pow]

theorem centeredEmpiricalDensity_ae_cutoff (g : Spatial.EuclideanSpace3 → ℝ)
    (α r : ℝ) (N : ℕ) (u : ElectronPhononSpace) (hu : (cutoff Sector N).compLp u = u) :
    (fun cfg : JointConfiguration => (∫ y, g y ∂scaledEmpiricalConfigurationMeasure α cfg.2) - r) =ᵐ[jointConfigurationMeasure u]
      (fun cfg => centeredDensityCutoffSymbol g α r N cfg.1 cfg.2) := by
  filter_upwards [jointConfigurationMeasure_ae_cutoff u N hu] with cfg hc
  rw [integral_scaledEmpiricalConfigurationMeasure, centeredDensityCutoffSymbol, ite_eq_left hc]

/-- Literal centered empirical variance equals the original bounded cutoff
multiplier norm. All repeated indices and the vacuum remain in the formula. -/
theorem empiricalDensity_variance_cutoff_norm (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C)
    (α r : ℝ) (N : ℕ) (u : ElectronPhononSpace) (hu : (cutoff Sector N).compLp u = u) :
    Integrable (fun cfg : JointConfiguration =>
      |(∫ y, g y ∂scaledEmpiricalConfigurationMeasure α cfg.2) - r| ^ 2) (jointConfigurationMeasure u) ∧
    (∫ cfg : JointConfiguration,
      |(∫ y, g y ∂scaledEmpiricalConfigurationMeasure α cfg.2) - r| ^ 2 ∂jointConfigurationMeasure u) =
      ‖(centeredDensityCutoffAction g hg C hC hb α r N).compLp u‖ ^ 2 := by
  let m := centeredDensityCutoffSymbol g α r N
  let hm := centeredDensityCutoffSymbol_measurable g hg α r N
  let A := centeredDensityCutoffBound α r C N
  have hA : 0 ≤ A := centeredDensityCutoffBound_nonneg α r C hC N
  let hB := centeredDensityCutoffSymbol_bound g C hC hb α r N
  let hP := centeredDensityCutoffSymbol_perm g α r N
  have hs : ∀ cfg : JointConfiguration, |(m cfg.1 cfg.2) ^ 2| ≤ A ^ 2 := by
    intro cfg
    rw [abs_of_nonneg (sq_nonneg (m cfg.1 cfg.2))]
    have h := (sq_le_sq₀ (abs_nonneg (m cfg.1 cfg.2)) hA).mpr (hB cfg.1 cfg.2)
    simpa only [sq_abs] using h
  have hi := jointConfigurationMeasure_integrable u (fun cfg => (m cfg.1 cfg.2) ^ 2)
    ((jointConfiguration_measurable (fun cfg : JointConfiguration => m cfg.1 cfg.2) hm).pow_const 2) (A ^ 2) hs
  have he := centeredEmpiricalDensity_ae_cutoff g α r N u hu
  have heq : (fun cfg : JointConfiguration =>
      |(∫ y, g y ∂scaledEmpiricalConfigurationMeasure α cfg.2) - r| ^ 2) =ᵐ[jointConfigurationMeasure u]
      (fun cfg => (m cfg.1 cfg.2) ^ 2) := he.mono (fun cfg h => by
        change (∫ y, g y ∂scaledEmpiricalConfigurationMeasure α cfg.2) - r = m cfg.1 cfg.2 at h
        change |(∫ y, g y ∂scaledEmpiricalConfigurationMeasure α cfg.2) - r| ^ 2 = (m cfg.1 cfg.2) ^ 2
        rw [h, sq_abs])
  refine ⟨hi.congr heq.symm, ?_⟩
  exact (integral_congr_ae heq).trans
    (jointConfigurationMeasure_boundedFockAction_norm_sq m hm A hA hB hP u)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Bosons

/-- The centered empirical multiplier is literally the scaled original
dGamma(g) minus its scalar center on the same original hard cutoff. -/
theorem centeredDensityCutoffAction_on_number (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C)
    (α c : ℝ) (N : ℕ) (u : numberOperator.domain) (hu : cutoff Sector N u.val = u.val) :
    centeredDensityCutoffAction g hg C hC hb α c N u.val =
      ((α⁻¹ ^ 2 : ℝ) : ℂ) • boundedDensityOnNumber g hg C hC hb u - (c : ℂ) • u.val := by
  apply lp.ext
  funext n
  apply (SpatialInteraction.physicalSector n).injective
  have hR : SpatialInteraction.physicalSector n
      ((((α⁻¹ ^ 2 : ℝ) : ℂ) • boundedDensityOnNumber g hg C hC hb u - (c : ℂ) • u.val) n) =
      ((α⁻¹ ^ 2 : ℝ) : ℂ) • SpatialInteraction.physicalSector n (boundedDensityOnNumber g hg C hC hb u n) -
        (c : ℂ) • SpatialInteraction.physicalSector n (u.val n) := by
    change SpatialInteraction.physicalSector n
      (((α⁻¹ ^ 2 : ℝ) : ℂ) • boundedDensityOnNumber g hg C hC hb u n - (c : ℂ) • u.val n) = _
    rw [map_sub, map_smul, map_smul]
  rw [hR]
  apply Lp.ext
  have hzero : ∀ᵐ Y ∂sectorMeasure n, (0 : AmbientSector n) Y = 0 := Lp.coeFn_zero ℂ 2 (sectorMeasure n)
  filter_upwards [centeredDensityCutoffAction_kernel g hg C hC hb α c N u.val n,
    boundedDensityOnNumber_kernel g hg C hC hb u n,
    Lp.coeFn_sub (((α⁻¹ ^ 2 : ℝ) : ℂ) • SpatialInteraction.physicalSector n (boundedDensityOnNumber g hg C hC hb u n))
      ((c : ℂ) • SpatialInteraction.physicalSector n (u.val n)),
    Lp.coeFn_smul ((α⁻¹ ^ 2 : ℝ) : ℂ) (SpatialInteraction.physicalSector n (boundedDensityOnNumber g hg C hC hb u n)),
    Lp.coeFn_smul (c : ℂ) (SpatialInteraction.physicalSector n (u.val n)), hzero] with Y hM hG hSub hA hCen hZ
  rw [hM, hSub, Pi.sub_apply, hA, hCen]
  change (centeredDensityCutoffSymbol g α c N n Y : ℂ) • SpatialInteraction.physicalSector n (u.val n) Y =
    ((α⁻¹ ^ 2 : ℝ) : ℂ) • SpatialInteraction.physicalSector n (boundedDensityOnNumber g hg C hC hb u n) Y -
      (c : ℂ) • SpatialInteraction.physicalSector n (u.val n) Y
  rw [hG]
  by_cases hn : n ≤ N
  · rw [centeredDensityCutoffSymbol, ite_eq_left hn, Complex.ofReal_sub, Complex.ofReal_mul,
      sub_smul, smul_smul]
  · have hz : u.val n = 0 := by
      have h := congrArg (fun v : BosonicFockSpace => v n) hu
      rw [cutoff_apply, ite_eq_right hn] at h
      exact h.symm
    have hk : SpatialInteraction.physicalSector n (u.val n) = 0 := by rw [hz, map_zero]
    have hy : SpatialInteraction.physicalSector n (u.val n) Y = 0 :=
      (congrArg (fun v : AmbientSector n => v Y) hk).trans hZ
    rw [hy]
    simp only [smul_zero, sub_self]

end Spatial.Bosons

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Bosons

def boundedDensityTest (g : Spatial.EuclideanSpace3 → ℝ) (hg : Measurable g)
    (C : ℝ) (hb : ∀ y, |g y| ≤ C) : OneBoson →L[ℂ] OneBoson :=
  Spatial.Analysis.boundedMultiplier (fun y => (g y : ℂ))
    (Complex.continuous_ofReal.measurable.comp hg)
    (ae_of_all _ (fun y => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hb y))

theorem boundedDensityTest_ae (g : Spatial.EuclideanSpace3 → ℝ) (hg : Measurable g)
    (C : ℝ) (hb : ∀ y, |g y| ≤ C) (f : OneBoson) :
    boundedDensityTest g hg C hb f =ᵐ[volume] fun y => (g y : ℂ) • f y :=
  (Spatial.Analysis.boundedMultiplier_ae _ _ _ _).symm

theorem boundedDensityTest_bound (g : Spatial.EuclideanSpace3 → ℝ) (hg : Measurable g)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C) (f : OneBoson) :
    ‖boundedDensityTest g hg C hb f‖ ≤ C * ‖f‖ := by
  exact ((boundedDensityTest g hg C hb).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right
      (Spatial.Analysis.boundedMultiplier_opNorm_le _ _ hC _) (norm_nonneg f))

/-- Reality of the test is precisely the one-particle symmetry used in the
strong density Weyl computation. -/
theorem boundedDensityTest_pairing (g : Spatial.EuclideanSpace3 → ℝ) (hg : Measurable g)
    (C : ℝ) (hb : ∀ y, |g y| ≤ C) (f t : OneBoson) :
    ⟪f, boundedDensityTest g hg C hb t⟫_ℂ =
      ⟪boundedDensityTest g hg C hb f, t⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [boundedDensityTest_ae g hg C hb f,
    boundedDensityTest_ae g hg C hb t] with y hf ht
  rw [hf, ht, inner_smul_left, inner_smul_right, Complex.conj_ofReal]

end Spatial.Bosons

end
end

section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Bosons

theorem tensorPower_physicalSector (n : ℕ) (f : OneBoson) :
    SpatialInteraction.physicalSector n (tensorPower n f) = rawTensor n (fun _ => f) := by
  rw [← ordinarySectorKernel_physicalSector]
  cases n with
  | zero => rw [rawTensor_zero]; rfl
  | succ n => rfl

/-- Literal unnormalized exponential-vector kernel, including the original
vacuum adapter. -/
theorem exponentialVector_physical_kernel (f : OneBoson) (n : ℕ) :
    ∀ᵐ Y ∂sectorMeasure n,
      SpatialInteraction.physicalSector n (exponentialVector f n) Y =
        (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) * ∏ i, f (Y i) := by
  have he : SpatialInteraction.physicalSector n (exponentialVector f n) =
      (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) • rawTensor n (fun _ => f) := by
    rw [exponentialVector_apply, exponentialRaw, map_smul, tensorPower_physicalSector]
  rw [he]
  filter_upwards [Lp.coeFn_smul (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ)
      (rawTensor n (fun _ => f)), rawTensor_ae n (fun _ => f)] with Y hs ht
  rw [hs]
  change (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) * rawTensor n (fun _ => f) Y = _
  rw [ht]
  rfl

/-- Pull an original sector AE statement to every deletion of one particle.
This uses the native coordinate split and product projection. -/
theorem sector_ae_delete {n : ℕ} {p : Coordinates n → Prop}
    (h : ∀ᵐ Y ∂sectorMeasure n, p Y) (j : Fin (n + 1)) :
    ∀ᵐ Y ∂sectorMeasure (n + 1), p (fun i => Y (j.succAbove i)) := by
  have hs := (Measure.quasiMeasurePreserving_snd
    (μ := (volume : Measure Spatial.EuclideanSpace3)) (ν := sectorMeasure n)).ae h
  have ht := (splitCoordinates_preserving n j).quasiMeasurePreserving.ae hs
  simpa only [splitCoordinates_apply] using ht

/-- The finite product identity underlying the literal density sum on E(t). -/
theorem density_product_insertion (n : ℕ) (a t : Fin (n + 1) → ℂ) :
    ∑ j, (a j * t j) * ∏ i : Fin n, t (j.succAbove i) =
      (∑ j, a j) * ∏ i, t i := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_assoc, ← Fin.prod_univ_succAbove t j]

end Spatial.Bosons

end
end

section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Bosons

theorem exponentialCoefficient_succ (n : ℕ) :
    (((Real.sqrt (n + 1 : ℕ) : ℝ) : ℂ)⁻¹) *
        (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) =
      (((Real.sqrt ((n + 1).factorial : ℝ))⁻¹ : ℝ) : ℂ) := by
  have he : Real.sqrt ((n + 1).factorial : ℝ) =
      Real.sqrt (n + 1 : ℕ) * Real.sqrt (n.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, ← he]

/-- Actual creator applied to the unnormalized exponential vector. The
finite insertion sum retains the literal factorial coefficient. -/
theorem coherentCreatorOne_physical_kernel_succ (f h : OneBoson) (n : ℕ) :
    ∀ᵐ Y ∂sectorMeasure (n + 1),
      SpatialInteraction.physicalSector (n + 1) (coherentCreatorOne f h (n + 1)) Y =
        (((Real.sqrt ((n + 1).factorial : ℝ))⁻¹ : ℝ) : ℂ) *
          ∑ j : Fin (n + 1), h (Y j) * ∏ i : Fin n, f (Y (j.succAbove i)) := by
  have hE (j : Fin (n + 1)) := sector_ae_delete (exponentialVector_physical_kernel f n) j
  have hC := ordinaryCreationSector_ae h n (exponentialVector f n)
  have he : SpatialInteraction.physicalSector (n + 1) (coherentCreatorOne f h (n + 1)) =
      (sectorInclusion n (sectorCreation ordinarySectorKernel (ordinaryKernel h) n
        (exponentialVector f n)) : AmbientSector (n + 1)) := by
    rw [coherentCreatorOne, ordinaryCreation_succ]
    rfl
  rw [he]
  filter_upwards [hC, ae_all_iff.mpr hE] with Y hY hT
  rw [hY]
  have hs : (∑ j : Fin (n + 1), h (Y j) *
      (ordinarySectorKernel n (exponentialVector f n) : AmbientSector n)
        (fun i => Y (j.succAbove i))) =
      (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) *
        ∑ j : Fin (n + 1), h (Y j) * ∏ i : Fin n, f (Y (j.succAbove i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [ordinarySectorKernel_physicalSector, hT j]
    ring
  rw [hs, ← mul_assoc, exponentialCoefficient_succ]

end Spatial.Bosons

end
end

section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Bosons

/-- The literal sector density sum sends E(t) to a*(g t) E(t). This is the
same absolutely convergent coherent-sector computation used by the source. -/
theorem boundedDensityOnNumber_coherent (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C) (t : OneBoson) :
    boundedDensityOnNumber g hg C hC hb (coherentNumberInput t) =
      coherentCreatorOne t (boundedDensityTest g hg C hb t) := by
  apply lp.ext
  funext n
  apply (SpatialInteraction.physicalSector n).injective
  apply Lp.ext
  cases n with
  | zero =>
    have hz : coherentCreatorOne t (boundedDensityTest g hg C hb t) 0 = 0 :=
      ordinaryCreation_zero _ _
    rw [hz, map_zero]
    have hzero : ∀ᵐ Y ∂sectorMeasure 0, (0 : AmbientSector 0) Y = 0 := Lp.coeFn_zero ℂ 2 (sectorMeasure 0)
    filter_upwards [boundedDensityOnNumber_kernel g hg C hC hb (coherentNumberInput t) 0,
      hzero] with Y hY hZ
    rw [hZ]
    simpa only [Finset.univ_eq_empty, Finset.sum_empty, Complex.ofReal_zero, zero_smul] using hY
  | succ n =>
    have ht (j : Fin (n + 1)) :=
      (Measure.quasiMeasurePreserving_eval
        (fun _ : Fin (n + 1) => (volume : Measure Spatial.EuclideanSpace3)) j).ae
          (boundedDensityTest_ae g hg C hb t)
    filter_upwards [boundedDensityOnNumber_kernel g hg C hC hb (coherentNumberInput t) (n + 1),
      exponentialVector_physical_kernel t (n + 1),
      coherentCreatorOne_physical_kernel_succ t (boundedDensityTest g hg C hb t) n,
      ae_all_iff.mpr ht] with Y hD hE hCrt hgt
    change SpatialInteraction.physicalSector (n + 1)
      (boundedDensityOnNumber g hg C hC hb (coherentNumberInput t) (n + 1)) Y = _
    rw [hD]
    change ((∑ i, g (Y i) : ℝ) : ℂ) •
      SpatialInteraction.physicalSector (n + 1) (exponentialVector t (n + 1)) Y = _
    rw [hE, hCrt, smul_eq_mul]
    have hs : (∑ j : Fin (n + 1), (boundedDensityTest g hg C hb t) (Y j) *
        ∏ i : Fin n, t (Y (j.succAbove i))) =
        ((∑ j : Fin (n + 1), (g (Y j) : ℂ)) * ∏ i : Fin (n + 1), t (Y i)) := by
      calc
        _ = ∑ j : Fin (n + 1), ((g (Y j) : ℂ) * t (Y j)) *
            ∏ i : Fin n, t (Y (j.succAbove i)) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [hgt j]
          rfl
        _ = _ := density_product_insertion n _ _
    rw [hs, Complex.ofReal_sum]
    ring

end Spatial.Bosons

end
end
