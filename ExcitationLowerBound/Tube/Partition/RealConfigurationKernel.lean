import ExcitationLowerBound.Center.Measure.BochnerDiagonalGraphs
import ExcitationLowerBound.Center.Measure.JointConfigurationIntegrals
import ExcitationLowerBound.Tube.Partition.FiberConfigurationLaw
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Fock.FiberFields
import StrongCoupling.Spatial.Fourier.Multipliers
import StrongCoupling.Spatial.Fourier.PhononMomentum

/-!
# Real configuration multipliers on unshifted kernels
-/

section

noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace ENNReal
namespace Spatial.Analysis
open Spatial.Bosons

def unshiftedKernelSectorMap (n : ℕ) : ElectronSector n →L[ℂ] KernelSector ElectronL2 n :=
  (kernelFixedInclusion (E := ElectronL2) n).toContinuousLinearMap.comp
    (physicalSectorKernel n).toContinuousLinearEquiv.toContinuousLinearMap

def unshiftedKernelMultiplier (m : ∀ n, Coordinates n → ℝ) (hm : ∀ n, Measurable (m n))
    (C : ℝ) (hb : ∀ n Y, |m n Y| ≤ C) (n : ℕ) :
    KernelSector ElectronL2 n →L[ℂ] KernelSector ElectronL2 n :=
  boundedMultiplier (E := ElectronL2) (μ := sectorMeasure n) (fun Y => (m n Y:ℂ))
    (Complex.continuous_ofReal.measurable.comp (hm n))
    (ae_of_all _ (fun Y => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hb n Y))

theorem unshiftedKernelMultiplier_ae (m : ∀ n, Coordinates n → ℝ) (hm : ∀ n, Measurable (m n))
    (C : ℝ) (hb : ∀ n Y, |m n Y| ≤ C) (n : ℕ) (v : KernelSector ElectronL2 n) :
    (fun Y => (m n Y:ℂ) • v Y) =ᵐ[sectorMeasure n] unshiftedKernelMultiplier m hm C hb n v :=
  boundedMultiplier_ae _ _ _ _

theorem unshiftedKernelSectorMap_tensor (n : ℕ) (γ : ElectronL2) (u : Sector n) :
    unshiftedKernelSectorMap n (tensorEmbedding volume γ u) =
      tensorEmbedding (sectorMeasure n) (SpatialInteraction.physicalSector n u) γ := by
  change (physicalSectorKernel n ((ContinuousLinearMap.toSpanSingleton ℂ u).compLp γ) : KernelSector ElectronL2 n) = _
  simpa only [ordinarySectorKernel_physicalSector] using fiberPhysicalSectorKernel_tensor n γ u

theorem unshiftedKernelMultiplier_tensor (m : ∀ n, Coordinates n → ℝ) (hm : ∀ n, Measurable (m n))
    (C : ℝ) (hb : ∀ n Y, |m n Y| ≤ C)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) Y, m n (fun i => Y (τ i)) = m n Y)
    (n : ℕ) (γ : ElectronL2) (u : Sector n) :
    unshiftedKernelMultiplier m hm C hb n (tensorEmbedding (sectorMeasure n) (SpatialInteraction.physicalSector n u) γ) =
      tensorEmbedding (sectorMeasure n) (SpatialInteraction.physicalSector n (SpatialInteraction.boundedFockSector m hm C hb hp n u)) γ := by
  apply Lp.ext
  filter_upwards [unshiftedKernelMultiplier_ae m hm C hb n
      (tensorEmbedding (sectorMeasure n) (SpatialInteraction.physicalSector n u) γ),
    tensorEmbedding_ae (sectorMeasure n) (SpatialInteraction.physicalSector n u) γ,
    SpatialInteraction.boundedFockSector_ae m hm C hb hp n u,
    tensorEmbedding_ae (sectorMeasure n) (SpatialInteraction.physicalSector n (SpatialInteraction.boundedFockSector m hm C hb hp n u)) γ]
    with Y hM hIn hPhys hOut
  calc
    _ = (m n Y:ℂ) • (tensorEmbedding (sectorMeasure n) (SpatialInteraction.physicalSector n u) γ) Y := hM.symm
    _ = (m n Y:ℂ) • ((SpatialInteraction.physicalSector n u) Y • γ) := congrArg (fun z => (m n Y:ℂ) • z) hIn
    _ = ((m n Y:ℂ) • (SpatialInteraction.physicalSector n u) Y) • γ := by simp only [smul_smul,smul_eq_mul]
    _ = (SpatialInteraction.physicalSector n (SpatialInteraction.boundedFockSector m hm C hb hp n u)) Y • γ :=
      congrArg (fun z : ℂ => z • γ) hPhys
    _ = _ := hOut.symm

theorem unshiftedKernelSectorMap_multiplier_tensor (m : ∀ n, Coordinates n → ℝ) (hm : ∀ n, Measurable (m n))
    (C : ℝ) (hb : ∀ n Y, |m n Y| ≤ C)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) Y, m n (fun i => Y (τ i)) = m n Y)
    (n : ℕ) (γ : ElectronL2) (u : Sector n) :
    unshiftedKernelSectorMap n (amplify volume (SpatialInteraction.boundedFockSector m hm C hb hp n)
      (tensorEmbedding volume γ u)) =
      unshiftedKernelMultiplier m hm C hb n (unshiftedKernelSectorMap n (tensorEmbedding volume γ u)) := by
  calc
    _ = unshiftedKernelSectorMap n (tensorEmbedding volume γ (SpatialInteraction.boundedFockSector m hm C hb hp n u)) :=
      congrArg (unshiftedKernelSectorMap n) (amplify_tensor volume (SpatialInteraction.boundedFockSector m hm C hb hp n) γ u)
    _ = tensorEmbedding (sectorMeasure n) (SpatialInteraction.physicalSector n (SpatialInteraction.boundedFockSector m hm C hb hp n u)) γ :=
      unshiftedKernelSectorMap_tensor n γ _
    _ = unshiftedKernelMultiplier m hm C hb n (tensorEmbedding (sectorMeasure n) (SpatialInteraction.physicalSector n u) γ) :=
      (unshiftedKernelMultiplier_tensor m hm C hb hp n γ u).symm
    _ = _ := congrArg (unshiftedKernelMultiplier m hm C hb n) (unshiftedKernelSectorMap_tensor n γ u).symm

/-- Exact covariance on every original electron-sector vector. Pure tensors
are an intermediate proof step discharged by the original Lp induction. -/
theorem unshiftedKernelSectorMap_multiplier (m : ∀ n, Coordinates n → ℝ) (hm : ∀ n, Measurable (m n))
    (C : ℝ) (hb : ∀ n Y, |m n Y| ≤ C)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) Y, m n (fun i => Y (τ i)) = m n Y)
    (n : ℕ) (v : ElectronSector n) :
    unshiftedKernelSectorMap n (amplify volume (SpatialInteraction.boundedFockSector m hm C hb hp n) v) =
      unshiftedKernelMultiplier m hm C hb n (unshiftedKernelSectorMap n v) := by
  let A : ElectronSector n →L[ℂ] KernelSector ElectronL2 n := (unshiftedKernelSectorMap n).comp (amplify volume (SpatialInteraction.boundedFockSector m hm C hb hp n))
  let B : ElectronSector n →L[ℂ] KernelSector ElectronL2 n := (unshiftedKernelMultiplier m hm C hb n).comp (unshiftedKernelSectorMap n)
  have ht (γ : ElectronL2) (u : Sector n) :
      A (tensorEmbedding volume γ u) = B (tensorEmbedding volume γ u) :=
    unshiftedKernelSectorMap_multiplier_tensor m hm C hb hp n γ u
  change A v = B v
  apply Lp.induction (p := 2) (μ := (volume : Measure Spatial.EuclideanSpace3)) (by norm_num)
    (fun v => A v = B v) ?_ ?_ (isClosed_eq A.continuous B.continuous) v
  · intro u S hS hSf
    change A (indicatorConstLp 2 hS hSf.ne u) = B (indicatorConstLp 2 hS hSf.ne u)
    have he : tensorEmbedding volume (indicatorConstLp 2 hS hSf.ne (1:ℂ)) u =
        indicatorConstLp 2 hS hSf.ne u := by
      rw [tensorEmbedding_apply,compLp_indicatorConst]
      simp
    calc
      _ = A (tensorEmbedding volume (indicatorConstLp 2 hS hSf.ne (1:ℂ)) u) := congrArg A he.symm
      _ = B (tensorEmbedding volume (indicatorConstLp 2 hS hSf.ne (1:ℂ)) u) := ht _ u
      _ = _ := congrArg B he
  · intro f g hfm hgm _ hf hg
    exact (A.map_add (hfm.toLp f) (hgm.toLp g)).trans
      ((congrArg₂ (fun (a b : KernelSector ElectronL2 n) => a+b) hf hg).trans
        (B.map_add (hfm.toLp f) (hgm.toLp g)).symm)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace ENNReal
namespace Spatial.Analysis
open Spatial.Bosons
variable (m : ∀ n, Coordinates n → ℝ) (hm : ∀ n, Measurable (m n))
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ n Y, |m n Y| ≤ C)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) Y, m n (fun i => Y (τ i)) = m n Y)

private theorem bochnerCoordinate_boundedFockAction (u : ElectronPhononSpace) (n : ℕ) :
    bochnerCoordinate volume Sector n ((SpatialInteraction.boundedFockAction m hm C hC hb hp).compLp u) =
      (SpatialInteraction.boundedFockSector m hm C hb hp n).compLp (bochnerCoordinate volume Sector n u) := by
  let T := SpatialInteraction.boundedFockAction m hm C hC hb hp
  let Tn := SpatialInteraction.boundedFockSector m hm C hb hp n
  apply Lp.ext
  filter_upwards [bochnerCoordinate_ae volume Sector (T.compLp u),bochnerCoordinate_ae volume Sector u,
    T.coeFn_compLp u,Tn.coeFn_compLp (bochnerCoordinate volume Sector n u)] with x hOut hIn hT hTn
  calc
    _ = (T.compLp u) x n := hOut n
    _ = T (u x) n := congrArg (fun v : BosonicFockSpace => v n) hT
    _ = Tn (u x n) := rfl
    _ = Tn (bochnerCoordinate volume Sector n u x) := congrArg Tn (hIn n).symm
    _ = _ := hTn.symm

theorem jointConfigurationKernel_boundedFockAction (u : ElectronPhononSpace) (n : ℕ) :
    jointConfigurationKernel ((SpatialInteraction.boundedFockAction m hm C hC hb hp).compLp u) n =
      unshiftedKernelMultiplier m hm C hb n (jointConfigurationKernel u n) := by
  have he : (electronBosonUnitary.symm ((SpatialInteraction.boundedFockAction m hm C hC hb hp).compLp u)) n =
      (SpatialInteraction.boundedFockSector m hm C hb hp n).compLp ((electronBosonUnitary.symm u) n) := by
    calc
      _ = bochnerCoordinate volume Sector n ((SpatialInteraction.boundedFockAction m hm C hC hb hp).compLp u) :=
        bochnerUnitary_symm_coordinate volume Sector _ n
      _ = (SpatialInteraction.boundedFockSector m hm C hb hp n).compLp (bochnerCoordinate volume Sector n u) :=
        bochnerCoordinate_boundedFockAction m hm C hC hb hp u n
      _ = _ := congrArg (fun v : ElectronSector n => (SpatialInteraction.boundedFockSector m hm C hb hp n).compLp v)
        (bochnerUnitary_symm_coordinate volume Sector u n).symm
  change unshiftedKernelSectorMap n ((electronBosonUnitary.symm ((SpatialInteraction.boundedFockAction m hm C hC hb hp).compLp u)) n) =
    unshiftedKernelMultiplier m hm C hb n (unshiftedKernelSectorMap n ((electronBosonUnitary.symm u) n))
  exact (congrArg (unshiftedKernelSectorMap n) he).trans
    (unshiftedKernelSectorMap_multiplier m hm C hb hp n ((electronBosonUnitary.symm u) n))

theorem jointConfigurationKernel_boundedFockAction_ae (u : ElectronPhononSpace) (n : ℕ) :
    (fun Y => (m n Y:ℂ) • jointConfigurationKernel u n Y) =ᵐ[sectorMeasure n]
      jointConfigurationKernel ((SpatialInteraction.boundedFockAction m hm C hC hb hp).compLp u) n := by
  rw [jointConfigurationKernel_boundedFockAction m hm C hC hb hp]
  exact unshiftedKernelMultiplier_ae m hm C hb n _

/-- The original physical multiplier expectation, now identified with the
DERIVED original configuration law. No law/expectation correspondence premise. -/
theorem jointConfigurationMeasure_boundedFockAction_expectation (u : ElectronPhononSpace) :
    (⟪u,(SpatialInteraction.boundedFockAction m hm C hC hb hp).compLp u⟫_ℂ).re =
      ∫ c, m c.1 c.2 ∂jointConfigurationMeasure u := by
  let V := (SpatialInteraction.boundedFockAction m hm C hC hb hp).compLp u
  have hf : Measurable (fun c : JointConfiguration => m c.1 c.2) :=
    jointConfiguration_measurable _ hm
  have hLaw := jointConfigurationMeasure_integral u (fun c => m c.1 c.2) hf C (fun c => hb c.1 c.2)
  rw [hLaw]
  have hsector (n : ℕ) : (⟪(electronBosonUnitary.symm u) n,(electronBosonUnitary.symm V) n⟫_ℂ).re =
      ∫ Y : Coordinates n, ‖jointConfigurationKernel u n Y‖^2*m n Y ∂sectorMeasure n := by
    have hi : ⟪jointConfigurationKernel u n,jointConfigurationKernel V n⟫_ℂ =
        ⟪(electronBosonUnitary.symm u) n,(electronBosonUnitary.symm V) n⟫_ℂ :=
      (physicalSectorKernel n).inner_map_map _ _
    rw [← hi,L2.inner_def]
    have hInt := L2.integrable_inner (𝕜 := ℂ) (jointConfigurationKernel u n) (jointConfigurationKernel V n)
    have hRe : (∫ Y : Coordinates n, (⟪jointConfigurationKernel u n Y,jointConfigurationKernel V n Y⟫_ℂ).re ∂sectorMeasure n) =
        (∫ Y : Coordinates n, ⟪jointConfigurationKernel u n Y,jointConfigurationKernel V n Y⟫_ℂ ∂sectorMeasure n).re :=
      integral_re hInt
    rw [← hRe]
    apply integral_congr_ae
    filter_upwards [jointConfigurationKernel_boundedFockAction_ae m hm C hC hb hp u n] with Y hY
    change (⟪jointConfigurationKernel u n Y,jointConfigurationKernel V n Y⟫_ℂ).re = _
    rw [← hY,inner_smul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    have hself : (⟪jointConfigurationKernel u n Y,jointConfigurationKernel u n Y⟫_ℂ).re =
        ‖jointConfigurationKernel u n Y‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
    rw [hself]
    ring
  change (⟪u,V⟫_ℂ).re = _
  rw [← (electronBosonUnitary.symm).inner_map_map u V,lp.inner_eq_tsum,
    Complex.re_tsum (lp.summable_inner (electronBosonUnitary.symm u) (electronBosonUnitary.symm V))]
  exact tsum_congr hsector

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Spatial.Analysis
open Spatial.Bosons

/-- Bounded observables are integrable for the EXISTING original fiber Born
law, whose finite mass is exactly the original ambient Fock norm squared. -/
theorem fiberConfigurationMeasure_integrable (u : BosonicFockSpace)
    (f : JointConfiguration → ℝ) (hf : Measurable f) (A : ℝ) (hb : ∀ c, |f c| ≤ A) :
    Integrable f (fiberConfigurationMeasure u) := by
  apply (integrable_const A).mono' hf.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun c => by simpa only [Real.norm_eq_abs] using hb c)

/-- Literal density formula of the original fiber law, including the actual
scalar vacuum sector, with no law/expectation correspondence premise. -/
theorem fiberConfigurationMeasure_integral (u : BosonicFockSpace)
    (f : JointConfiguration → ℝ) (hf : Measurable f) (A : ℝ) (hb : ∀ c, |f c| ≤ A) :
    (∫ c, f c ∂fiberConfigurationMeasure u)=
      ∑' n, ∫ Y : Coordinates n, ‖SpatialInteraction.physicalSector n (u n) Y‖^2*f ⟨n,Y⟩ ∂sectorMeasure n := by
  have hi := fiberConfigurationMeasure_integrable u f hf A hb
  calc
    _ = ∑' n, ∫ c, f c ∂Measure.map (Sigma.mk n : Coordinates n → JointConfiguration)
        (fiberConfigurationSectorMeasure u n) := integral_sum_measure hi
    _ = _ := tsum_congr (fun n => by
      rw [integral_map (jointConfiguration_sigmaMk_measurable n).aemeasurable hf.aestronglyMeasurable]
      exact integral_l2DensityMeasure (sectorMeasure n) (SpatialInteraction.physicalSector n (u n)) (fun Y => f ⟨n,Y⟩))

/-- The original physical Fock multiplier has exactly the squared norm given
by the original fiber Born integral; the same operator is used on full space. -/
theorem fiberConfigurationMeasure_boundedFockAction_norm_sq
    (m : ∀ n, Coordinates n → ℝ) (hm : ∀ n, Measurable (m n))
    (A : ℝ) (hA : 0 ≤ A) (hb : ∀ n Y, |m n Y| ≤ A)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) Y, m n (fun i => Y (τ i))=m n Y)
    (u : BosonicFockSpace) :
    (∫ c : JointConfiguration, (m c.1 c.2)^2 ∂fiberConfigurationMeasure u)=
      ‖SpatialInteraction.boundedFockAction m hm A hA hb hp u‖^2 := by
  let T := SpatialInteraction.boundedFockAction m hm A hA hb hp
  have hsq : ∀ c : JointConfiguration, |(m c.1 c.2)^2| ≤ A^2 := by
    intro c
    have h := (sq_le_sq₀ (abs_nonneg (m c.1 c.2)) hA).mpr (hb c.1 c.2)
    rw [abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using h
  rw [fiberConfigurationMeasure_integral u (fun c => (m c.1 c.2)^2)
    ((jointConfiguration_measurable _ hm).pow_const 2) (A^2) hsq]
  calc
    _ = ∑' n, ∫ Y : Coordinates n, ‖SpatialInteraction.physicalSector n (T u n) Y‖^2 ∂sectorMeasure n := by
      apply tsum_congr
      intro n
      apply integral_congr_ae
      filter_upwards [SpatialInteraction.boundedFockAction_ae m hm A hA hb hp u n] with Y hY
      rw [← hY,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
      ring
    _ = ∑' n, ‖T u n‖^2 := by
      apply tsum_congr
      intro n
      exact (l2_norm_sq (𝕜 := ℂ) (SpatialInteraction.physicalSector n (T u n))).symm.trans
        (congrArg (fun r : ℝ => r^2) ((SpatialInteraction.physicalSector n).norm_map (T u n)))
    _ = _ := (lp_norm_sq (T u)).symm

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- Exact squared multiplier norm against the DERIVED original Born law,
for every correlated physical vector. No normalization is required. -/
theorem jointConfigurationMeasure_boundedFockAction_norm_sq
    (m : ∀ n, Coordinates n → ℝ) (hm : ∀ n, Measurable (m n))
    (A : ℝ) (hA : 0 ≤ A) (hb : ∀ n Y, |m n Y| ≤ A)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) Y, m n (fun i => Y (τ i)) = m n Y)
    (u : ElectronPhononSpace) :
    (∫ c : JointConfiguration, (m c.1 c.2) ^ 2 ∂jointConfigurationMeasure u) =
      ‖(SpatialInteraction.boundedFockAction m hm A hA hb hp).compLp u‖ ^ 2 := by
  let T := SpatialInteraction.boundedFockAction m hm A hA hb hp
  have hsq : ∀ c : JointConfiguration, |(m c.1 c.2) ^ 2| ≤ A ^ 2 := by
    intro c
    have h := (sq_le_sq₀ (abs_nonneg (m c.1 c.2)) hA).mpr (hb c.1 c.2)
    rw [abs_of_nonneg (sq_nonneg (m c.1 c.2))]
    simpa only [sq_abs] using h
  rw [jointConfigurationMeasure_integral u (fun c => (m c.1 c.2) ^ 2)
    ((jointConfiguration_measurable _ hm).pow_const 2) (A ^ 2) hsq]
  calc
    _ = ∑' n : ℕ, ∫ Y : Coordinates n, ‖jointConfigurationKernel (T.compLp u) n Y‖ ^ 2 ∂sectorMeasure n := by
      apply tsum_congr
      intro n
      apply integral_congr_ae
      filter_upwards [jointConfigurationKernel_boundedFockAction_ae m hm A hA hb hp u n] with Y hY
      change ‖jointConfigurationKernel u n Y‖ ^ 2 * (m n Y) ^ 2 = _
      rw [← hY, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring
    _ = ∑' n : ℕ, ‖jointConfigurationKernel (T.compLp u) n‖ ^ 2 := by
      apply tsum_congr
      intro n
      exact (l2_norm_sq (𝕜 := ℂ) (jointConfigurationKernel (T.compLp u) n)).symm
    _ = _ := jointConfigurationKernel_sq_sum (T.compLp u)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- The specified original sector kernels determine a bounded configuration
multiplier uniquely, including its scalar vacuum action. Thus the full-space
and invariant fiber constructions use the same original phonon operators. -/
theorem configurationMultiplier_kernel_unique (a : ∀ n, Coordinates n → ℝ)
    (L M : BosonicFockSpace →L[ℂ] BosonicFockSpace)
    (hL : ∀ u n, ∀ᵐ Y ∂sectorMeasure n,
      SpatialInteraction.physicalSector n (L u n) Y=(a n Y:ℂ) • SpatialInteraction.physicalSector n (u n) Y)
    (hM : ∀ u n, ∀ᵐ Y ∂sectorMeasure n,
      SpatialInteraction.physicalSector n (M u n) Y=(a n Y:ℂ) • SpatialInteraction.physicalSector n (u n) Y) : L=M := by
  apply ContinuousLinearMap.ext
  intro u
  apply lp.ext
  funext n
  apply (SpatialInteraction.physicalSector n).injective
  apply Lp.ext
  filter_upwards [hL u n,hM u n] with Y hY hZ
  exact hY.trans hZ.symm

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Set
namespace Spatial.Analysis
open Spatial.Bosons

/-- Literal support of the original physical configuration kernels, including
vacuum. This is a vector condition, not a prescribed probability. -/
def JointConfigurationSupported (u : ElectronPhononSpace) (S : Set JointConfiguration) : Prop :=
  ∀ n, ∀ᵐ Y ∂sectorMeasure n, (⟨n,Y⟩ : JointConfiguration) ∉ S → jointConfigurationKernel u n Y = 0

theorem jointConfigurationKernel_smul (z : ℂ) (u : ElectronPhononSpace) (n : ℕ) :
    jointConfigurationKernel (z • u) n = z • jointConfigurationKernel u n := by
  simp only [jointConfigurationKernel,map_smul,lp.coeFn_smul,Pi.smul_apply]
  rfl

theorem jointConfigurationSupported_smul (z : ℂ) (u : ElectronPhononSpace)
    (S : Set JointConfiguration) (hu : JointConfigurationSupported u S) :
    JointConfigurationSupported (z • u) S := by
  intro n
  rw [jointConfigurationKernel_smul]
  filter_upwards [hu n,Lp.coeFn_smul z (jointConfigurationKernel u n)] with Y hY he
  intro hnot
  rw [he,Pi.smul_apply,hY hnot,smul_zero]

theorem jointConfigurationSupported_ae (u : ElectronPhononSpace)
    (S : Set JointConfiguration) (hS : MeasurableSet S) (hu : JointConfigurationSupported u S) :
    ∀ᵐ c ∂jointConfigurationMeasure u, c ∈ S := by
  apply Measure.ae_sum_iff.mpr
  intro n
  apply (ae_map_iff (jointConfiguration_sigmaMk_measurable n).aemeasurable hS).mpr
  change ∀ᵐ Y ∂l2DensityMeasure (sectorMeasure n) (jointConfigurationKernel u n),
    (⟨n,Y⟩ : JointConfiguration) ∈ S
  have hw : AEMeasurable (fun Y => ENNReal.ofReal (‖jointConfigurationKernel u n Y‖^2)) (sectorMeasure n) :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      ((Lp.aestronglyMeasurable (jointConfigurationKernel u n)).norm.aemeasurable.pow_const 2)
  apply (ae_withDensity_iff' hw).mpr
  filter_upwards [hu n] with Y hY
  intro hne
  by_contra hnot
  apply hne
  rw [hY hnot,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),ENNReal.ofReal_zero]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons
variable (a : ∀ n, Coordinates n → ℝ) (ha : ∀ n, Measurable (a n))
  (hb : ∀ n Y, |a n Y| ≤ 1)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) Y, a n (fun i => Y (τ i))=a n Y)

theorem realConfigurationMultiplier_eq_boundedFockAction :
    realConfigurationMultiplier a ha hb hp=SpatialInteraction.boundedFockAction a ha 1 zero_le_one hb hp := by
  exact configurationMultiplier_kernel_unique a _ _
    (realConfigurationMultiplier_kernel a ha hb hp)
    (fun u n => (SpatialInteraction.boundedFockAction_ae a ha 1 zero_le_one hb hp u n).symm)

theorem jointConfigurationKernel_realConfiguration (u : ElectronPhononSpace) (n : ℕ) :
    ∀ᵐ Y ∂sectorMeasure n,
      jointConfigurationKernel (amplify volume (realConfigurationMultiplier a ha hb hp) u) n Y=
        (a n Y:ℂ) • jointConfigurationKernel u n Y := by
  rw [realConfigurationMultiplier_eq_boundedFockAction a ha hb hp]
  exact (jointConfigurationKernel_boundedFockAction_ae a ha 1 zero_le_one hb hp u n).symm

theorem realConfigurationMultiplier_supported (u : ElectronPhononSpace) (S : Set JointConfiguration)
    (hs : ∀ n, ∀ᵐ Y ∂sectorMeasure n, (⟨n,Y⟩ : JointConfiguration) ∉ S → a n Y=0) :
    JointConfigurationSupported (amplify volume (realConfigurationMultiplier a ha hb hp) u) S := by
  intro n
  filter_upwards [jointConfigurationKernel_realConfiguration a ha hb hp u n,hs n] with Y hY hS
  intro hnot
  rw [hY,hS hnot,Complex.ofReal_zero,zero_smul]

theorem realConfigurationMultiplier_preserves_support (u : ElectronPhononSpace) (S : Set JointConfiguration)
    (hs : JointConfigurationSupported u S) :
    JointConfigurationSupported (amplify volume (realConfigurationMultiplier a ha hb hp) u) S := by
  intro n
  filter_upwards [jointConfigurationKernel_realConfiguration a ha hb hp u n,hs n] with Y hY hS
  intro hnot
  rw [hY,hS hnot,smul_zero]

end Spatial.Analysis

end
end
