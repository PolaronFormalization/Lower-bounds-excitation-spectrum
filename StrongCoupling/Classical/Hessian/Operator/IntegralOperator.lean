module

public import Mathlib.MeasureTheory.Integral.Prod
public import StrongCoupling.Analysis.Sobolev.FourierProduct
public import StrongCoupling.Classical.Hessian.Operator.Annuli
public import StrongCoupling.Classical.Hessian.Operator.Convolution
public import StrongCoupling.Classical.Hessian.Operator.SpatialFactor

/-!
# The smoothing factor as an integral operator
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2 StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz StrongCoupling.Analysis.Spectral

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter
namespace StrongCoupling.Pekar
local notation "E" => ℝ³

private lemma phase_forward_inverse (p q x : E) :
    fourierPhase p x * fourierPhase (-x) q = fourierPhase (p - q) x := by
  have hn : fourierPhase (-x) q = fourierPhase (-q) x := by
    simp only [fourierPhase, inner_neg_right]
    rw [real_inner_comm q x]
  rw [hn, ← fourierPhase_add, sub_eq_add_neg]

lemma integrable_mul_physicalFourierInvIntegral (ψ g : E → ℂ)
    (hψ : Integrable ψ (volume : Measure E)) (hg : Integrable g (volume : Measure E)) :
    Integrable (fun x => ψ x * inverseFourierIntegral g x) (volume : Measure E) :=
  hψ.mul_bdd (inverseFourierIntegral_continuous g hg).aestronglyMeasurable
    (Eventually.of_forall (inverseFourierIntegral_norm_bound g hg))

/-- Insert the inverse integral and apply justified Fubini. No
pointwise Fourier transform of an arbitrary L² vector is used. -/
theorem fourierIntegral_mul_inverseIntegral (ψ g : E → ℂ)
    (hψ : Integrable ψ (volume : Measure E)) (hg : Integrable g (volume : Measure E)) (p : E) :
    fourierIntegral (fun x => ψ x * inverseFourierIntegral g x) p =
      (dilationAmplitude ℝ³ (2 * Real.pi) : ℂ) *
        ∫ q : E, fourierIntegral ψ (p - q) * g q := by
  let A : ℂ := (dilationAmplitude ℝ³ (2 * Real.pi) : ℂ)
  let F : E × E → ℂ := fun z => fourierPhase (p - z.2) z.1 * (ψ z.1 * g z.2)
  have hphase : Continuous (fun z : E × E => fourierPhase (p - z.2) z.1) := by
    unfold fourierPhase
    fun_prop
  have hFi : Integrable F ((volume : Measure E).prod (volume : Measure E)) := by
    exact (hψ.mul_prod hg).bdd_mul (c := 1) hphase.aestronglyMeasurable
      (Eventually.of_forall (fun z => (fourierPhase_norm (p - z.2) z.1).le))
  have hx (x : E) : fourierPhase p x * (ψ x * inverseFourierIntegral g x) =
      A * ∫ q : E, F (x, q) := by
    have hi : (∫ q : E, F (x, q)) =
        (fourierPhase p x * ψ x) * ∫ q : E, fourierPhase (-x) q * g q := by
      calc
        _ = ∫ q : E, (fourierPhase p x * ψ x) * (fourierPhase (-x) q * g q) := by
          apply integral_congr_ae
          apply Eventually.of_forall
          intro q
          dsimp only [F]
          rw [← phase_forward_inverse]
          ring
        _ = _ := integral_const_mul _ _
    rw [hi, inverseFourierIntegral]
    change fourierPhase p x * (ψ x * (A * ∫ q : E, fourierPhase (-x) q * g q)) = _
    ring
  have hq (q : E) : fourierIntegral ψ (p - q) * g q =
      A * ∫ x : E, F (x, q) := by
    have hi : (∫ x : E, F (x, q)) = (∫ x : E, fourierPhase (p - q) x * ψ x) * g q := by
      calc
        _ = ∫ x : E, (fourierPhase (p - q) x * ψ x) * g q := by
          apply integral_congr_ae
          exact Eventually.of_forall (fun x => by dsimp only [F]; ring)
        _ = _ := integral_mul_const _ _
    rw [hi, fourierIntegral]
    change (A * ∫ x : E, fourierPhase (p - q) x * ψ x) * g q = _
    ring
  change A * (∫ x : E, fourierPhase p x * (ψ x * inverseFourierIntegral g x)) = _
  simp_rw [hx, hq]
  rw [integral_const_mul, integral_const_mul]
  exact congrArg (fun z : ℂ => A * (A * z)) (integral_integral_swap hFi)

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
namespace StrongCoupling.Pekar
local notation "E" => ℝ³

/-- Momentum kernel evaluated against an annular input. -/
def hessianAnnularKernelIntegrand (ψ : E → ℂ) (η : L²₃) (p q : E) : ℂ :=
  ((dilationAmplitude ℝ³ (2 * Real.pi) : ℂ) * fourierIntegral ψ (p - q) /
    ((Real.sqrt (1 + ‖p‖ ^ 2) : ℂ) * (‖q‖ : ℂ))) *
      (physicalFourier ℝ³ ℂ) η q

private lemma annular_integrand_factor (ψ : E → ℂ) (η : L²₃) (p q : E) :
    hessianAnnularKernelIntegrand ψ η p q =
      (((Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ : ℝ) : ℂ) *
        ((dilationAmplitude ℝ³ (2 * Real.pi) : ℂ) *
          (fourierIntegral ψ (p - q) * hessianRieszInverseSymbol η q)) := by
  simp only [hessianAnnularKernelIntegrand, hessianRieszInverseSymbol,
    Complex.real_smul, Complex.ofReal_inv, div_eq_mul_inv, mul_inv]
  ring

/-- Action of the kernel on a test with an annular Fourier transform. -/
theorem hessian_annular_kernel_action (ψ : E → ℂ)
    (hψ : Integrable ψ (volume : Measure E)) (η : L²₃)
    (φ : Test) (δ : ℝ) (hδ : 0 < δ)
    (hφ : ∀ k : E, ‖k‖ < δ → φ.val k = 0)
    (hF : (physicalFourier ℝ³ ℂ) η =ᵐ[volume] (φ.val : E → ℂ)) (p : E) :
    Integrable (fun x : E => ψ x * sobolevOperator η x) (volume : Measure E) ∧
    Integrable (hessianAnnularKernelIntegrand ψ η p) (volume : Measure E) ∧
    ((Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ : ℝ) •
      fourierIntegral (fun x : E => ψ x * sobolevOperator η x) p =
        ∫ q : E, hessianAnnularKernelIntegrand ψ η p q := by
  let g := hessianRieszInverseSymbol η
  have hg : Integrable g (volume : Measure E) :=
    integrable_hessianRieszInverseSymbol_of_annular η φ δ hδ hφ hF
  have hrep := sobolevOperator_annular_ae η φ δ hδ hφ hF
  have hprod : (fun x : E => ψ x * sobolevOperator η x) =ᵐ[volume]
      (fun x => ψ x * inverseFourierIntegral g x) := by
    filter_upwards [hrep] with x hx
    exact congrArg (fun z : ℂ => ψ x * z) hx
  have hactual : Integrable (fun x : E => ψ x * sobolevOperator η x) (volume : Measure E) :=
    (integrable_mul_physicalFourierInvIntegral ψ g hψ hg).congr hprod.symm
  have hbase : Integrable (fun q : E => fourierIntegral ψ (p - q) * g q)
      (volume : Measure E) := by
    have hcont : Continuous (fun q : E => fourierIntegral ψ (p - q)) :=
      (fourierIntegral_continuous ψ hψ).comp (continuous_const.sub continuous_id)
    apply hg.bdd_mul hcont.aestronglyMeasurable
    exact Eventually.of_forall (fun q => fourierIntegral_norm_bound ψ hψ (p - q))
  have hkernel : Integrable (hessianAnnularKernelIntegrand ψ η p) (volume : Measure E) := by
    apply ((hbase.const_mul (dilationAmplitude ℝ³ (2 * Real.pi) : ℂ)).const_mul
      (((Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ : ℝ) : ℂ)).congr
    exact Eventually.of_forall (fun q => (annular_integrand_factor ψ η p q).symm)
  refine ⟨hactual, hkernel, ?_⟩
  have heq : fourierIntegral (fun x : E => ψ x * sobolevOperator η x) p =
      fourierIntegral (fun x => ψ x * inverseFourierIntegral g x) p := by
    unfold fourierIntegral
    apply congrArg (fun z : ℂ => (dilationAmplitude ℝ³ (2 * Real.pi) : ℂ) • z)
    apply integral_congr_ae
    filter_upwards [hprod] with x hx
    exact congrArg (fun z : ℂ => fourierPhase p x • z) hx
  rw [heq, fourierIntegral_mul_inverseIntegral ψ g hψ hg p, Complex.real_smul]
  simp_rw [annular_integrand_factor]
  rw [integral_const_mul, integral_const_mul]

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
namespace StrongCoupling.Pekar
local notation "E" => ℝ³

theorem hessianMomentumKernelOperator_annular_ae (ψ : E → ℂ)
    (hψ1 : Integrable ψ (volume : Measure E)) (hψ2 : MemLp ψ 2 (volume : Measure E))
    (η : L²₃) (φ : Test) (δ : ℝ) (hδ : 0 < δ)
    (hφ : ∀ k : E, ‖k‖ < δ → φ.val k = 0)
    (hF : (physicalFourier ℝ³ ℂ) η =ᵐ[volume] (φ.val : E → ℂ)) :
    hessianMomentumKernelOperator (hψ2.toLp ψ) ((physicalFourier ℝ³ ℂ) η) =ᵐ[volume]
      (fun p : E => ((Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ : ℝ) •
        fourierIntegral (fun x : E => ψ x * sobolevOperator η x) p) := by
  let ψ₂ : L²₃ := hψ2.toLp ψ
  let etaHat : L²₃ := (physicalFourier ℝ³ ℂ) η
  have hvalue := kernelImage_ae (hessianMomentumKernelClass ψ₂) etaHat
  change hessianMomentumKernelOperator ψ₂ etaHat =ᵐ[volume]
    kernelSection (hessianMomentumKernelClass ψ₂) etaHat at hvalue
  have hsections := kernelSection_congr_ae (hessianMomentumKernelClass_ae ψ₂)
    (Filter.EventuallyEq.rfl : (etaHat : E → ℂ) =ᵐ[volume] (etaHat : E → ℂ))
  have hnum := fourierIntegral_compat ψ hψ1 hψ2
  have hpoint (p : E) : kernelSection (hessianMomentumKernel ψ₂) etaHat p =
      ∫ q : E, hessianAnnularKernelIntegrand ψ η p q := by
    unfold kernelSection
    apply integral_congr_ae
    have hshift := ((volume : Measure E).measurePreserving_sub_left p).quasiMeasurePreserving.ae hnum
    filter_upwards [hshift] with q hq
    rw [hessianMomentumKernel_apply]
    change ((dilationAmplitude ℝ³ (2 * Real.pi) : ℂ) *
      (physicalFourier ℝ³ ℂ) ψ₂ (p - q) /
        ((Real.sqrt (1 + ‖p‖ ^ 2) : ℂ) * (‖q‖ : ℂ))) *
          (physicalFourier ℝ³ ℂ) η q =
      ((dilationAmplitude ℝ³ (2 * Real.pi) : ℂ) * fourierIntegral ψ (p - q) /
        ((Real.sqrt (1 + ‖p‖ ^ 2) : ℂ) * (‖q‖ : ℂ))) *
          (physicalFourier ℝ³ ℂ) η q
    exact congrArg (fun z : ℂ =>
      ((dilationAmplitude ℝ³ (2 * Real.pi) : ℂ) * z /
        ((Real.sqrt (1 + ‖p‖ ^ 2) : ℂ) * (‖q‖ : ℂ))) *
          (physicalFourier ℝ³ ℂ) η q) hq.symm
  have hrep := hvalue.trans hsections
  filter_upwards [hrep] with p hp
  exact hp.trans ((hpoint p).trans
    (hessian_annular_kernel_action ψ hψ1 η φ δ hδ hφ hF p).2.2.symm)

/-- The smoothed Fourier representative belongs to L². -/
theorem memLp_hessian_annular_smoothed_fourier (ψ : E → ℂ)
    (hψ1 : Integrable ψ (volume : Measure E)) (hψ2 : MemLp ψ 2 (volume : Measure E))
    (η : L²₃) (φ : Test) (δ : ℝ) (hδ : 0 < δ)
    (hφ : ∀ k : E, ‖k‖ < δ → φ.val k = 0)
    (hF : (physicalFourier ℝ³ ℂ) η =ᵐ[volume] (φ.val : E → ℂ)) :
    MemLp (fun p : E => ((Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ : ℝ) •
      fourierIntegral (fun x : E => ψ x * sobolevOperator η x) p) 2
        (volume : Measure E) :=
  (Lp.memLp (hessianMomentumKernelOperator (hψ2.toLp ψ) ((physicalFourier ℝ³ ℂ) η))).ae_eq
    (hessianMomentumKernelOperator_annular_ae ψ hψ1 hψ2 η φ δ hδ hφ hF)

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter Set
namespace StrongCoupling.Pekar
local notation "E" => ℝ³

private lemma hessianFourierFactor_annular_ae (ψ : E → ℂ)
    (hψ1 : Integrable ψ (volume : Measure E)) (hψ3 : MemLp ψ 3 (volume : Measure E))
    (η : L²₃) (φ : Test) (δ : ℝ) (hδ : 0 < δ)
    (hφ : ∀ k : E, ‖k‖ < δ → φ.val k = 0)
    (hF : (physicalFourier ℝ³ ℂ) η =ᵐ[volume] (φ.val : E → ℂ)) :
    hessianFourierFactor ψ hψ3 η =ᵐ[volume] (fun p : E => hessianSmoothingWeight p •
      fourierIntegral (fun x : E => ψ x * sobolevOperator η x) p) := by
  let f : E → ℂ := fun x => ψ x * sobolevOperator η x
  let v := hessianRieszProduct ψ hψ3 η
  have hv : v =ᵐ[volume] f := hessianRieszProduct_ae ψ hψ3 η
  have h2 : MemLp f 2 (volume : Measure E) := memLp_hessianRieszProduct ψ hψ3 η
  have h1 : Integrable f (volume : Measure E) :=
    (hessian_annular_kernel_action ψ hψ1 η φ δ hδ hφ hF 0).1
  have hc : h2.toLp f = v := Lp.ext (h2.coeFn_toLp.trans hv.symm)
  have hft := fourierIntegral_compat f h1 h2
  rw [hc] at hft
  have hw := hessianFourierSmoothing_ae ((physicalFourier ℝ³ ℂ) v)
  change hessianFourierFactor ψ hψ3 η =ᵐ[volume] (fun p : E => hessianSmoothingWeight p •
    (physicalFourier ℝ³ ℂ) v p) at hw
  filter_upwards [hw, hft] with p hp hfp
  exact hp.trans (congrArg (fun z : ℂ => hessianSmoothingWeight p • z) hfp.symm)

lemma hessianFourierFactor_annular_eq (ψ : E → ℂ)
    (hψ1 : Integrable ψ (volume : Measure E)) (hψ2 : MemLp ψ 2 (volume : Measure E))
    (hψ3 : MemLp ψ 3 (volume : Measure E)) (η : L²₃)
    (φ : Test) (δ : ℝ) (hδ : 0 < δ)
    (hφ : ∀ k : E, ‖k‖ < δ → φ.val k = 0)
    (hF : (physicalFourier ℝ³ ℂ) η =ᵐ[volume] (φ.val : E → ℂ)) :
    hessianFourierFactor ψ hψ3 η =
      hessianMomentumKernelOperator (hψ2.toLp ψ) ((physicalFourier ℝ³ ℂ) η) := by
  apply Lp.ext
  exact (hessianFourierFactor_annular_ae ψ hψ1 hψ3 η φ δ hδ hφ hF).trans
    (hessianMomentumKernelOperator_annular_ae ψ hψ1 hψ2 η φ δ hδ hφ hF).symm

/-- Equality of the bounded operators follows from their agreement on the dense annular core. -/
theorem hessianFourierFactor_eq_kernel (ψ : E → ℂ)
    (hψ1 : Integrable ψ (volume : Measure E)) (hψ2 : MemLp ψ 2 (volume : Measure E))
    (hψ3 : MemLp ψ 3 (volume : Measure E)) :
    hessianFourierFactor ψ hψ3 =
      (hessianMomentumKernelOperator (hψ2.toLp ψ)).comp
        ((physicalFourier ℝ³ ℂ)).toLinearIsometry.toContinuousLinearMap := by
  let L := hessianFourierFactor ψ hψ3
  let M := (hessianMomentumKernelOperator (hψ2.toLp ψ)).comp
    ((physicalFourier ℝ³ ℂ)).toLinearIsometry.toContinuousLinearMap
  have hclosed : IsClosed {η : L²₃ | L η = M η} :=
    isClosed_eq L.continuous M.continuous
  have hon : ((physicalFourier ℝ³ ℂ)) ⁻¹' annularFourierCore ⊆
      {η : L²₃ | L η = M η} := by
    intro η hη
    rcases hη with ⟨φ, δ, hδ, hzero, heq⟩
    have hF : (physicalFourier ℝ³ ℂ) η =ᵐ[volume] (φ.val : E → ℂ) := by
      rw [← heq]
      exact Test.toLp_ae 2 φ
    exact hessianFourierFactor_annular_eq ψ hψ1 hψ2 hψ3 η φ δ hδ hzero hF
  apply ContinuousLinearMap.ext
  intro η
  exact (closure_minimal hon hclosed) (dense_hessianAnnularInputCore η)

/-- The B has precisely the asserted normalized momentum kernel
under the physical unitary, on every L² vector. -/
theorem physicalFourier_hessianSpatialFactor_eq_kernel (ψ : E → ℂ)
    (hψ1 : Integrable ψ (volume : Measure E)) (hψ2 : MemLp ψ 2 (volume : Measure E))
    (hψ3 : MemLp ψ 3 (volume : Measure E)) (η : L²₃) :
    (physicalFourier ℝ³ ℂ) (hessianSpatialFactor ψ hψ3 η) =
      hessianMomentumKernelOperator (hψ2.toLp ψ) ((physicalFourier ℝ³ ℂ) η) := by
  rw [physicalFourier_hessianSpatialFactor, hessianFourierFactor_eq_kernel ψ hψ1 hψ2 hψ3]
  rfl

end StrongCoupling.Pekar

end
