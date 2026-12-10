module

public import Mathlib.MeasureTheory.Function.Holder
public import StrongCoupling.Analysis.Riesz.Duality
public import StrongCoupling.Analysis.Sobolev.FirstOrderFourier
public import StrongCoupling.Classical.Functional

/-!
# Spatial smoothing and its weighted pairing
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2 StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter
open scoped ENNReal NNReal
namespace StrongCoupling.Pekar
local notation "E" => ℝ³

local instance instHessianSpatialFactor1 : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance instHessianSpatialFactor2 : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance instHessianSpatialFactor3 : ENNReal.HolderTriple 3 6 2 := ⟨by
  have h3 : ((3 : ℝ≥0) : ℝ≥0∞) = 3 := by norm_num
  have h6 : ((6 : ℝ≥0) : ℝ≥0∞) = 6 := by norm_num
  have h2 : ((2 : ℝ≥0) : ℝ≥0∞) = 2 := by norm_num
  calc
    (3 : ℝ≥0∞)⁻¹ + (6 : ℝ≥0∞)⁻¹ =
        (((3 : ℝ≥0)⁻¹ + (6 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      simp only [ENNReal.coe_add, ENNReal.coe_inv (by norm_num : (3 : ℝ≥0) ≠ 0),
        ENNReal.coe_inv (by norm_num : (6 : ℝ≥0) ≠ 0), h3, h6]
    _ = (((2 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by congr 1; norm_num
    _ = (2 : ℝ≥0∞)⁻¹ := by rw [ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), h2]⟩

/-- The map η ↦ ψ I₁η is bounded on L² by Hölder and the Sobolev estimate. -/
def hessianRieszProduct (ψ : E → ℂ) (hψ3 : MemLp ψ 3 (volume : Measure E)) :
    L²₃ →L[ℂ] L²₃ :=
  (((ContinuousLinearMap.mul ℂ ℂ).holderL (volume : Measure E) 3 6 2) (hψ3.toLp ψ)).comp
    sobolevOperator

lemma hessianRieszProduct_ae (ψ : E → ℂ) (hψ3 : MemLp ψ 3 (volume : Measure E))
    (η : L²₃) :
    hessianRieszProduct ψ hψ3 η =ᵐ[volume] (fun x : E => ψ x * sobolevOperator η x) := by
  have hh := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2)
    (hψ3.toLp ψ) (sobolevOperator η)
  change hessianRieszProduct ψ hψ3 η =ᵐ[volume]
    (fun x : E => hψ3.toLp ψ x * sobolevOperator η x) at hh
  filter_upwards [hh, hψ3.coeFn_toLp] with x hx hψx
  exact hx.trans (congrArg (fun z : ℂ => z * sobolevOperator η x) hψx)

lemma memLp_hessianRieszProduct (ψ : E → ℂ) (hψ3 : MemLp ψ 3 (volume : Measure E))
    (η : L²₃) :
    MemLp (fun x : E => ψ x * sobolevOperator η x) 2 (volume : Measure E) :=
  (Lp.memLp (hessianRieszProduct ψ hψ3 η)).ae_eq (hessianRieszProduct_ae ψ hψ3 η)

def hessianSmoothingWeight (p : E) : ℝ := (Real.sqrt (1 + ‖p‖ ^ 2))⁻¹

lemma hessianSmoothingWeight_nonneg (p : E) : 0 ≤ hessianSmoothingWeight p :=
  inv_nonneg.mpr (Real.sqrt_nonneg _)

lemma hessianSmoothingWeight_le_one (p : E) : hessianSmoothingWeight p ≤ 1 := by
  have hs : (1 : ℝ) ≤ Real.sqrt (1 + ‖p‖ ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖p‖])
  change (Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ ≤ (1 : ℝ)
  simpa only [inv_one] using inv_anti₀ (by norm_num : (0 : ℝ) < 1) hs

lemma measurable_hessianSmoothingSymbol :
    Measurable (fun p : E => (hessianSmoothingWeight p : ℂ)) := by
  unfold hessianSmoothingWeight
  fun_prop

lemma hessianSmoothingSymbol_bound (p : E) : ‖(hessianSmoothingWeight p : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (hessianSmoothingWeight_nonneg p)]
  exact hessianSmoothingWeight_le_one p

def hessianFourierSmoothing : L²₃ →L[ℂ] L²₃ :=
  boundedMultiplier («E» := ℂ) (μ := (volume : Measure E))
    (fun p => (hessianSmoothingWeight p : ℂ)) measurable_hessianSmoothingSymbol
      (Eventually.of_forall hessianSmoothingSymbol_bound)

lemma hessianFourierSmoothing_ae (f : L²₃) :
    hessianFourierSmoothing f =ᵐ[volume] (fun p : E => hessianSmoothingWeight p • f p) := by
  have hh := boundedMultiplier_ae (fun p : E => (hessianSmoothingWeight p : ℂ))
    measurable_hessianSmoothingSymbol (Eventually.of_forall hessianSmoothingSymbol_bound) f
  filter_upwards [hh] with p hp
  exact hp.symm.trans (RCLike.real_smul_eq_coe_smul (K := ℂ) («E» := ℂ)
    (hessianSmoothingWeight p) (f p)).symm

/-- The Fourier image of the spatial factor B=(1−Δ)^(-1/2) Mψ I₁. -/
def hessianFourierFactor (ψ : E → ℂ) (hψ3 : MemLp ψ 3 (volume : Measure E)) :
    L²₃ →L[ℂ] L²₃ :=
  hessianFourierSmoothing.comp ((((physicalFourier ℝ³ ℂ)).toLinearIsometry.toContinuousLinearMap).comp
    (hessianRieszProduct ψ hψ3))

/-- The bounded spatial operator, on the one-phonon space. -/
def hessianSpatialFactor (ψ : E → ℂ) (hψ3 : MemLp ψ 3 (volume : Measure E)) :
    L²₃ →L[ℂ] L²₃ :=
  ((physicalFourier ℝ³ ℂ).symm.toLinearIsometry.toContinuousLinearMap).comp
    (hessianFourierFactor ψ hψ3)

lemma physicalFourier_hessianSpatialFactor (ψ : E → ℂ)
    (hψ3 : MemLp ψ 3 (volume : Measure E)) (η : L²₃) :
    (physicalFourier ℝ³ ℂ) (hessianSpatialFactor ψ hψ3 η) = hessianFourierFactor ψ hψ3 η := by
  change (physicalFourier ℝ³ ℂ)
    ((physicalFourier ℝ³ ℂ).symm (hessianFourierFactor ψ hψ3 η)) = _
  exact LinearIsometryEquiv.apply_symm_apply _ _

end StrongCoupling.Pekar

end

section

open MeasureTheory
open scoped InnerProductSpace
namespace StrongCoupling.Pekar
local notation "E" => ℝ³

private lemma hessian_weighted_scalar_pairing (p : E) (z w : ℂ) :
    ⟪hessianSmoothingWeight p • z,
      (polynomialWeight 1 p : ℂ) * w⟫_ℂ = ⟪z, w⟫_ℂ := by
  have hs : 0 < Real.sqrt (1 + ‖p‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hw : polynomialWeight 1 p = Real.sqrt (1 + ‖p‖ ^ 2) := by
    simp only [polynomialWeight, Nat.cast_one, Real.sqrt_eq_rpow]
  rw [hw]
  change ⟪(Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ • z,
    (Real.sqrt (1 + ‖p‖ ^ 2) : ℂ) • w⟫_ℂ = _
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_left,
    inner_smul_right]
  simp only [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    inv_mul_cancel₀ hs.ne', Complex.ofReal_one, one_mul]

/-- The Fourier smoothing factor pairs exactly with the H¹ graph. -/
theorem hessianRieszProduct_inner_eq_weighted (ψ : E → ℂ)
    (h3 : MemLp ψ 3 (volume : Measure E)) (η : L²₃)
    (g : WeakSpace 1) :
    ⟪hessianRieszProduct ψ h3 η, g.val (MultiIndex.zero 1)⟫_ℂ =
      ⟪hessianFourierFactor ψ h3 η, weightedFourierClass g⟫_ℂ := by
  rw [← ((physicalFourier ℝ³ ℂ)).inner_map_map
    (hessianRieszProduct ψ h3 η) (g.val (MultiIndex.zero 1))]
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  have hh := hessianFourierSmoothing_ae
    ((physicalFourier ℝ³ ℂ) (hessianRieszProduct ψ h3 η))
  change hessianFourierFactor ψ h3 η =ᵐ[volume]
    (fun p : E => hessianSmoothingWeight p •
      (physicalFourier ℝ³ ℂ) (hessianRieszProduct ψ h3 η) p) at hh
  filter_upwards [hh, weightedFourierClass_ae g] with p hp hg
  rw [hp, hg]
  exact (hessian_weighted_scalar_pairing p _ _).symm

/-- Plancherel and the exact order-one graph norm give the required H⁻¹ bound. -/
theorem norm_hessianRieszProduct_inner_le (ψ : E → ℂ)
    (h3 : MemLp ψ 3 (volume : Measure E)) (η : L²₃)
    (g : WeakSpace 1) :
    ‖⟪hessianRieszProduct ψ h3 η, g.val (MultiIndex.zero 1)⟫_ℂ‖ ≤
      ‖hessianSpatialFactor ψ h3 η‖ * ‖g‖ := by
  have hw : ‖weightedFourierClass g‖ = ‖g‖ := by
    nlinarith [firstOrder_weightedFourierClass_norm_sq g,
      norm_nonneg (weightedFourierClass g), norm_nonneg g]
  have hf : ‖hessianFourierFactor ψ h3 η‖ = ‖hessianSpatialFactor ψ h3 η‖ := by
    rw [← physicalFourier_hessianSpatialFactor ψ h3 η]
    exact ((physicalFourier ℝ³ ℂ)).norm_map _
  rw [hessianRieszProduct_inner_eq_weighted]
  exact (norm_inner_le_norm _ _).trans_eq (by rw [hw, hf])

end StrongCoupling.Pekar

end
