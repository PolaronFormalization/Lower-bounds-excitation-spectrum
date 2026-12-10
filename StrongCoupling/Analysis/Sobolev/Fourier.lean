module

public import StrongCoupling.Analysis.Sobolev.Dilation
public import MathPhys.Analysis.Fourier.Physical
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Weak derivatives and the physical Fourier transform

In the physical convention the multiplier for the j-th derivative is `i kⱼ`.
The dilation in the unitary Fourier transform cancels the factor `2π` in the
Schwartz derivative formula.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory MathPhys.L2
open scoped InnerProductSpace FourierTransform LineDeriv

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 ℝ³ ℂ MeasureTheory.volume

namespace StrongCoupling.Analysis.Sobolev

/-- The physical transform on Schwartz functions, before passing to L². -/
private def scalarFourier (f : SchwartzMap ℝ³ ℂ) : SchwartzMap ℝ³ ℂ :=
  schwartzDilation (2 * Real.pi) fourierScale_pos (𝓕 f)

private theorem physicalFourier_toLp_scalar (f : SchwartzMap ℝ³ ℂ) :
    physicalFourier ℝ³ ℂ (f.toLp 2 volume) = (scalarFourier f).toLp 2 volume := by
  rw [physicalFourier, LinearIsometryEquiv.trans_apply]
  change dilation _ _ (𝓕 (f.toLp 2 volume)) = _
  rw [SchwartzMap.toLp_fourier_eq, dilation_schwartz]
  rfl

/-- The coordinate derivative identity holds pointwise for Schwartz functions. -/
private theorem scalarFourier_coordinateDerivative (j : Fin 3) (f : SchwartzMap ℝ³ ℂ) (k : ℝ³) :
    scalarFourier (∂_{axis j} f) k =
      Complex.I * (k j : ℂ) * scalarFourier f k := by
  let a : ℝ := 2 * Real.pi
  have ha : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr fourierScale_pos.ne'
  have hm : (fun p : ℝ³ => ⟪p, axis j⟫_ℝ).HasTemperateGrowth :=
    ((innerSL ℝ).flip (axis j)).hasTemperateGrowth
  have he : ⟪a⁻¹ • k, axis j⟫_ℝ = a⁻¹ * k j := by
    rw [axis, EuclideanSpace.inner_single_right]
    simp
  unfold scalarFourier
  rw [schwartzDilation_apply, schwartzDilation_apply, SchwartzMap.fourier_lineDerivOp_eq,
    smul_apply, SchwartzMap.smulLeftCLM_apply_apply hm, he]
  have hcast : (2 : ℂ) * (Real.pi : ℂ) = (a : ℂ) := by simp [a]
  rw [hcast, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv, RCLike.ofReal_eq_complex_ofReal]
  field_simp

theorem physicalFourier_coordinateDerivative_ae (j : Fin 3) (f : SchwartzMap ℝ³ ℂ) :
    physicalFourier ℝ³ ℂ ((∂_{axis j} f).toLp 2 volume) =ᵐ[volume]
      fun k => Complex.I * (k j : ℂ) * physicalFourier ℝ³ ℂ (f.toLp 2 volume) k := by
  rw [physicalFourier_toLp_scalar, physicalFourier_toLp_scalar]
  filter_upwards [(scalarFourier f).coeFn_toLp 2 volume,
    (scalarFourier (∂_{axis j} f)).coeFn_toLp 2 volume] with k hf hd
  rw [hd, hf, scalarFourier_coordinateDerivative]

/-- An L² Fourier multiplier identity gives integration by parts against compact tests. -/
theorem weak_coordinate_identity_of_fourier (j : Fin 3) (u v : L²₃)
    (h : (fun k => Complex.I * (k j : ℂ) * physicalFourier ℝ³ ℂ u k)
      =ᵐ[volume] physicalFourier ℝ³ ℂ v) :
    ∀ φ : Test, ⟪Test.toLp 2 φ, v⟫_ℂ =
      -⟪Test.toLp 2 (Test.coordinateDerivative j φ), u⟫_ℂ := by
  intro φ
  rw [← (physicalFourier ℝ³ ℂ).inner_map_map (Test.toLp 2 φ) v,
    ← (physicalFourier ℝ³ ℂ).inner_map_map _ u, L2.inner_def, L2.inner_def, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [h, physicalFourier_coordinateDerivative_ae j φ.val] with k hk hd
  change physicalFourier ℝ³ ℂ (Test.toLp 2 (Test.coordinateDerivative j φ)) k =
    Complex.I * (k j : ℂ) * physicalFourier ℝ³ ℂ (Test.toLp 2 φ) k at hd
  rw [← hk, hd, RCLike.inner_apply', RCLike.inner_apply']
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- The inverse physical transform preserves Schwartz functions. -/
private def scalarFourierInv (f : SchwartzMap ℝ³ ℂ) : SchwartzMap ℝ³ ℂ :=
  𝓕⁻ (schwartzDilation (2 * Real.pi)⁻¹ (inv_pos.mpr fourierScale_pos) f)

private theorem physicalFourier_scalarFourierInv (f : SchwartzMap ℝ³ ℂ) :
    physicalFourier ℝ³ ℂ ((scalarFourierInv f).toLp 2 volume) = f.toLp 2 volume := by
  rw [physicalFourier_toLp_scalar, scalarFourier, scalarFourierInv,
    FourierTransform.fourier_fourierInv_eq, ← dilation_schwartz, ← dilation_schwartz]
  exact dilationMap_inverse _ fourierScale_pos _

/-- Test an identity in one direction against any H¹ function.
Only the test function requires derivatives in the other two directions. -/
theorem weak_coordinate_identity_on_sobolev (j : Fin 3) (u v : L²₃)
    (h : ∀ φ : Test, ⟪Test.toLp 2 φ, v⟫_ℂ =
      -⟪Test.toLp 2 (Test.coordinateDerivative j φ), u⟫_ℂ) (g : WeakSpace 1) :
    ⟪g.val (MultiIndex.zero 1), v⟫_ℂ = -⟪g.val (firstIndex j), u⟫_ℂ := by
  refine (denseRange_ofTest 1).induction_on g (isClosed_eq
    ((coordinate 1 (MultiIndex.zero 1)).continuous.inner (continuous_const (y := v)))
    ((coordinate 1 (firstIndex j)).continuous.inner (continuous_const (y := u))).neg) ?_
  intro φ
  rw [ofTest_first_coordinate, ofTest_zeroth]
  exact h φ

/-- Compactly supported tests suffice to deduce integration by parts against
all Schwartz functions. Each Schwartz derivative belongs to L² by construction. -/
theorem weak_coordinate_identity_on_schwartz (j : Fin 3) (u v : L²₃)
    (h : ∀ φ : Test, ⟪Test.toLp 2 φ, v⟫_ℂ =
      -⟪Test.toLp 2 (Test.coordinateDerivative j φ), u⟫_ℂ) (f : SchwartzMap ℝ³ ℂ) :
    ⟪f.toLp 2 volume, v⟫_ℂ = -⟪(∂_{axis j} f).toLp 2 volume, u⟫_ℂ := by
  let d (i : Fin 3) := (∂_{axis i} f).toLp 2 volume
  let g := firstOrderOfWeakDerivatives (f.toLp 2 volume) d (fun i =>
    weak_coordinate_identity_of_fourier i _ _ (physicalFourier_coordinateDerivative_ae i f).symm)
  have hg := weak_coordinate_identity_on_sobolev j u v h g
  change ⟪firstOrderCoordinates (f.toLp 2 volume) d (MultiIndex.zero 1), v⟫_ℂ =
    -⟪firstOrderCoordinates (f.toLp 2 volume) d (firstIndex j), u⟫_ℂ at hg
  rw [firstOrderCoordinates_zero, firstOrderCoordinates_first] at hg
  exact hg

/-- The Fourier multiplier characterization of a single distributional derivative.
The momentum multiplier is initially only locally integrable. Testing against inverse
transforms of smooth compactly supported functions identifies it with the given L²
transform almost everywhere. -/
theorem weak_coordinate_identity_iff_fourier (j : Fin 3) (u v : L²₃) :
    (∀ φ : Test, ⟪Test.toLp 2 φ, v⟫_ℂ =
      -⟪Test.toLp 2 (Test.coordinateDerivative j φ), u⟫_ℂ) ↔
    (fun k => Complex.I * (k j : ℂ) * physicalFourier ℝ³ ℂ u k)
      =ᵐ[volume] physicalFourier ℝ³ ℂ v := by
  refine ⟨?_, weak_coordinate_identity_of_fourier j u v⟩
  intro h
  let U := physicalFourier ℝ³ ℂ u
  let V := physicalFourier ℝ³ ℂ v
  have hm : Continuous (fun k : ℝ³ => Complex.I * (k j : ℂ)) := by fun_prop
  refine ae_eq_of_integral_contDiff_smul_eq
    (((Lp.memLp U).locallyIntegrable (by norm_num)).continuous_mul hm)
    ((Lp.memLp V).locallyIntegrable (by norm_num)) ?_
  intro g hg hc
  let φ := Test.ofRealFunction g hg hc
  let f := scalarFourierInv φ.val
  let D := physicalFourier ℝ³ ℂ ((∂_{axis j} f).toLp 2 volume)
  have hf : physicalFourier ℝ³ ℂ (f.toLp 2 volume) = Test.toLp 2 φ :=
    physicalFourier_scalarFourierInv φ.val
  have hinner : ⟪Test.toLp 2 φ, V⟫_ℂ = -⟪D, U⟫_ℂ := by
    rw [← hf]
    unfold D U V
    rw [LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map]
    exact weak_coordinate_identity_on_schwartz j u v h f
  have hD := physicalFourier_coordinateDerivative_ae j f
  rw [hf] at hD
  calc
    _ = -⟪D, U⟫_ℂ := by
      rw [L2.inner_def, ← integral_neg]
      apply integral_congr_ae
      filter_upwards [hD, Test.toLp_ae 2 φ] with k hd hφ
      change D k = Complex.I * (k j : ℂ) * Test.toLp 2 φ k at hd
      change Test.toLp 2 φ k = (g k : ℂ) at hφ
      rw [hd, hφ, RCLike.inner_apply', RCLike.real_smul_eq_coe_smul (K := ℂ)]
      simp only [map_mul, smul_eq_mul, Complex.conj_I, Complex.conj_ofReal,
        RCLike.ofReal_eq_complex_ofReal]
      ring
    _ = ⟪Test.toLp 2 φ, V⟫_ℂ := hinner.symm
    _ = _ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [Test.toLp_ae 2 φ] with k hφ
      change Test.toLp 2 φ k = (g k : ℂ) at hφ
      rw [hφ, RCLike.inner_apply', RCLike.real_smul_eq_coe_smul (K := ℂ)]
      simp only [V, smul_eq_mul, Complex.conj_ofReal, RCLike.ofReal_eq_complex_ofReal]

end StrongCoupling.Analysis.Sobolev
