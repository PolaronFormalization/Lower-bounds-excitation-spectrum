module

public import MathPhys.Analysis.Measure.Dilation
public import StrongCoupling.Analysis.Sobolev.Core
public import StrongCoupling.Analysis.Sobolev.WeakGraph
public import StrongCoupling.Analysis.Sobolev.FirstOrder

/-!
# Dilation of H¹ functions

The unitary L² dilation of PolaronLibrary acts by `a^(-3/2) u(x/a)`. Its lift to H¹
preserves mass and scales each first derivative by an extra factor of `a⁻¹`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

open MeasureTheory Filter
open scoped Topology
namespace StrongCoupling.Analysis.Sobolev

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def spatialScale (a : ℝ) (ha : a ≠ 0) : ℝ³ ≃L[ℝ] ℝ³ :=
  ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℝ³) (Units.mk0 a ha)

lemma spatialScale_apply (a : ℝ) (ha : a ≠ 0) (p : ℝ³) : spatialScale a ha p = a • p := rfl

def schwartzDilation (a : ℝ) (ha : 0 < a) (f : SchwartzMap ℝ³ H) : SchwartzMap ℝ³ H :=
  (dilationAmplitude ℝ³ a : ℂ) •
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (spatialScale a⁻¹ (inv_ne_zero (ne_of_gt ha)))) f

lemma schwartzDilation_apply (a : ℝ) (ha : 0 < a) (f : SchwartzMap ℝ³ H) (p : ℝ³) :
    schwartzDilation a ha f p = (dilationAmplitude ℝ³ a : ℂ) • f (a⁻¹ • p) := rfl

lemma dilation_schwartz (a : ℝ) (ha : 0 < a) (f : SchwartzMap ℝ³ H) :
    dilation a ha (f.toLp 2) = (schwartzDilation a ha f).toLp 2 := by
  apply Lp.ext
  have hq := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ³) (inv_ne_zero (ne_of_gt ha))
  filter_upwards [dilationMap_ae a ha (f.toLp 2),hq.ae (f.coeFn_toLp 2 (volume : Measure ℝ³)),
    (schwartzDilation a ha f).coeFn_toLp 2 (volume : Measure ℝ³)] with p hd hf hs
  change dilationMap a ha (f.toLp 2) p = _
  rw [hd,hs]
  change (dilationAmplitude ℝ³ a : ℂ) • (f.toLp 2 (volume : Measure ℝ³)) (a⁻¹ • p) = _
  rw [hf]
  rfl

end

def Test.dilate (a : ℝ) (ha : 0 < a) (φ : Test) :
    Test :=
  ⟨schwartzDilation a ha φ.val, by
    change HasCompactSupport (fun x => (dilationAmplitude ℝ³ a : ℂ) • φ.val (a⁻¹ • x))
    exact (φ.property.comp_homeomorph
      (spatialScale a⁻¹ (inv_ne_zero ha.ne')).toHomeomorph).comp_left
        (g := fun z : ℂ => (dilationAmplitude ℝ³ a : ℂ) • z) (by simp)⟩

@[simp] lemma Test.dilate_apply (a : ℝ) (ha : 0 < a)
    (φ : Test) (x : ℝ³) :
    (φ.dilate a ha).val x = (dilationAmplitude ℝ³ a : ℂ) • φ.val (a⁻¹ • x) := rfl

lemma Test.toLp_dilate (a : ℝ) (ha : 0 < a) (φ : Test) :
    Test.toLp 2 (φ.dilate a ha) =
      dilation a ha (Test.toLp 2 φ) := by
  exact (dilation_schwartz a ha φ.val).symm

lemma Test.coordinateDerivative_dilate_apply
    (a : ℝ) (ha : 0 < a) (φ : Test) (j : Fin 3)
    (x : ℝ³) :
    (Test.coordinateDerivative j (φ.dilate a ha)).val x =
      a⁻¹ • ((dilationAmplitude ℝ³ a : ℂ) •
        (Test.coordinateDerivative j φ).val (a⁻¹ • x)) := by
  let L := (spatialScale a⁻¹ (inv_ne_zero ha.ne')).toContinuousLinearMap
  have hc := (φ.val.differentiableAt.hasFDerivAt.comp x L.hasFDerivAt).const_smul
    (dilationAmplitude ℝ³ a : ℂ)
  have he := congrArg (fun T : ℝ³ →L[ℝ] ℂ => T (axis j)) hc.fderiv
  change fderiv ℝ (fun y => (dilationAmplitude ℝ³ a : ℂ) • φ.val (a⁻¹ • y)) x (axis j) =
    (dilationAmplitude ℝ³ a : ℂ) •
      (fderiv ℝ φ.val (a⁻¹ • x)) (a⁻¹ • axis j) at he
  change fderiv ℝ (fun y => (dilationAmplitude ℝ³ a : ℂ) • φ.val (a⁻¹ • y)) x (axis j) = _
  rw [he]
  rw [map_smul, smul_comm]
  rfl

lemma Test.toLp_coordinateDerivative_dilate
    (a : ℝ) (ha : 0 < a) (φ : Test) (j : Fin 3) :
    Test.toLp 2 (Test.coordinateDerivative j (φ.dilate a ha)) =
      a⁻¹ • dilation a ha
        (Test.toLp 2 (Test.coordinateDerivative j φ)) := by
  apply Lp.ext
  have hp := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ³)
    (inv_ne_zero ha.ne')).ae
      (Test.toLp_ae 2 (Test.coordinateDerivative j φ))
  filter_upwards [Test.toLp_ae 2
      (Test.coordinateDerivative j (φ.dilate a ha)), hp,
    dilationMap_ae a ha (Test.toLp 2 (Test.coordinateDerivative j φ)),
    Lp.coeFn_smul a⁻¹ (dilation a ha
      (Test.toLp 2 (Test.coordinateDerivative j φ)))]
      with x hd hp hs hm
  rw [hd, hm]
  change (Test.coordinateDerivative j (φ.dilate a ha)).val x =
    a⁻¹ • dilationMap a ha (Test.toLp 2
      (Test.coordinateDerivative j φ)) x
  rw [hs]
  change (Test.coordinateDerivative j (φ.dilate a ha)).val x =
    a⁻¹ • ((dilationAmplitude ℝ³ a : ℂ) •
      Test.toLp 2 (Test.coordinateDerivative j φ) (a⁻¹ • x))
  rw [hp]
  exact Test.coordinateDerivative_dilate_apply a ha φ j x

/-- Scaled value and first derivatives in the ambient Hilbert product. -/
def dilationCoordinates (a : ℝ) (ha : 0 < a) (g : WeakSpace 1) :
    Ambient 1 :=
  firstOrderCoordinates (dilation a ha (g.val (MultiIndex.zero 1)))
    (fun j => a⁻¹ • dilation a ha (g.val (firstIndex j)))

lemma dilationCoordinates_mem (a : ℝ) (ha : 0 < a) (g : WeakSpace 1) :
    dilationCoordinates a ha g ∈ weakGraph 1 := by
  obtain ⟨_, _, φ, _, _, _, ht⟩ := exists_test_approximation 1 g
  have hv (β : MultiIndex 1) :
      Tendsto (fun k => (ofTest 1 ((φ k).dilate a ha)).val β) atTop
        (𝓝 (dilationCoordinates a ha g β)) := by
    obtain ⟨o, rfl⟩ := firstOrderIndexEquiv.surjective β
    cases o with
    | none =>
      change Tendsto (fun k => (ofTest 1 ((φ k).dilate a ha)).val
        (MultiIndex.zero 1)) atTop (𝓝 (dilationCoordinates a ha g (MultiIndex.zero 1)))
      have hc := ((coordinate 1 (MultiIndex.zero 1)).continuous.tendsto g).comp ht
      have hd := ((dilation a ha (H := ℂ)).continuous.tendsto _).comp hc
      change Tendsto (fun k => dilation a ha
        ((ofTest 1 (φ k)).val (MultiIndex.zero 1))) atTop
          (𝓝 (dilation a ha (g.val (MultiIndex.zero 1)))) at hd
      simpa only [Function.comp_def, ofTest_zeroth, Test.toLp_dilate,
        dilationCoordinates, firstOrderCoordinates_zero] using hd
    | some j =>
      change Tendsto (fun k => (ofTest 1 ((φ k).dilate a ha)).val
        (firstIndex j)) atTop (𝓝 (dilationCoordinates a ha g (firstIndex j)))
      have hc := ((coordinate 1 (firstIndex j)).continuous.tendsto g).comp ht
      have hd := (((dilation a ha (H := ℂ)).continuous.tendsto _).comp hc).const_smul a⁻¹
      change Tendsto (fun k => a⁻¹ • dilation a ha
        ((ofTest 1 (φ k)).val (firstIndex j))) atTop
          (𝓝 (a⁻¹ • dilation a ha (g.val (firstIndex j)))) at hd
      simpa only [Function.comp_def, ofTest_first_coordinate,
        Test.toLp_coordinateDerivative_dilate, dilationCoordinates,
        firstOrderCoordinates_first] using hd
  obtain ⟨f, hf, _⟩ := exists_weakSpace_coordinate_limit
    (fun k => ofTest 1 ((φ k).dilate a ha))
    (fun β => dilationCoordinates a ha g β) hv
  have he : f.val = dilationCoordinates a ha g := by
    apply WithLp.ofLp_injective 2
    funext β
    exact hf β
  rw [← he]
  exact f.property

/-- Lift the mass-preserving spatial dilation to H¹. -/
def dilate (a : ℝ) (ha : 0 < a) (g : WeakSpace 1) : WeakSpace 1 :=
  ⟨dilationCoordinates a ha g, dilationCoordinates_mem a ha g⟩

@[simp] lemma dilate_zeroth (a : ℝ) (ha : 0 < a) (g : WeakSpace 1) :
    (dilate a ha g).val (MultiIndex.zero 1) =
      dilation a ha (g.val (MultiIndex.zero 1)) :=
  firstOrderCoordinates_zero _ _

@[simp] lemma dilate_first (a : ℝ) (ha : 0 < a) (g : WeakSpace 1) (j : Fin 3) :
    (dilate a ha g).val (firstIndex j) =
      a⁻¹ • dilation a ha (g.val (firstIndex j)) :=
  firstOrderCoordinates_first _ _ j

lemma dilate_mass (a : ℝ) (ha : 0 < a) (g : WeakSpace 1) :
    ‖(dilate a ha g).val (MultiIndex.zero 1)‖ =
      ‖g.val (MultiIndex.zero 1)‖ := by
  rw [dilate_zeroth, (dilation a ha).norm_map]

lemma dilate_compactTest (a : ℝ) (ha : 0 < a) (φ : Test) :
    dilate a ha (ofTest 1 φ) =
      ofTest 1 (φ.dilate a ha) := by
  apply weakSpace_zeroth_injective 1
  change (dilate a ha (ofTest 1 φ)).val (MultiIndex.zero 1) =
    (ofTest 1 (φ.dilate a ha)).val (MultiIndex.zero 1)
  rw [dilate_zeroth, ofTest_zeroth, ofTest_zeroth]
  exact (Test.toLp_dilate a ha φ).symm

lemma Test.norm_toLp_dilate (a : ℝ) (ha : 0 < a) (φ : Test) :
    ‖Test.toLp 2 (φ.dilate a ha)‖ = ‖Test.toLp 2 φ‖ := by
  rw [toLp_dilate, (dilation a ha).norm_map]

lemma Test.dilate_gradient_energy (a : ℝ) (ha : 0 < a) (φ : Test) :
    (∑ j : Fin 3, ‖Test.toLp 2
      (Test.coordinateDerivative j (φ.dilate a ha))‖ ^ 2) =
      (a⁻¹) ^ 2 * ∑ j : Fin 3, ‖Test.toLp 2
        (Test.coordinateDerivative j φ)‖ ^ 2 := by
  simp only [toLp_coordinateDerivative_dilate, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr ha.le), LinearIsometryEquiv.norm_map, mul_pow, Finset.mul_sum]

theorem dilate_gradient_energy (a : ℝ) (ha : 0 < a) (g : WeakSpace 1) :
    (∑ j : Fin 3, ‖(dilate a ha g).val (firstIndex j)‖ ^ 2) =
      (a⁻¹) ^ 2 * ∑ j : Fin 3, ‖g.val (firstIndex j)‖ ^ 2 := by
  simp only [dilate_first, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le),
    LinearIsometryEquiv.norm_map, mul_pow, Finset.mul_sum]

theorem dilate_inverse (a : ℝ) (ha : 0 < a) (g : WeakSpace 1) :
    dilate a ha (dilate a⁻¹ (inv_pos.mpr ha) g) = g := by
  apply weakSpace_zeroth_injective 1
  simp only [dilate_zeroth]
  exact dilationMap_inverse a ha _

theorem dilate_inverse_right (a : ℝ) (ha : 0 < a) (g : WeakSpace 1) :
    dilate a⁻¹ (inv_pos.mpr ha) (dilate a ha g) = g := by
  simpa only [inv_inv] using dilate_inverse a⁻¹ (inv_pos.mpr ha) g

theorem gradientNorm_dilate_sq (a : ℝ) (ha : 0 < a) (u : WeakSpace 1) :
    gradientNorm (dilate a ha u) ^ 2 = (a⁻¹) ^ 2 * gradientNorm u ^ 2 := by
  unfold gradientNorm
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),
    Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  exact dilate_gradient_energy a ha u

theorem gradientNorm_dilate (a : ℝ) (ha : 0 < a) (u : WeakSpace 1) :
    gradientNorm (dilate a ha u) = a⁻¹ * gradientNorm u := by
  apply (sq_eq_sq₀ (gradientNorm_nonneg _) (mul_nonneg (by positivity) (gradientNorm_nonneg _))).mp
  rw [gradientNorm_dilate_sq, mul_pow]

end StrongCoupling.Analysis.Sobolev
