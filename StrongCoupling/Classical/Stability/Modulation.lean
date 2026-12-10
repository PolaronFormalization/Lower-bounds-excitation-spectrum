module

public import MathPhys.Analysis.Measure.Multiplier
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Mollification
public import StrongCoupling.Analysis.Sobolev.Motions
public import StrongCoupling.Classical.Functional.FieldEnergy
public import StrongCoupling.Classical.Hessian.Operator.Orthogonality
public import StrongCoupling.Classical.Stability.Gram
public import StrongCoupling.Classical.Stability.OrbitDerivatives

/-!
# The modulation equations and their linearization
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz StrongCoupling.Pekar

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open scoped InnerProductSpace Topology
namespace StrongCoupling.Pekar

def modulationPairing (u : L²₃) : WeakSpace 1 →L[ℝ] ℝ :=
  (Complex.reCLM.comp ((innerSL ℂ u).restrictScalars ℝ)).comp
    ((coordinate 1 (MultiIndex.zero 1)).restrictScalars ℝ)

@[simp] lemma modulationPairing_apply (u : L²₃) (g : WeakSpace 1) :
    modulationPairing u g = (⟪u, g.val (MultiIndex.zero 1)⟫_ℂ).re := rfl

def modulationComponent (u : L²₃) (i : Option (Fin 3))
    (y : ℝ × ℝ³) : ℝ :=
  modulationPairing u (orbitAction y (orbitGenerator i))

/-- The four-component real Euclidean modulation map. -/
def modulationMap (u : L²₃)
    (y : ℝ × ℝ³) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun i => modulationComponent u (Fin.cases none some i) y)

/-- Applying the kth phase/spatial generator to the ith orbit vector. -/
def modulationGeneratorDerivative (i k : Option (Fin 3)) : WeakSpace 1 :=
  match k with
  | none => Complex.I • orbitGenerator i
  | some l => match i with
    | none => Complex.I • orbitSpatialGenerator l
    | some j => orbitSecondSpatialGenerator j l

lemma continuous_modulationComponent (u : L²₃) (i : Option (Fin 3)) :
    Continuous (modulationComponent u i) :=
  (modulationPairing u).continuous.comp (continuous_orbitGenerator_orbit i)

theorem modulationComponent_phase_hasDerivAt (u : L²₃)
    (i : Option (Fin 3)) (θ : ℝ) (a : ℝ³) :
    HasDerivAt (fun t : ℝ => modulationComponent u i (t, a))
      (modulationPairing u (orbitAction (θ, a)
        (modulationGeneratorDerivative i none))) θ := by
  have hd := orbitAction_phase_hasDerivAt (orbitGenerator i) a θ
  have h := (modulationPairing u).hasFDerivAt.comp_hasDerivAt θ hd
  exact h

theorem modulationComponent_spatial_hasDerivAt (u : L²₃)
    (i : Option (Fin 3)) (k : Fin 3) (θ : ℝ) (a : ℝ³) :
    HasDerivAt (fun t : ℝ => modulationComponent u i
      (θ, a + t • axis k))
      (modulationPairing u (orbitAction (θ, a)
        (modulationGeneratorDerivative i (some k)))) 0 := by
  have hd : HasDerivAt (fun t : ℝ => orbitAction
      (θ, a + t • axis k) (orbitGenerator i))
      (orbitAction (θ, a) (modulationGeneratorDerivative i (some k))) 0 := by
    cases i with
    | none => exact orbitGenerator_phase_spatial_hasDerivAt k θ a
    | some j => exact orbitSecondSpatialGenerator_hasDerivAt j k θ a
  have h := (modulationPairing u).hasFDerivAt.comp_hasDerivAt 0 hd
  exact h

lemma continuous_modulation_derivative (u : L²₃)
    (i k : Option (Fin 3)) :
    Continuous (fun y : ℝ × ℝ³ => modulationPairing u
      (orbitAction y (modulationGeneratorDerivative i k))) :=
  (modulationPairing u).continuous.comp (continuous_orbitAction_orbit _)

lemma modulationComponent_reference_zero (i : Option (Fin 3)) :
    modulationComponent (centeredMinimizer.val (MultiIndex.zero 1)) i (0, 0) = 0 := by
  change (⟪centeredMinimizer.val (MultiIndex.zero 1),
    (orbitAction (0, 0) (orbitGenerator i)).val (MultiIndex.zero 1)⟫_ℂ).re = 0
  simp only [orbitAction, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    one_smul, translate_zero]
  exact modulation_reference_orthogonality i

end StrongCoupling.Pekar

end

section

open scoped InnerProductSpace
namespace StrongCoupling.Pekar

def modulationAxisPath (k : Option (Fin 3)) (t : ℝ) : ℝ × ℝ³ :=
  match k with
  | none => (t, 0)
  | some j => (0, t • axis j)

@[simp] lemma modulationAxisPath_zero (k : Option (Fin 3)) :
    modulationAxisPath k 0 = (0, 0) := by
  cases k <;> simp [modulationAxisPath]

@[simp] lemma orbitAction_zero (u : WeakSpace 1) :
    orbitAction (0, 0) u = u := by
  simp only [orbitAction, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    one_smul, translate_zero]

lemma modulation_reference_axis_hasDerivAt (k : Option (Fin 3)) :
    HasDerivAt (fun t : ℝ => orbitAction (modulationAxisPath k t)
      centeredMinimizer) (orbitGenerator k) 0 := by
  cases k with
  | none =>
    simpa only [modulationAxisPath, orbitAction_zero, orbitGenerator] using
      orbitGenerator_phase_hasDerivAt 0 0
  | some j =>
    simpa only [modulationAxisPath, zero_add, orbitAction_zero] using
      orbitGenerator_spatial_hasDerivAt j 0 0

lemma modulation_generator_axis_hasDerivAt (i k : Option (Fin 3)) :
    HasDerivAt (fun t : ℝ => orbitAction (modulationAxisPath k t)
      (orbitGenerator i)) (modulationGeneratorDerivative i k) 0 := by
  cases k with
  | none =>
    simpa only [modulationAxisPath, orbitAction_zero,
      modulationGeneratorDerivative] using
      orbitAction_phase_hasDerivAt (orbitGenerator i) 0 0
  | some k =>
    cases i with
    | none =>
      simpa only [modulationAxisPath, zero_add, orbitAction_zero,
        modulationGeneratorDerivative] using
        orbitGenerator_phase_spatial_hasDerivAt k 0 0
    | some j =>
      simpa only [modulationAxisPath, zero_add, orbitAction_zero,
        orbitGenerator, modulationGeneratorDerivative] using
        orbitSecondSpatialGenerator_hasDerivAt j k 0 0

/-- The exact real derivative entry is minus the real Gram
entry. No skew-generator identity is assumed. -/
theorem modulation_reference_linearization (i k : Option (Fin 3)) :
    modulationPairing
      (centeredMinimizer.val (MultiIndex.zero 1))
      (modulationGeneratorDerivative i k) =
        -(⟪(orbitGenerator k).val (MultiIndex.zero 1),
          (orbitGenerator i).val (MultiIndex.zero 1)⟫_ℂ).re := by
  let L : WeakSpace 1 →L[ℝ] L²₃ :=
    (coordinate 1 (MultiIndex.zero 1)).restrictScalars ℝ
  have hp := L.hasFDerivAt.comp_hasDerivAt 0
    (modulation_reference_axis_hasDerivAt k)
  have hq := L.hasFDerivAt.comp_hasDerivAt 0
    (modulation_generator_axis_hasDerivAt i k)
  change HasDerivAt (fun t : ℝ => (orbitAction (modulationAxisPath k t)
    centeredMinimizer).val (MultiIndex.zero 1))
    ((orbitGenerator k).val (MultiIndex.zero 1)) 0 at hp
  change HasDerivAt (fun t : ℝ => (orbitAction (modulationAxisPath k t)
    (orbitGenerator i)).val (MultiIndex.zero 1))
    ((modulationGeneratorDerivative i k).val (MultiIndex.zero 1)) 0 at hq
  have hd := hp.inner ℂ hq
  simp only [modulationAxisPath_zero, orbitAction_zero] at hd
  have hfun : (fun t : ℝ =>
      ⟪(orbitAction (modulationAxisPath k t) centeredMinimizer).val
          (MultiIndex.zero 1),
        (orbitAction (modulationAxisPath k t) (orbitGenerator i)).val
          (MultiIndex.zero 1)⟫_ℂ) =
      (fun _ : ℝ => ⟪centeredMinimizer.val (MultiIndex.zero 1),
        (orbitGenerator i).val (MultiIndex.zero 1)⟫_ℂ) := by
    funext t
    exact orbitAction_zeroth_inner _ _ _
  rw [hfun] at hd
  have hz := hd.unique (hasDerivAt_const (0 : ℝ)
    ⟪centeredMinimizer.val (MultiIndex.zero 1),
      (orbitGenerator i).val (MultiIndex.zero 1)⟫_ℂ)
  have hr := congrArg Complex.re hz
  change (⟪centeredMinimizer.val (MultiIndex.zero 1),
    (modulationGeneratorDerivative i k).val (MultiIndex.zero 1)⟫_ℂ +
    ⟪(orbitGenerator k).val (MultiIndex.zero 1),
      (orbitGenerator i).val (MultiIndex.zero 1)⟫_ℂ).re = 0 at hr
  rw [Complex.add_re] at hr
  change (⟪centeredMinimizer.val (MultiIndex.zero 1),
    (modulationGeneratorDerivative i k).val (MultiIndex.zero 1)⟫_ℂ).re = _
  linarith

end StrongCoupling.Pekar

end

section

open scoped InnerProductSpace
namespace StrongCoupling.Pekar

def modulationInputBound : ℝ := Real.sqrt (∑ i : Fin 4, ‖orbitGramVector i‖ ^ 2)

lemma modulationInputBound_nonneg : 0 ≤ modulationInputBound := Real.sqrt_nonneg _

lemma orbitAction_zeroth_norm (y : ℝ × ℝ³)
    (u : WeakSpace 1) :
    ‖(orbitAction y u).val (MultiIndex.zero 1)‖ =
      ‖u.val (MultiIndex.zero 1)‖ := by
  change ‖Complex.exp ((y.1 : ℂ) * Complex.I) •
    lpTranslation 2 y.2 (u.val (MultiIndex.zero 1))‖ = _
  rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, (lpTranslation 2 y.2).norm_map]

theorem modulationMap_input_bound (u v : L²₃)
    (y : ℝ × ℝ³) :
    ‖modulationMap u y - modulationMap v y‖ ≤ modulationInputBound * ‖u - v‖ := by
  have hc (i : Fin 4) :
      (modulationMap u y - modulationMap v y) i =
        (⟪u - v, (orbitAction y (orbitGenerator (Fin.cases none some i))).val
          (MultiIndex.zero 1)⟫_ℂ).re := by
    change (⟪u, (orbitAction y (orbitGenerator (Fin.cases none some i))).val
      (MultiIndex.zero 1)⟫_ℂ).re -
      (⟪v, (orbitAction y (orbitGenerator (Fin.cases none some i))).val
        (MultiIndex.zero 1)⟫_ℂ).re = _
    rw [inner_sub_left, Complex.sub_re]
  have hb (i : Fin 4) : ‖(modulationMap u y - modulationMap v y) i‖ ≤
      ‖u - v‖ * ‖orbitGramVector i‖ := by
    rw [hc, Real.norm_eq_abs]
    calc
      _ ≤ ‖⟪u - v, (orbitAction y
          (orbitGenerator (Fin.cases none some i))).val (MultiIndex.zero 1)⟫_ℂ‖ :=
        Complex.abs_re_le_norm _
      _ ≤ ‖u - v‖ * ‖(orbitAction y
          (orbitGenerator (Fin.cases none some i))).val (MultiIndex.zero 1)‖ :=
        norm_inner_le_norm _ _
      _ = _ := by rw [orbitAction_zeroth_norm]; rfl
  have hs : ‖modulationMap u y - modulationMap v y‖ ^ 2 ≤
      (modulationInputBound * ‖u - v‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 4 => ℝ), mul_pow]
    have hL : modulationInputBound ^ 2 = ∑ i : Fin 4, ‖orbitGramVector i‖ ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))
    rw [hL, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    have h := pow_le_pow_left₀ (norm_nonneg _) (hb i) 2
    simpa only [mul_pow, mul_comm] using h
  exact (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg modulationInputBound_nonneg (norm_nonneg _))).mp hs

lemma modulationMap_reference_zero :
    modulationMap (centeredMinimizer.val (MultiIndex.zero 1)) (0, 0) = 0 := by
  have hz : (fun i : Option (Fin 3) => modulationComponent
      (centeredMinimizer.val (MultiIndex.zero 1)) i (0, 0)) =
      (fun _ : Option (Fin 3) => (0 : ℝ)) := by
    funext i
    exact modulationComponent_reference_zero i
  have he := congrArg (fun f : Option (Fin 3) → ℝ =>
    WithLp.toLp 2 (fun i : Fin 4 => f (Fin.cases none some i))) hz
  exact he

theorem modulationMap_reference_input_bound (u : L²₃) :
    ‖modulationMap u (0, 0)‖ ≤ modulationInputBound *
      ‖u - centeredMinimizer.val (MultiIndex.zero 1)‖ := by
  have h := modulationMap_input_bound u
    (centeredMinimizer.val (MultiIndex.zero 1)) (0, 0)
  rw [modulationMap_reference_zero, sub_zero] at h
  exact h

end StrongCoupling.Pekar

end
