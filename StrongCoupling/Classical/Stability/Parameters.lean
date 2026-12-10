module

public import MathPhys.Analysis.Measure.Multiplier
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Motions
public import StrongCoupling.Classical.Functional.FieldEnergy
public import StrongCoupling.Classical.Stability.Modulation

/-!
# Joint differentiation in the phase and translation variables
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz StrongCoupling.Pekar

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open scoped Topology
open ContinuousLinearMap
namespace StrongCoupling.Pekar

private lemma modulation_phase_hasDerivAt (θ : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
      (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) θ := by
  have hp := scalarLinePhase_hasDerivAt (-1) θ
  have he : scalarLinePhase (-1) =
      (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) := by
    funext t
    simp only [scalarLinePhase, neg_neg, one_mul]
  rw [he] at hp
  simpa only [phaseLineCoefficient, neg_neg, Complex.ofReal_one, one_mul] using hp

def modulationSpatialDerivative (i : Option (Fin 3)) (a : ℝ³) :
    ℝ³ →L[ℝ] WeakSpace 1 :=
  axisDerivativeCLM (fun j => orbitAction (0, a)
    (modulationGeneratorDerivative i (some j)))

lemma modulation_generator_spatial_hasFDerivAt (i : Option (Fin 3))
    (a : ℝ³) :
    HasFDerivAt (fun x : ℝ³ => orbitAction (0, x) (orbitGenerator i))
      (modulationSpatialDerivative i a) a := by
  refine axisDerivative_hasFDerivAt
    (f := fun x : ℝ³ => orbitAction (0, x) (orbitGenerator i))
    (d := fun j (x : ℝ³) => orbitAction (0, x)
      (modulationGeneratorDerivative i (some j))) ?_ ?_ a
  · intro j x
    cases i with
    | none => exact orbitGenerator_phase_spatial_hasDerivAt j 0 x
    | some k => exact orbitSecondSpatialGenerator_hasDerivAt k j 0 x
  · intro j
    exact (continuous_orbitAction_orbit (modulationGeneratorDerivative i (some j))).comp
      (continuous_const.prodMk continuous_id)

def modulationOrbitJointDerivative (i : Option (Fin 3))
    (y : ℝ × ℝ³) :
    (ℝ × ℝ³) →L[ℝ] WeakSpace 1 :=
  Complex.exp ((y.1 : ℂ) * Complex.I) •
      ((modulationSpatialDerivative i y.2).comp (snd ℝ ℝ ℝ³)) +
    ((toSpanSingleton ℝ (Complex.exp ((y.1 : ℂ) * Complex.I) * Complex.I)).comp
      (fst ℝ ℝ ℝ³)).smulRight
        (orbitAction (0, y.2) (orbitGenerator i))

theorem modulation_generator_joint_hasFDerivAt (i : Option (Fin 3))
    (y : ℝ × ℝ³) :
    HasFDerivAt (fun z : ℝ × ℝ³ => orbitAction z (orbitGenerator i))
      (modulationOrbitJointDerivative i y) y := by
  have hc := (modulation_phase_hasDerivAt y.1).hasFDerivAt.comp y
    (hasFDerivAt_fst : HasFDerivAt Prod.fst (fst ℝ ℝ ℝ³) y)
  have ht := (modulation_generator_spatial_hasFDerivAt i y.2).comp y
    (hasFDerivAt_snd : HasFDerivAt Prod.snd (snd ℝ ℝ ℝ³) y)
  have hd := hc.smul ht
  have he : ((fun z : ℝ × ℝ³ => Complex.exp ((z.1 : ℂ) * Complex.I)) •
      (fun z : ℝ × ℝ³ => orbitAction (0, z.2) (orbitGenerator i))) =
      (fun z : ℝ × ℝ³ => orbitAction z (orbitGenerator i)) := by
    funext z
    change Complex.exp ((z.1 : ℂ) * Complex.I) •
      orbitAction (0, z.2) (orbitGenerator i) =
        orbitAction z (orbitGenerator i)
    simp only [orbitAction, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, one_smul]
  change HasFDerivAt
    ((fun z : ℝ × ℝ³ => Complex.exp ((z.1 : ℂ) * Complex.I)) •
      (fun z : ℝ × ℝ³ => orbitAction (0, z.2) (orbitGenerator i)))
    (modulationOrbitJointDerivative i y) y at hd
  rw [he] at hd
  exact hd

def modulationComponentJointDerivative (u : L²₃)
    (i : Option (Fin 3)) (y : ℝ × ℝ³) :
    (ℝ × ℝ³) →L[ℝ] ℝ :=
  (modulationPairing u).comp (modulationOrbitJointDerivative i y)

theorem modulationComponent_joint_hasFDerivAt (u : L²₃)
    (i : Option (Fin 3)) (y : ℝ × ℝ³) :
    HasFDerivAt (modulationComponent u i)
      (modulationComponentJointDerivative u i y) y :=
  (modulationPairing u).hasFDerivAt.comp y
    (modulation_generator_joint_hasFDerivAt i y)

def modulationFourCoordinates :
    (Option (Fin 3) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi (fun i : Fin 4 =>
      ContinuousLinearMap.proj (Fin.cases none some i)))

def modulationJointDerivative (u : L²₃)
    (y : ℝ × ℝ³) :
    (ℝ × ℝ³) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  modulationFourCoordinates.comp (ContinuousLinearMap.pi
    (fun i : Option (Fin 3) => modulationComponentJointDerivative u i y))

/-- Full joint Fréchet differentiation of the Euclidean modulation map. -/
theorem modulationMap_joint_hasFDerivAt (u : L²₃)
    (y : ℝ × ℝ³) :
    HasFDerivAt (modulationMap u) (modulationJointDerivative u y) y := by
  have ho : HasFDerivAt
      (fun z : ℝ × ℝ³ =>
        fun i : Option (Fin 3) => modulationComponent u i z)
      (ContinuousLinearMap.pi
        (fun i : Option (Fin 3) => modulationComponentJointDerivative u i y)) y :=
    hasFDerivAt_pi.mpr (fun i => modulationComponent_joint_hasFDerivAt u i y)
  have h := modulationFourCoordinates.hasFDerivAt.comp y ho
  exact h

end StrongCoupling.Pekar

end

section

open ContinuousLinearMap
namespace StrongCoupling.Pekar

def modulationParameterCLM : EuclideanSpace ℝ (Fin 4) →L[ℝ]
    (ℝ × ℝ³) :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) 0).prod
    (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap).comp
      (ContinuousLinearMap.pi (fun j : Fin 3 =>
        PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) j.succ)))

@[simp] lemma modulationParameterCLM_apply (x : EuclideanSpace ℝ (Fin 4)) :
    modulationParameterCLM x = (x 0, WithLp.toLp 2 (fun j : Fin 3 => x j.succ)) := rfl

def modulationParameterVector (y : ℝ × ℝ³) :
    EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (Fin.cases y.1 (fun j => y.2 j))

@[simp] lemma modulationParameterCLM_vector (y : ℝ × ℝ³) :
    modulationParameterCLM (modulationParameterVector y) = y := by
  apply Prod.ext
  · rfl
  · apply WithLp.ofLp_injective 2
    funext j
    rfl

@[simp] lemma modulationParameterVector_clm (x : EuclideanSpace ℝ (Fin 4)) :
    modulationParameterVector (modulationParameterCLM x) = x := by
  apply WithLp.ofLp_injective 2
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

/-- Exact preservation of the Euclidean parameter length. -/
theorem modulationParameterCLM_euclidean_norm (x : EuclideanSpace ℝ (Fin 4)) :
    Real.sqrt ((modulationParameterCLM x).1 ^ 2 +
      ‖(modulationParameterCLM x).2‖ ^ 2) = ‖x‖ := by
  have hx := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 4 => ℝ) x
  rw [Fin.sum_univ_succ] at hx
  simp only [Real.norm_eq_abs, sq_abs] at hx
  have ht := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ)
    ((modulationParameterCLM x).2)
  change ‖(modulationParameterCLM x).2‖ ^ 2 = ∑ j : Fin 3, ‖x j.succ‖ ^ 2 at ht
  simp only [Real.norm_eq_abs, sq_abs] at ht
  have he : (modulationParameterCLM x).1 ^ 2 +
      ‖(modulationParameterCLM x).2‖ ^ 2 = ‖x‖ ^ 2 := by
    change x 0 ^ 2 + ‖(modulationParameterCLM x).2‖ ^ 2 = ‖x‖ ^ 2
    rw [ht]
    exact hx.symm
  rw [he, Real.sqrt_sq (norm_nonneg x)]

theorem modulationParameterCLM_euclidean_distance
    (x z : EuclideanSpace ℝ (Fin 4)) :
    Real.sqrt (((modulationParameterCLM x).1 - (modulationParameterCLM z).1) ^ 2 +
      ‖(modulationParameterCLM x).2 - (modulationParameterCLM z).2‖ ^ 2) = ‖x - z‖ := by
  have h := modulationParameterCLM_euclidean_norm (x - z)
  rw [map_sub] at h
  exact h

lemma modulationParameterCLM_phase_axis :
    modulationParameterCLM (EuclideanSpace.single (0 : Fin 4) 1) = (1, 0) := by
  apply Prod.ext
  · simp [modulationParameterCLM_apply, EuclideanSpace.single]
  · apply WithLp.ofLp_injective 2
    funext j
    simp [modulationParameterCLM_apply, EuclideanSpace.single]

lemma modulationParameterCLM_spatial_axis (j : Fin 3) :
    modulationParameterCLM (EuclideanSpace.single j.succ 1) = (0, axis j) := by
  apply Prod.ext
  · simp [modulationParameterCLM_apply, EuclideanSpace.single, PiLp.single_apply]
  · apply WithLp.ofLp_injective 2
    funext k
    simp [modulationParameterCLM_apply, axis, EuclideanSpace.single, PiLp.single_apply]

end StrongCoupling.Pekar

end
