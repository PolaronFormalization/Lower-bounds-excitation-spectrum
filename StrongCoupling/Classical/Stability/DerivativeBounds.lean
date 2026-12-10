module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import MathPhys.Analysis.Measure.Multiplier
public import Mathlib.Analysis.Normed.Lp.Matrix
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Motions
public import StrongCoupling.Classical.Functional.FieldEnergy
public import StrongCoupling.Classical.Stability.Modulation
public import StrongCoupling.Classical.Stability.Orbit
public import StrongCoupling.Classical.Stability.Parameters

/-!
# Controlling the derivative matrix by the input and parameters
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz StrongCoupling.Pekar

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open scoped InnerProductSpace Matrix
namespace StrongCoupling.Pekar

def modulationDerivativeVector (i k : Fin 4) : WeakSpace 1 :=
  modulationGeneratorDerivative (Fin.cases none some i) (Fin.cases none some k)

def modulationDerivativeMatrix (u : L²₃)
    (y : ℝ × ℝ³) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i k => modulationPairing u (orbitAction y (modulationDerivativeVector i k))

def modulationA : ℝ := Real.sqrt (∑ i : Fin 4, ∑ k : Fin 4,
  ‖(modulationDerivativeVector i k).val (MultiIndex.zero 1)‖ ^ 2)

lemma modulationA_nonneg : 0 ≤ modulationA := Real.sqrt_nonneg _

private lemma pairing_bound (u : L²₃) (g : WeakSpace 1) :
    |modulationPairing u g| ≤ ‖u‖ * ‖g.val (MultiIndex.zero 1)‖ := by
  change |(⟪u, g.val (MultiIndex.zero 1)⟫_ℂ).re| ≤
    ‖u‖ * ‖g.val (MultiIndex.zero 1)‖
  exact (Complex.abs_re_le_norm _).trans
    (norm_inner_le_norm (𝕜 := ℂ) u (g.val (MultiIndex.zero 1)))

private lemma derivative_entry_bound (u v : L²₃)
    (y : ℝ × ℝ³) (i k : Fin 4) :
    |(modulationDerivativeMatrix u y - modulationDerivativeMatrix v y) i k| ≤
      ‖u - v‖ * ‖(modulationDerivativeVector i k).val (MultiIndex.zero 1)‖ := by
  have he (g : WeakSpace 1) :
      modulationPairing u g - modulationPairing v g =
        modulationPairing (u - v) g := by
    simp only [modulationPairing_apply, inner_sub_left, Complex.sub_re]
  change |modulationPairing u (orbitAction y (modulationDerivativeVector i k)) -
    modulationPairing v (orbitAction y (modulationDerivativeVector i k))| ≤ _
  rw [he]
  exact (pairing_bound _ _).trans_eq (by rw [orbitAction_zeroth_norm])

private lemma matrix_action_sq_bound (M : Matrix (Fin 4) (Fin 4) ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    ‖WithLp.toLp 2 (M *ᵥ x.ofLp)‖ ^ 2 ≤
      (∑ i : Fin 4, ∑ k : Fin 4, M i k ^ 2) * ‖x‖ ^ 2 := by
  have hx : ‖x‖ ^ 2 = ∑ k : Fin 4, x k ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 4 => ℝ) x
  rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 4 => ℝ), Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [Real.norm_eq_abs, sq_abs, hx]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k : Fin 4 => M i k)
    (fun k : Fin 4 => x k)

/-- Exact input variation estimate for the derivative matrix. -/
theorem modulationDerivativeMatrix_input_bound (u v : L²₃)
    (y : ℝ × ℝ³) (x : EuclideanSpace ℝ (Fin 4)) :
    ‖WithLp.toLp 2 ((modulationDerivativeMatrix u y -
      modulationDerivativeMatrix v y) *ᵥ x.ofLp)‖ ≤
        modulationA * ‖u - v‖ * ‖x‖ := by
  let M := modulationDerivativeMatrix u y - modulationDerivativeMatrix v y
  have hA : modulationA ^ 2 = ∑ i : Fin 4, ∑ k : Fin 4,
      ‖(modulationDerivativeVector i k).val (MultiIndex.zero 1)‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg (fun i _ =>
      Finset.sum_nonneg (fun k _ => sq_nonneg _)))
  have hs : (∑ i : Fin 4, ∑ k : Fin 4, M i k ^ 2) ≤ ‖u - v‖ ^ 2 * modulationA ^ 2 := by
    rw [hA, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    have hb := pow_le_pow_left₀ (abs_nonneg _) (derivative_entry_bound u v y i k) 2
    simpa only [sq_abs, mul_pow] using hb
  have hm := matrix_action_sq_bound M x
  have hb := hm.trans (mul_le_mul_of_nonneg_right hs (sq_nonneg ‖x‖))
  apply (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg modulationA_nonneg (norm_nonneg _)) (norm_nonneg _))).mp
  simpa only [mul_pow, mul_assoc, mul_comm, mul_left_comm] using hb

end StrongCoupling.Pekar

end

section

open scoped InnerProductSpace Matrix
namespace StrongCoupling.Pekar

def modulationThirdDerivativeVector (i k l : Fin 4) : L²₃ :=
  Fin.cases
    (Complex.I • (modulationDerivativeVector i k).val (MultiIndex.zero 1))
    (fun j => -(modulationDerivativeVector i k).val (firstIndex j)) l

def modulationB : ℝ := Real.sqrt
  (∑ i : Fin 4, ∑ k : Fin 4, ‖modulationDerivativeVector i k‖ ^ 2)

lemma modulationB_nonneg : 0 ≤ modulationB := Real.sqrt_nonneg _

/-- The constant B is the square root of the sum of squared third derivatives of the orbit map. -/
theorem modulationB_eq_third_generator_sum :
    modulationB = Real.sqrt (∑ i : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
      ‖modulationThirdDerivativeVector i k l‖ ^ 2) := by
  unfold modulationB
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  rw [Fin.sum_univ_succ]
  simp only [modulationThirdDerivativeVector, Fin.cases_zero, Fin.cases_succ,
    norm_smul, Complex.norm_I, one_mul, norm_neg]
  have he := weakSpace_norm_sq 1 (modulationDerivativeVector i k)
  rw [sum_firstOrderIndex] at he
  exact he

private lemma derivative_entry_parameter_bound (y z : ℝ × ℝ³)
    (i k : Fin 4) :
    |(modulationDerivativeMatrix
        (centeredMinimizer.val (MultiIndex.zero 1)) y -
      modulationDerivativeMatrix
        (centeredMinimizer.val (MultiIndex.zero 1)) z) i k| ≤
      ‖modulationDerivativeVector i k‖ *
        Real.sqrt ((y.1 - z.1) ^ 2 + ‖y.2 - z.2‖ ^ 2) := by
  have hψ : ‖centeredMinimizer.val (MultiIndex.zero 1)‖ = 1 := by
    nlinarith [centeredMinimizer_mass,
      norm_nonneg (centeredMinimizer.val (MultiIndex.zero 1))]
  change |(⟪centeredMinimizer.val (MultiIndex.zero 1),
      (orbitAction y (modulationDerivativeVector i k)).val
        (MultiIndex.zero 1)⟫_ℂ).re -
    (⟪centeredMinimizer.val (MultiIndex.zero 1),
      (orbitAction z (modulationDerivativeVector i k)).val
        (MultiIndex.zero 1)⟫_ℂ).re| ≤ _
  rw [← Complex.sub_re, ← inner_sub_right]
  calc
    _ ≤ ‖⟪centeredMinimizer.val (MultiIndex.zero 1),
        (orbitAction y (modulationDerivativeVector i k)).val
          (MultiIndex.zero 1) -
        (orbitAction z (modulationDerivativeVector i k)).val
          (MultiIndex.zero 1)⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖centeredMinimizer.val (MultiIndex.zero 1)‖ *
        ‖(orbitAction y (modulationDerivativeVector i k)).val
          (MultiIndex.zero 1) -
        (orbitAction z (modulationDerivativeVector i k)).val
          (MultiIndex.zero 1)‖ := norm_inner_le_norm _ _
    _ ≤ _ := by rw [hψ, one_mul]; exact orbit_l2_lipschitz _ y z

/-- The exact Euclidean matrix-action parameter variation bound. -/
theorem modulationDerivativeMatrix_parameter_bound
    (y z : ℝ × ℝ³) (x : EuclideanSpace ℝ (Fin 4)) :
    ‖WithLp.toLp 2 ((modulationDerivativeMatrix
        (centeredMinimizer.val (MultiIndex.zero 1)) y -
      modulationDerivativeMatrix
        (centeredMinimizer.val (MultiIndex.zero 1)) z) *ᵥ x.ofLp)‖ ≤
      modulationB * Real.sqrt ((y.1 - z.1) ^ 2 + ‖y.2 - z.2‖ ^ 2) * ‖x‖ := by
  let M := modulationDerivativeMatrix
      (centeredMinimizer.val (MultiIndex.zero 1)) y -
    modulationDerivativeMatrix
      (centeredMinimizer.val (MultiIndex.zero 1)) z
  let d := Real.sqrt ((y.1 - z.1) ^ 2 + ‖y.2 - z.2‖ ^ 2)
  have hB : modulationB ^ 2 =
      ∑ i : Fin 4, ∑ k : Fin 4, ‖modulationDerivativeVector i k‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun k _ => sq_nonneg _)))
  have hs : (∑ i : Fin 4, ∑ k : Fin 4, M i k ^ 2) ≤ modulationB ^ 2 * d ^ 2 := by
    rw [hB, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k _
    simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _)
      (derivative_entry_parameter_bound y z i k) 2
  have hx : ‖x‖ ^ 2 = ∑ k : Fin 4, x k ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 4 => ℝ) x
  have hm : ‖WithLp.toLp 2 (M *ᵥ x.ofLp)‖ ^ 2 ≤
      (∑ i : Fin 4, ∑ k : Fin 4, M i k ^ 2) * ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 4 => ℝ), Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [Real.norm_eq_abs, sq_abs, hx]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k : Fin 4 => M i k)
      (fun k : Fin 4 => x k)
  have hsq : ‖WithLp.toLp 2 (M *ᵥ x.ofLp)‖ ^ 2 ≤ (modulationB * d * ‖x‖) ^ 2 := by
    calc
      _ ≤ _ := hm
      _ ≤ (modulationB ^ 2 * d ^ 2) * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hs (sq_nonneg _)
      _ = _ := by ring
  exact (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg modulationB_nonneg (Real.sqrt_nonneg _)) (norm_nonneg _))).mp hsq

end StrongCoupling.Pekar

end

section

open ContinuousLinearMap
open scoped Matrix
namespace StrongCoupling.Pekar

private lemma component_phase_column (u : L²₃) (i : Option (Fin 3))
    (y : ℝ × ℝ³) :
    modulationComponentJointDerivative u i y (1, 0) =
      modulationPairing u (orbitAction y (modulationGeneratorDerivative i none)) := by
  have hp : HasDerivAt (fun t : ℝ => (t, y.2)) (1, 0) y.1 := by
    simpa using (hasDerivAt_id y.1).prodMk (hasDerivAt_const y.1 y.2)
  have h := (modulationComponent_joint_hasFDerivAt u i y).comp_hasDerivAt y.1
    (by simpa only [Prod.mk.eta] using hp)
  change HasDerivAt (fun t : ℝ => modulationComponent u i (t, y.2))
    (modulationComponentJointDerivative u i y (1, 0)) y.1 at h
  exact h.unique (modulationComponent_phase_hasDerivAt u i y.1 y.2)

private lemma component_spatial_column (u : L²₃) (i : Option (Fin 3))
    (y : ℝ × ℝ³) (j : Fin 3) :
    modulationComponentJointDerivative u i y (0, axis j) =
      modulationPairing u (orbitAction y (modulationGeneratorDerivative i (some j))) := by
  have hl : HasDerivAt (fun t : ℝ => (y.1, y.2 + t • axis j))
      (0, axis j) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) y.1).prodMk
      (((hasDerivAt_id (0 : ℝ)).smul_const (axis j)).const_add y.2)
  have hbase : HasFDerivAt (modulationComponent u i)
      (modulationComponentJointDerivative u i y)
      (y.1, y.2 + (0 : ℝ) • axis j) := by
    simpa using modulationComponent_joint_hasFDerivAt u i y
  have h := hbase.comp_hasDerivAt 0 hl
  change HasDerivAt (fun t : ℝ => modulationComponent u i
    (y.1, y.2 + t • axis j))
    (modulationComponentJointDerivative u i y (0, axis j)) 0 at h
  exact h.unique (modulationComponent_spatial_hasDerivAt u i j y.1 y.2)

def modulationEuclideanMap (u : L²₃)
    (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  modulationMap u (modulationParameterCLM x)

def modulationEuclideanDerivative (u : L²₃)
    (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (Matrix.toLpLin 2 2 (modulationDerivativeMatrix u
    (modulationParameterCLM x))).toContinuousLinearMap

@[simp] lemma modulationEuclideanDerivative_apply (u : L²₃)
    (x h : EuclideanSpace ℝ (Fin 4)) :
    modulationEuclideanDerivative u x h = WithLp.toLp 2
      (modulationDerivativeMatrix u (modulationParameterCLM x) *ᵥ h.ofLp) := rfl

private lemma euclidean_derivative_eq (u : L²₃)
    (x : EuclideanSpace ℝ (Fin 4)) :
    (modulationJointDerivative u (modulationParameterCLM x)).comp
      modulationParameterCLM = modulationEuclideanDerivative u x := by
  let D := (modulationJointDerivative u (modulationParameterCLM x)).comp
    modulationParameterCLM
  have hc (i k : Fin 4) : (D (EuclideanSpace.single k 1)) i =
      modulationDerivativeMatrix u (modulationParameterCLM x) i k := by
    change modulationComponentJointDerivative u (Fin.cases none some i)
      (modulationParameterCLM x)
      (modulationParameterCLM (EuclideanSpace.single k 1)) = _
    refine Fin.cases ?_ (fun j => ?_) k
    · rw [modulationParameterCLM_phase_axis]
      exact component_phase_column u (Fin.cases none some i) (modulationParameterCLM x)
    · rw [modulationParameterCLM_spatial_axis]
      exact component_spatial_column u (Fin.cases none some i) (modulationParameterCLM x) j
  apply ContinuousLinearMap.ext
  intro h
  apply WithLp.ofLp_injective 2
  funext i
  have he : h = ∑ k : Fin 4, h k • EuclideanSpace.single k 1 := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr h).symm
  change (D h) i = (modulationDerivativeMatrix u (modulationParameterCLM x) *ᵥ h.ofLp) i
  calc
    _ = (D (∑ k : Fin 4, h k • EuclideanSpace.single k 1)) i := by rw [← he]
    _ = ∑ k : Fin 4, h k * modulationDerivativeMatrix u (modulationParameterCLM x) i k := by
      change (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) i)
        (D (∑ k : Fin 4, h k • EuclideanSpace.single k 1)) = _
      simp only [map_sum, map_smul]
      apply Finset.sum_congr rfl
      intro k _
      change h k * (D (EuclideanSpace.single k 1)) i = _
      rw [hc]
    _ = _ := by unfold Matrix.mulVec dotProduct; apply Finset.sum_congr rfl; intro k _; ring

/-- Full Euclidean Fréchet derivative with the exact audited matrix entries. -/
theorem modulationEuclideanMap_hasFDerivAt (u : L²₃)
    (x : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (modulationEuclideanMap u) (modulationEuclideanDerivative u x) x := by
  have h := (modulationMap_joint_hasFDerivAt u (modulationParameterCLM x)).comp x
    modulationParameterCLM.hasFDerivAt
  rw [euclidean_derivative_eq] at h
  exact h

end StrongCoupling.Pekar

end
