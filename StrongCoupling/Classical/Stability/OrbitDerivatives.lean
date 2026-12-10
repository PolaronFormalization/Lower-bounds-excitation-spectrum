module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.DerivativeMaps
public import StrongCoupling.Analysis.Sobolev.FourierCoordinates
public import StrongCoupling.Analysis.Sobolev.Motions
public import StrongCoupling.Classical.Functional.FieldEnergy
public import StrongCoupling.Classical.Hessian.Operator.Generators

/-!
# Second derivatives of the orbit in H¹
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz StrongCoupling.Pekar

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter
namespace StrongCoupling.Analysis.Sobolev

def orderThreeFirstIndex (j : Fin 3) : MultiIndex 3 :=
  (MultiIndex.zero 3).increment j (by
    simp [MultiIndex.degree, MultiIndex.zero])

lemma orderThreeFirstIndex_fourier (j : Fin 3) (k : ℝ³) :
    fourierMonomial (orderThreeFirstIndex j) k =
      Complex.I * (k j : ℂ) := by
  unfold orderThreeFirstIndex
  rw [fourierMonomial_increment, fourierMonomial_zero, mul_one]

/-- Each first weak derivative of an H³ function belongs to H². -/
theorem exists_orderThree_derivative (g : WeakSpace 3) (j : Fin 3) :
    ∃ d : WeakSpace 2,
      d.val (MultiIndex.zero 2) = g.val (orderThreeFirstIndex j) := by
  apply (exists_weakSpace_iff_fourier_moments 2 _).mpr
  intro β
  let γ : MultiIndex 3 := ⟨β.val, β.property.trans (by norm_num)⟩
  have hγ : γ.degree + 1 ≤ 3 := by
    have hb : β.degree ≤ 2 := β.property
    change β.degree + 1 ≤ 3
    omega
  have hm := memLp_fourierMonomial g (γ.increment j hγ)
  apply hm.ae_eq
  filter_upwards [weakSpace_fourier_ae g (orderThreeFirstIndex j)] with k hk
  rw [orderThreeFirstIndex_fourier] at hk
  change fourierMonomial (γ.increment j hγ) k *
    (physicalFourier ℝ³ ℂ) (g.val (MultiIndex.zero 3)) k =
      fourierMonomial β k * (physicalFourier ℝ³ ℂ)
        (g.val (orderThreeFirstIndex j)) k
  rw [fourierMonomial_increment, hk]
  have he : fourierMonomial γ k = fourierMonomial β k := rfl
  rw [he]
  ring

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Filter
namespace StrongCoupling.Pekar

theorem exists_orbitSpatialGenerator_sobolev_two (j : Fin 3) :
    ∃ v : WeakSpace 2, v.val (MultiIndex.zero 2) =
      (orbitSpatialGenerator j).val (MultiIndex.zero 1) := by
  obtain ⟨g, hg⟩ := exists_complex_minimizer_all_sobolev
    centeredMinimizer centeredMinimizer_mass centeredMinimizer_energy 3
  obtain ⟨d, hd⟩ := exists_orderThree_derivative g j
  have hfirst : g.val (orderThreeFirstIndex j) =
      centeredMinimizer.val (firstIndex j) := by
    apply (physicalFourier ℝ³ ℂ).injective
    apply Lp.ext
    have hmon (k : ℝ³) :
        fourierMonomial (firstIndex j) k = Complex.I * (k j : ℂ) := by
      classical
      simp [fourierMonomial, firstIndex_apply]
    have hfg := weakSpace_fourier_ae g (orderThreeFirstIndex j)
    rw [hg] at hfg
    filter_upwards [hfg,
      weakSpace_fourier_ae centeredMinimizer (firstIndex j)]
      with k hk hl
    rw [orderThreeFirstIndex_fourier] at hk
    rw [hmon] at hl
    exact hk.trans hl.symm
  refine ⟨-d, ?_⟩
  rw [orbitSpatialGenerator_zeroth]
  change -d.val (MultiIndex.zero 2) =
    -centeredMinimizer.val (firstIndex j)
  rw [hd, hfirst]

/-- For every spatial first generator, the second spatial generators
exist in H¹ and give the exact derivatives at all orbit parameters. -/
theorem exists_orbit_second_spatial_derivatives (j : Fin 3) :
    ∃ d : Fin 3 → WeakSpace 1,
      (∀ k, (d k).val (MultiIndex.zero 1) =
        -(orbitSpatialGenerator j).val (firstIndex k)) ∧
      ∀ k (θ : ℝ) (a : ℝ³),
        HasDerivAt (fun t : ℝ => orbitAction
          (θ, a + t • axis k) (orbitSpatialGenerator j))
          (orbitAction (θ, a) (d k)) 0 := by
  obtain ⟨g, hg⟩ := exists_orbitSpatialGenerator_sobolev_two j
  have hv : secondOrderValue g = orbitSpatialGenerator j := by
    apply weakSpace_zeroth_injective 1
    simpa only [secondOrderValue_zero] using hg
  refine ⟨fun k => -secondOrderDerivative g k, ?_, ?_⟩
  · intro k
    change -(secondOrderDerivative g k).val (MultiIndex.zero 1) = _
    rw [secondOrderDerivative_zero]
    have hk := congrArg (fun v : WeakSpace 1 => v.val (firstIndex k)) hv
    rw [secondOrderValue_first] at hk
    rw [hk]
  · intro k θ a
    have hd := secondOrder_translation_axis_hasDerivAt g k a
    rw [hv] at hd
    have h := hd.const_smul (Complex.exp ((θ : ℂ) * Complex.I))
    change HasDerivAt (fun t : ℝ => Complex.exp ((θ : ℂ) * Complex.I) •
      translate 1 (a + t • axis k) (orbitSpatialGenerator j))
      (Complex.exp ((θ : ℂ) * Complex.I) •
        translate 1 a (-secondOrderDerivative g k)) 0
    rw [(translate 1 a).map_neg]
    exact h

end StrongCoupling.Pekar

end

section

namespace StrongCoupling.Pekar

private lemma orbitAction_I (θ : ℝ) (a : ℝ³)
    (u : WeakSpace 1) :
    orbitAction (θ, a) (Complex.I • u) =
      Complex.I • orbitAction (θ, a) u := by
  unfold orbitAction
  rw [(translate 1 a).map_smul, smul_comm]

/-- The second phase derivative is the orbit of −ψ. -/
theorem orbitGenerator_second_phase_hasDerivAt (θ : ℝ)
    (a : ℝ³) :
    HasDerivAt (fun t : ℝ => orbitAction (t, a) (orbitGenerator none))
      (orbitAction (θ, a) (-centeredMinimizer)) θ := by
  have hd := orbitAction_phase_hasDerivAt (orbitGenerator none) a θ
  have he : Complex.I • orbitGenerator none = -centeredMinimizer := by
    change Complex.I • (Complex.I • centeredMinimizer) = _
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  rw [he] at hd
  exact hd

/-- Phase differentiation of a spatial generator field. -/
theorem orbitGenerator_spatial_phase_hasDerivAt (j : Fin 3)
    (θ : ℝ) (a : ℝ³) :
    HasDerivAt (fun t : ℝ => orbitAction (t, a) (orbitGenerator (some j)))
      (orbitAction (θ, a) (Complex.I • orbitSpatialGenerator j)) θ :=
  orbitAction_phase_hasDerivAt (orbitSpatialGenerator j) a θ

/-- Spatial differentiation of the phase generator gives the same mixed
derivative, with no pointwise differentiation of an H¹ representative. -/
theorem orbitGenerator_phase_spatial_hasDerivAt (j : Fin 3)
    (θ : ℝ) (a : ℝ³) :
    HasDerivAt (fun t : ℝ => orbitAction
      (θ, a + t • axis j) (orbitGenerator none))
      (orbitAction (θ, a) (Complex.I • orbitSpatialGenerator j)) 0 := by
  have hd := (orbitGenerator_spatial_hasDerivAt j θ a).const_smul Complex.I
  have hfun : (Complex.I • (fun t : ℝ => orbitAction
      (θ, a + t • axis j) centeredMinimizer)) =
      (fun t : ℝ => Complex.I • orbitAction
        (θ, a + t • axis j) centeredMinimizer) := by
    funext t
    rfl
  rw [hfun] at hd
  change HasDerivAt (fun t : ℝ => orbitAction
    (θ, a + t • axis j) (Complex.I • centeredMinimizer))
    (orbitAction (θ, a) (Complex.I • orbitSpatialGenerator j)) 0
  change HasDerivAt (fun t : ℝ => Complex.I • orbitAction
    (θ, a + t • axis j) centeredMinimizer)
    (Complex.I • orbitAction (θ, a) (orbitSpatialGenerator j)) 0 at hd
  simp_rw [← orbitAction_I] at hd
  exact hd

end StrongCoupling.Pekar

end

section

open scoped Topology
namespace StrongCoupling.Pekar

def orbitSecondSpatialGenerator (j k : Fin 3) : WeakSpace 1 :=
  Classical.choose (exists_orbit_second_spatial_derivatives j) k

lemma orbitSecondSpatialGenerator_zeroth (j k : Fin 3) :
    (orbitSecondSpatialGenerator j k).val (MultiIndex.zero 1) =
      -(orbitSpatialGenerator j).val (firstIndex k) :=
  (Classical.choose_spec (exists_orbit_second_spatial_derivatives j)).1 k

lemma orbitSecondSpatialGenerator_hasDerivAt (j k : Fin 3)
    (θ : ℝ) (a : ℝ³) :
    HasDerivAt (fun t : ℝ => orbitAction (θ, a + t • axis k)
      (orbitSpatialGenerator j))
      (orbitAction (θ, a) (orbitSecondSpatialGenerator j k)) 0 :=
  (Classical.choose_spec (exists_orbit_second_spatial_derivatives j)).2 k θ a

lemma continuous_orbitSecondSpatialGenerator_orbit (j k : Fin 3) :
    Continuous (fun y : ℝ × ℝ³ =>
      orbitAction y (orbitSecondSpatialGenerator j k)) :=
  continuous_orbitAction_orbit _

theorem orbit_reference_spatial_hasFDerivAt (θ : ℝ) (a : ℝ³) :
    HasFDerivAt (fun x : ℝ³ => orbitAction (θ, x) centeredMinimizer)
      (axisDerivativeCLM (fun j => orbitAction (θ, a) (orbitSpatialGenerator j))) a := by
  refine axisDerivative_hasFDerivAt
    (f := fun x : ℝ³ => orbitAction (θ, x) centeredMinimizer)
    (d := fun j (x : ℝ³) =>
      orbitAction (θ, x) (orbitSpatialGenerator j)) ?_ ?_ a
  · intro j x
    exact orbitGenerator_spatial_hasDerivAt j θ x
  · intro j
    exact (continuous_orbitAction_orbit (orbitSpatialGenerator j)).comp
      (continuous_const.prodMk continuous_id)

theorem orbit_generator_spatial_hasFDerivAt (j : Fin 3)
    (θ : ℝ) (a : ℝ³) :
    HasFDerivAt (fun x : ℝ³ =>
      orbitAction (θ, x) (orbitSpatialGenerator j))
      (axisDerivativeCLM (fun k => orbitAction (θ, a)
        (orbitSecondSpatialGenerator j k))) a := by
  refine axisDerivative_hasFDerivAt
    (f := fun x : ℝ³ =>
      orbitAction (θ, x) (orbitSpatialGenerator j))
    (d := fun k (x : ℝ³) =>
      orbitAction (θ, x) (orbitSecondSpatialGenerator j k)) ?_ ?_ a
  · intro k x
    exact orbitSecondSpatialGenerator_hasDerivAt j k θ x
  · intro k
    exact (continuous_orbitSecondSpatialGenerator_orbit j k).comp
      (continuous_const.prodMk continuous_id)

end StrongCoupling.Pekar

end

section

namespace StrongCoupling.Pekar

/-- The exact Euclidean square-sum bound for the already existing
three-coordinate derivative map. -/
lemma axisDerivativeCLM_norm_le_square_sum
    (d : Fin 3 → WeakSpace 1) :
    ‖axisDerivativeCLM d‖ ≤ Real.sqrt (∑ j : Fin 3, ‖d j‖ ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound
    (axisDerivativeCLM d : ℝ³ →L[ℝ] WeakSpace 1)
    (M := Real.sqrt (∑ j : Fin 3, ‖d j‖ ^ 2)) (Real.sqrt_nonneg _) ?_
  intro h
  have hn : ‖axisDerivativeCLM d h‖ ≤ ∑ j : Fin 3, |h j| * ‖d j‖ := by
    rw [axisDerivativeCLM_apply]
    exact (norm_sum_le _ _).trans_eq (by
      apply Finset.sum_congr rfl
      intro j _
      rw [norm_smul, Real.norm_eq_abs])
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j : Fin 3 => |h j|) (fun j : Fin 3 => ‖d j‖)
  have hh : ‖h‖ ^ 2 = ∑ j : Fin 3, |h j| ^ 2 := by
    simpa only [Real.norm_eq_abs] using
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) h
  have hd : (Real.sqrt (∑ j : Fin 3, ‖d j‖ ^ 2)) ^ 2 = ∑ j : Fin 3, ‖d j‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg (fun j _ => sq_nonneg ‖d j‖))
  have hs : 0 ≤ ∑ j : Fin 3, |h j| * ‖d j‖ :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _) (norm_nonneg _))
  rw [← hh, ← hd] at hc
  have hp : 0 ≤ Real.sqrt (∑ j : Fin 3, ‖d j‖ ^ 2) * ‖h‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  exact hn.trans ((sq_le_sq₀ hs hp).mp (by
    simpa only [mul_pow, mul_comm] using hc))

def orbitSpatialH1Bound : ℝ :=
  Real.sqrt (∑ j : Fin 3, ‖orbitSpatialGenerator j‖ ^ 2)

lemma orbit_reference_spatial_derivative_bound (θ : ℝ) (a : ℝ³) :
    ‖axisDerivativeCLM (fun j => orbitAction (θ, a) (orbitSpatialGenerator j))‖ ≤
      orbitSpatialH1Bound := by
  simpa only [orbitAction_norm, orbitSpatialH1Bound] using
    axisDerivativeCLM_norm_le_square_sum
      (fun j => orbitAction (θ, a) (orbitSpatialGenerator j))

end StrongCoupling.Pekar

end
