module

public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import StrongCoupling.Classical.Hessian.Operator.RealFields

/-!
# Density of the rational box family
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2 StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz StrongCoupling.Analysis.Compactness

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Set
open scoped InnerProductSpace ENNReal
namespace StrongCoupling.Pekar

/-- Nondegenerate bounded rectangular boxes with rational endpoints. -/
abbrev RationalFieldBoxIndex :=
  {ab : (Fin 3 → ℚ) × (Fin 3 → ℚ) // ∀ j, ab.1 j < ab.2 j}

def rationalFieldBox (q : RationalFieldBoxIndex) : Set ℝ³ :=
  {x | ∀ j : Fin 3, x j ∈ Ico (q.val.1 j : ℝ) (q.val.2 j : ℝ)}

lemma measurableSet_rationalFieldBox (q : RationalFieldBoxIndex) :
    MeasurableSet (rationalFieldBox q) := by
  have he : rationalFieldBox q = ⋂ j : Fin 3,
      (fun x : ℝ³ => x j) ⁻¹' Ico (q.val.1 j : ℝ) (q.val.2 j : ℝ) := by
    ext x
    simp only [rationalFieldBox, mem_ofPred_eq, mem_iInter, mem_preimage]
  rw [he]
  exact MeasurableSet.iInter (fun j => measurableSet_Ico.preimage
    (EuclideanSpace.proj j : ℝ³ →L[ℝ] ℝ).continuous.measurable)

/-- A rational box has finite volume. -/
lemma volume_rationalFieldBox_ne_top (q : RationalFieldBoxIndex) :
    (volume : Measure ℝ³) (rationalFieldBox q) ≠ ∞ := by
  let e := PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)
  let C : Set (Fin 3 → ℝ) := Set.pi univ (fun j => Icc (q.val.1 j : ℝ) (q.val.2 j : ℝ))
  have hc : IsCompact C := isCompact_univ_pi (fun j => isCompact_Icc)
  have hi : IsCompact (e.symm '' C) := hc.image e.symm.continuous
  have hs : rationalFieldBox q ⊆ e.symm '' C := by
    intro x hx
    refine ⟨e x, ?_, e.symm_apply_apply x⟩
    change ∀ j ∈ (univ : Set (Fin 3)), x j ∈ Icc (q.val.1 j : ℝ) (q.val.2 j : ℝ)
    intro j hj
    exact ⟨(hx j).1, (hx j).2.le⟩
  exact ((measure_mono hs).trans_lt hi.measure_lt_top).ne

/-- The real-L² indicator, with no replacement field carrier. -/
def rationalFieldBoxIndicator (q : RationalFieldBoxIndex) :
    Lp ℝ 2 (volume : Measure ℝ³) :=
  indicatorConstLp 2 (measurableSet_rationalFieldBox q)
    (volume_rationalFieldBox_ne_top q) (1 : ℝ)

lemma rationalFieldBoxIndicator_ae (q : RationalFieldBoxIndex) :
    rationalFieldBoxIndicator q =ᵐ[volume]
      (rationalFieldBox q).indicator (fun _ => (1 : ℝ)) :=
  indicatorConstLp_coeFn

lemma memLp_rationalFieldBoxIndicator (q : RationalFieldBoxIndex) :
    MemLp ((rationalFieldBox q).indicator (fun _ => (1 : ℝ))) 2
      (volume : Measure ℝ³) :=
  (Lp.memLp (rationalFieldBoxIndicator q)).ae_eq (rationalFieldBoxIndicator_ae q)

/-- The rational box indicators form a countable family. -/
lemma rationalFieldBoxIndicator_countable :
    (Set.range rationalFieldBoxIndicator).Countable := Set.countable_range _

lemma rationalFieldBoxIndicator_inner (p q : RationalFieldBoxIndex) :
    ⟪rationalFieldBoxIndicator p, rationalFieldBoxIndicator q⟫_ℝ =
      (volume : Measure ℝ³).real (rationalFieldBox p ∩ rationalFieldBox q) :=
  L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
    (measurableSet_rationalFieldBox p) (measurableSet_rationalFieldBox q)
    (volume_rationalFieldBox_ne_top p) (volume_rationalFieldBox_ne_top q)

end StrongCoupling.Pekar

end

section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
namespace StrongCoupling.Pekar
local notation "E" => ℝ³

def fieldRealPart : L²₃ →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  Complex.reCLM.compLpL 2 volume

private lemma fieldRealPart_ae (f : L²₃) :
    fieldRealPart f =ᵐ[volume] (fun x => (f x).re) := Complex.reCLM.coeFn_compLpL f

private lemma fieldRealPart_inclusion (f : Lp ℝ 2 (volume : Measure E)) :
    fieldRealPart (hessianRealFieldInclusion f) = f := by
  apply Lp.ext
  filter_upwards [fieldRealPart_ae (hessianRealFieldInclusion f),
    hessianRealFieldInclusion_ae f] with x hx hy
  rw [hx, hy, Complex.ofReal_re]

private lemma fieldRealPart_complex_smul (z : ℂ)
    (f : Lp ℝ 2 (volume : Measure E)) :
    fieldRealPart (z • hessianRealFieldInclusion f) = z.re • f := by
  apply Lp.ext
  filter_upwards [fieldRealPart_ae (z • hessianRealFieldInclusion f),
    Lp.coeFn_smul z (hessianRealFieldInclusion f), hessianRealFieldInclusion_ae f,
    Lp.coeFn_smul z.re f] with x hx hy hz ht
  rw [hx, hy, ht]
  simp only [Pi.smul_apply]
  rw [hz]
  simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]

def rationalGridBox (a b : ℚ) (hab : a < b) (N : ℕ) (hN : 0 < N)
    (i : Fin 3 → Fin N) : RationalFieldBoxIndex :=
  ⟨(fun j => a + (i j : ℚ) * ((b - a) / N),
    fun j => a + (i j : ℚ) * ((b - a) / N) + (b - a) / N), by
      intro j
      have hp : (0 : ℚ) < (b - a) / N := div_pos (sub_pos.mpr hab) (by exact_mod_cast hN)
      linarith⟩

private lemma rationalFieldBox_grid (a b : ℚ) (hab : a < b) (N : ℕ) (hN : 0 < N)
    (i : Fin 3 → Fin N) :
    rationalFieldBox (rationalGridBox a b hab N hN i) = cell (a : ℝ) b N i := by
  ext x
  simp [rationalFieldBox, rationalGridBox, cell, halfOpenCoordinateCube,
    lowerCorner, mesh]

private lemma cubicalCellIndicator_eq_realBox (a b : ℚ) (hab : a < b)
    (N : ℕ) (hN : 0 < N) (i : Fin 3 → Fin N) :
    cellIndicator (a : ℝ) b N (by exact_mod_cast hab) hN i =
      hessianRealFieldInclusion (rationalFieldBoxIndicator (rationalGridBox a b hab N hN i)) := by
  apply Lp.ext
  filter_upwards [cellIndicator_ae (a : ℝ) b N (by exact_mod_cast hab) hN i,
    hessianRealFieldInclusion_ae (rationalFieldBoxIndicator (rationalGridBox a b hab N hN i)),
    rationalFieldBoxIndicator_ae (rationalGridBox a b hab N hN i)] with x hx hy hz
  rw [hx, hy, hz, rationalFieldBox_grid]
  by_cases ht : x ∈ cell (a : ℝ) b N i
  · simp only [indicator_of_mem ht, Complex.ofReal_one]
  · simp only [indicator_of_notMem ht, Complex.ofReal_zero]

private lemma realPart_cubicalAverages_mem_span (a b : ℚ) (hab : a < b)
    (N : ℕ) (hN : 0 < N) (f : L²₃) :
    fieldRealPart (cellAverages (a : ℝ) b N (by exact_mod_cast hab) hN f) ∈
      Submodule.span ℝ (Set.range rationalFieldBoxIndicator) := by
  rw [cellAverages_apply, map_sum]
  apply Submodule.sum_mem
  intro i hi
  rw [cubicalCellIndicator_eq_realBox a b hab N hN i, fieldRealPart_complex_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

private lemma compactTest_global_cubical_error (φ : Test)
    (a b : ℝ) (hab : a < b) (hsupport : tsupport φ.val ⊆ outerCube a b)
    (N : ℕ) (hN : 0 < N) :
    ‖Test.toLp 2 φ -
      cellAverages a b N hab hN (Test.toLp 2 φ)‖ ^ 2 ≤
      (3 / 2 : ℝ) * mesh a b N ^ 2 * ‖ofTest 1 φ‖ ^ 2 := by
  let u := Test.toLp 2 φ
  let v := cellAverages a b N hab hN u
  have he : ‖u - v‖ ^ 2 = ∫ x : E, ‖u x - v x‖ ^ 2 := by
    rw [MathPhys.L2.norm_sq (𝕜 := ℂ)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub u v] with x hx
    simp only [Pi.sub_apply] at hx
    rw [hx]
  have hz : ∀ᵐ x : E ∂volume, x ∉ outerCube a b → ‖u x - v x‖ ^ 2 = 0 := by
    filter_upwards [Test.toLp_ae 2 φ, cellAverages_ae_outside a b N hab hN u]
      with x hx hv
    intro hout
    have hφ : φ.val x = 0 := by
      exact image_eq_zero_of_notMem_tsupport (fun ht => hout (hsupport ht))
    change ‖u x - v x‖ ^ 2 = 0
    rw [hx, hφ, hv hout]
    simp only [sub_zero, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  rw [he, ← setIntegral_eq_integral_of_ae_compl_eq_zero hz]
  have hb := cellAverages_approximation_sq (ofTest 1 φ) a b N hab hN
  rw [ofTest_zeroth] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left
    (outerCube_gradient_energy_le a b (ofTest 1 φ))
    (mul_nonneg (by norm_num) (sq_nonneg _)))

private lemma compactTest_cubical_tendsto (φ : Test)
    (a b : ℝ) (hab : a < b) (hsupport : tsupport φ.val ⊆ outerCube a b) :
    Tendsto (fun n : ℕ => cellAverages a b (n + 1) hab (by omega)
      (Test.toLp 2 φ)) atTop (𝓝 (Test.toLp 2 φ)) := by
  have hm : Tendsto (fun n : ℕ => mesh a b (n + 1)) atTop (𝓝 0) := by
    simpa only [mesh, Nat.cast_add, Nat.cast_one, div_eq_mul_inv, one_div, one_mul, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (b - a)
  have hb := ((hm.pow 2).const_mul (3 / 2 : ℝ)).mul_const (‖ofTest 1 φ‖ ^ 2)
  have ht : Tendsto (fun n : ℕ => ‖Test.toLp 2 φ -
      cellAverages a b (n + 1) hab (by omega) (Test.toLp 2 φ)‖ ^ 2)
      atTop (𝓝 0) :=
    squeeze_zero (fun n => sq_nonneg _) (fun n => compactTest_global_cubical_error φ a b hab hsupport
      (n + 1) (by omega)) (by simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul] using hb)
  have hn := Real.continuous_sqrt.continuousAt.tendsto.comp ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero, norm_sub_rev] using hn

private lemma compactTest_support_in_rational_cube (φ : Test) :
    ∃ a b : ℚ, a < b ∧ tsupport φ.val ⊆ outerCube (a : ℝ) b := by
  obtain ⟨R, hR, hbound⟩ := φ.property.isBounded.exists_pos_norm_le
  obtain ⟨N, hN⟩ := exists_nat_gt R
  have hp : (0 : ℝ) < N := hR.trans hN
  refine ⟨-(N : ℚ), N, by exact_mod_cast (show -(N : ℝ) < N by linarith), ?_⟩
  intro x hx j
  have hj : |x j| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j
  have hn : ‖x‖ < N := (hbound x hx).trans_lt hN
  push_cast
  exact ⟨by linarith [(abs_le.mp hj).1], by linarith [(abs_le.mp hj).2]⟩

private lemma realPart_compactTest_mem_closure (φ : Test) :
    fieldRealPart (Test.toLp 2 φ) ∈
      (Submodule.span ℝ (Set.range rationalFieldBoxIndicator)).topologicalClosure := by
  obtain ⟨a, b, hab, hsupport⟩ := compactTest_support_in_rational_cube φ
  apply (Submodule.span ℝ (Set.range rationalFieldBoxIndicator)).isClosed_topologicalClosure.mem_of_tendsto
    (fieldRealPart.continuous.tendsto _ |>.comp
      (compactTest_cubical_tendsto φ (a : ℝ) b (by exact_mod_cast hab) hsupport))
  exact Eventually.of_forall (fun n => Submodule.le_topologicalClosure _
    (realPart_cubicalAverages_mem_span a b hab (n + 1) (by omega) _))

/-- Rational grids approximate compact tests and yield density in real L². -/
theorem rationalFieldBoxIndicator_denseSpan :
    (Submodule.span ℝ (Set.range rationalFieldBoxIndicator)).topologicalClosure = ⊤ := by
  apply top_unique
  intro f hf
  have hc : IsClosed {z : L²₃ |
      fieldRealPart z ∈ (Submodule.span ℝ (Set.range rationalFieldBoxIndicator)).topologicalClosure} :=
    (Submodule.span ℝ (Set.range rationalFieldBoxIndicator)).isClosed_topologicalClosure.preimage
      fieldRealPart.continuous
  have hm : fieldRealPart (hessianRealFieldInclusion f) ∈
      (Submodule.span ℝ (Set.range rationalFieldBoxIndicator)).topologicalClosure :=
    (Test.denseRange_toLp 2 (by norm_num)).induction_on
      (hessianRealFieldInclusion f) hc realPart_compactTest_mem_closure
  rwa [fieldRealPart_inclusion] at hm

end StrongCoupling.Pekar

end
