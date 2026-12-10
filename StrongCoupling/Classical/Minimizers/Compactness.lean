module

public import StrongCoupling.Classical.Minimizers.Cubes
public import StrongCoupling.Classical.Minimizers.Splitting
public import StrongCoupling.Classical.Functional.Binding
public import StrongCoupling.Analysis.Compactness.Local

/-!
# Strong compactness after centering

A fixed lower bound on the mass of a bounded set excludes zero as a weak
limit. Strict binding then forces the limit to carry all the mass and
energy, so the remainder converges strongly to zero in H¹.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

namespace StrongCoupling.Pekar

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

private lemma bounded_closedUnitCube : Bornology.IsBounded (closedLatticeCube 0) := by
  let e := PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)
  have he : closedLatticeCube 0 =
      e ⁻¹' Set.pi univ (fun _ : Fin 3 => Icc (0 : ℝ) 1) := by
    ext x
    change (∀ j, ((0 : Fin 3 → ℤ) j : ℝ) ≤ x j ∧ x j ≤ ((0 : Fin 3 → ℤ) j : ℝ) + 1) ↔
      ∀ j ∈ (univ : Set (Fin 3)), x j ∈ Icc (0 : ℝ) 1
    simp only [Pi.zero_apply, Int.cast_zero, zero_add, mem_univ, true_implies, mem_Icc]
  rw [he]
  exact (e.isCompact_preimage.mpr (isCompact_univ_pi fun _ => isCompact_Icc)).isBounded

private lemma bounded_unitCube : Bornology.IsBounded (latticeCube 0) :=
  bounded_closedUnitCube.subset (latticeCube_subset_closed 0)

private def unitCubeRestriction : L²₃ →L[ℂ]
    Lp ℂ 2 (volume.restrict (latticeCube 0)) :=
  LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2 (latticeCube 0)

/-- A nonzero weak limit of a normalized minimizing sequence already carries
all the mass. Local strong L² convergence supplies the interaction splitting. -/
theorem strong_convergence_of_positive_mass (w : ℕ → WeakSpace 1) (u : WeakSpace 1)
    (hmassw : ∀ n, ‖(w n).val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (hew : Tendsto (fun n => electronEnergy (w n)) atTop (𝓝 (massEnergy 1)))
    (hw : ∀ y : WeakSpace 1, Tendsto (fun n => ⟪w n, y⟫_ℂ) atTop (𝓝 ⟪u, y⟫_ℂ))
    (hlocal : ∀ s : Set ℝ³, Bornology.IsBounded s →
      Tendsto (fun n => LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2 s
        ((w n).val (MultiIndex.zero 1))) atTop
        (𝓝 (LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2 s (u.val (MultiIndex.zero 1)))))
    (humass : 0 < ‖u.val (MultiIndex.zero 1)‖ ^ 2) :
    ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1 ∧ electronEnergy u = massEnergy 1 ∧
      Tendsto w atTop (𝓝 u) := by
  let r := fun n => w n - u
  have hmdef := mass_splitting_of_weak w u hw
  have hmrem : Tendsto (fun n => ‖(r n).val (MultiIndex.zero 1)‖ ^ 2) atTop
      (𝓝 (1 - ‖u.val (MultiIndex.zero 1)‖ ^ 2)) := by
    have ht := (tendsto_const_nhds (x := 1 - ‖u.val (MultiIndex.zero 1)‖ ^ 2)).sub hmdef
    convert ht using 1
    · funext n
      rw [hmassw]
      dsimp [r]
      ring
    · simp
  have humass1 : ‖u.val (MultiIndex.zero 1)‖ ^ 2 ≤ 1 := by
    have hh := ge_of_tendsto hmrem (Eventually.of_forall fun n => sq_nonneg
      ‖(r n).val (MultiIndex.zero 1)‖)
    linarith
  have hedef := electronEnergy_splitting w u hw (fun R _ =>
    hlocal (Metric.closedBall 0 R) Metric.isBounded_closedBall)
  have herem : Tendsto (fun n => electronEnergy (r n)) atTop
      (𝓝 (massEnergy 1 - electronEnergy u)) := by
    have ht := (hew.sub_const (electronEnergy u)).sub hedef
    convert ht using 1
    · funext n
      dsimp [r]
      ring
    · simp
  obtain ⟨hunorm, huenergy⟩ := no_partial_mass u r humass humass1 hmrem herem
  have hm0 : Tendsto (fun n => ‖(r n).val (MultiIndex.zero 1)‖) atTop (𝓝 0) := by
    rw [hunorm] at hmrem
    have ht := (Real.continuous_sqrt.tendsto 0).comp (by simpa using hmrem)
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using ht
  have he0 : Tendsto (fun n => electronEnergy (r n)) atTop (𝓝 0) := by
    simpa only [huenergy, sub_self] using herem
  have hr0 := tendsto_zero_of_mass_energy_zero r hm0 he0
  refine ⟨hunorm, huenergy, ?_⟩
  have ht := hr0.add_const u
  simpa only [r, sub_add_cancel, zero_add] using ht

/-- A normalized minimizing sequence carrying fixed positive mass in the
half-open unit cube has a strongly convergent H¹ subsequence. -/
theorem centered_compactness (v : ℕ → WeakSpace 1) {B η : ℝ}
    (hB : ∀ n, ‖v n‖ ≤ B)
    (hmass : ∀ n, ‖(v n).val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : Tendsto (fun n => electronEnergy (v n)) atTop (𝓝 (massEnergy 1)))
    (hη : 0 < η)
    (hconcentration : ∀ n, η ≤
      ‖LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2 (latticeCube 0)
        ((v n).val (MultiIndex.zero 1))‖ ^ 2) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ u : WeakSpace 1,
      ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1 ∧
      electronEnergy u = massEnergy 1 ∧
      Tendsto (fun n => v (σ n)) atTop (𝓝 u) := by
  obtain ⟨σ, hσ, u, huB, hw, hliminf, hcoord, hlocal⟩ :=
    WeakSpace.exists_weak_boundedSet_subsequence v hB
  let w := fun n => v (σ n)
  have hmassw (n : ℕ) : ‖(w n).val (MultiIndex.zero 1)‖ ^ 2 = 1 := hmass (σ n)
  have hloc := hlocal (latticeCube 0) bounded_unitCube
  have hconclimit : η ≤ ‖unitCubeRestriction (u.val (MultiIndex.zero 1))‖ ^ 2 := by
    apply ge_of_tendsto (hloc.norm.pow 2)
    exact Eventually.of_forall fun n => hconcentration (σ n)
  have humass : 0 < ‖u.val (MultiIndex.zero 1)‖ ^ 2 := by
    by_contra hn
    have hz : u.val (MultiIndex.zero 1) = 0 := by
      apply norm_eq_zero.mp
      nlinarith [norm_nonneg (u.val (MultiIndex.zero 1))]
    rw [hz, map_zero, norm_zero] at hconclimit
    norm_num at hconclimit
    linarith
  exact ⟨σ, hσ, u, strong_convergence_of_positive_mass w u hmassw
    (henergy.comp hσ.tendsto_atTop) hw hlocal humass⟩

/-- The concentration premise can be supplied as the cube integral. -/
theorem centered_compactness_of_integral (v : ℕ → WeakSpace 1) {B η : ℝ}
    (hB : ∀ n, ‖v n‖ ≤ B)
    (hmass : ∀ n, ‖(v n).val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : Tendsto (fun n => electronEnergy (v n)) atTop (𝓝 (massEnergy 1)))
    (hη : 0 < η)
    (hconcentration : ∀ n, η ≤ ∫ x in latticeCube 0,
      ‖(v n).val (MultiIndex.zero 1) x‖ ^ 2) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ u : WeakSpace 1,
      ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1 ∧
      electronEnergy u = massEnergy 1 ∧
      Tendsto (fun n => v (σ n)) atTop (𝓝 u) := by
  apply centered_compactness v hB hmass henergy hη
  intro n
  have he : ‖LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2 (latticeCube 0)
      ((v n).val (MultiIndex.zero 1))‖ ^ 2 =
      ∫ x in latticeCube 0, ‖(v n).val (MultiIndex.zero 1) x‖ ^ 2 := by
    rw [MathPhys.L2.norm_sq (𝕜 := ℂ)]
    apply integral_congr_ae
    filter_upwards [LpToLpRestrictCLM_coeFn ℂ (latticeCube 0)
      ((v n).val (MultiIndex.zero 1))] with x hx
    rw [hx]
  rw [he]
  exact hconcentration n

end StrongCoupling.Pekar
