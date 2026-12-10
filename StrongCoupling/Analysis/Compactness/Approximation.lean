module

public import StrongCoupling.Analysis.Compactness.Averages
public import MathPhys.Analysis.Measure.L2
public import StrongCoupling.Analysis.Compactness.Interval
public import StrongCoupling.Analysis.Compactness.Translation

/-!
# Norm and approximation bounds for cell averages

Cell averages contract the L² norm. Summing the translated Poincaré inequality over the
partition controls the local squared error by the squared mesh size times the gradient
energy.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

open StrongCoupling.Analysis.Sobolev

open MeasureTheory Set Filter
namespace StrongCoupling.Analysis.Compactness
variable (a b : ℝ) (N : ℕ) (hab : a < b) (hN : 0 < N)
include hab hN

private lemma sum_indicator_eq_of_mem {E : Type*} [AddCommMonoid E]
    (c : (Fin 3 → Fin N) → E) (i : Fin 3 → Fin N)
    (x : ℝ³) (hxi : x ∈ cell a b N i) :
    (∑ k : Fin 3 → Fin N, (cell a b N k).indicator (fun _ => c k) x) = c i := by
  classical
  rw [Finset.sum_eq_single i]
  · exact Set.indicator_of_mem hxi _
  · intro k _ hki
    apply Set.indicator_of_notMem
    intro hxk
    exact Set.disjoint_left.mp (pairwise_disjoint_cell a b N hab hN hki) hxk hxi
  · simp

/-- Exact decomposition in the global L² norm. -/
theorem cellAverages_norm_sq (u : L²₃) :
    ‖cellAverages a b N hab hN u‖ ^ 2 =
      ∑ i : Fin 3 → Fin N,
        (volume : Measure ℝ³).real (cell a b N i) *
          ‖cellMean a b N hab hN i u‖ ^ 2 := by
  classical
  let c := fun i : Fin 3 → Fin N => cellMean a b N hab hN i u
  have he : (fun x => ‖cellAverages a b N hab hN u x‖ ^ 2) =ᵐ[volume]
      fun x => ∑ i : Fin 3 → Fin N,
        (cell a b N i).indicator (fun _ => ‖c i‖ ^ 2) x := by
    filter_upwards [cellAverages_ae a b N hab hN u] with x hx
    rw [hx]
    change ‖∑ i : Fin 3 → Fin N,
      (cell a b N i).indicator (fun _ => c i) x‖ ^ 2 = _
    by_cases hmem : ∃ i : Fin 3 → Fin N, x ∈ cell a b N i
    · obtain ⟨i, hi⟩ := hmem
      rw [sum_indicator_eq_of_mem a b N hab hN c i x hi,
        sum_indicator_eq_of_mem a b N hab hN (fun k => ‖c k‖ ^ 2) i x hi]
    · have hn (i : Fin 3 → Fin N) : x ∉ cell a b N i :=
        fun hi => hmem ⟨i, hi⟩
      have hc : (∑ i : Fin 3 → Fin N,
          (cell a b N i).indicator (fun _ => c i) x) = 0 :=
        Finset.sum_eq_zero (fun i _ => Set.indicator_of_notMem (hn i) _)
      have hr : (∑ i : Fin 3 → Fin N,
          (cell a b N i).indicator (fun _ => ‖c i‖ ^ 2) x) = 0 :=
        Finset.sum_eq_zero (fun i _ => Set.indicator_of_notMem (hn i) _)
      rw [hc, hr]
      norm_num
  have hi (i : Fin 3 → Fin N) : Integrable
      ((cell a b N i).indicator (fun _ => ‖c i‖ ^ 2)) volume := by
    have hf : (volume : Measure ℝ³) (cell a b N i) ≠ ⊤ := by
      rw [volume_cell a b N hab hN i]
      exact ENNReal.ofReal_ne_top
    exact (integrableOn_const hf).integrable_indicator (measurableSet_cell a b N i)
  rw [MathPhys.L2.norm_sq (𝕜 := ℂ), integral_congr_ae he,
    integral_finsetSum Finset.univ (fun i _ => hi i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_indicator (measurableSet_cell a b N i), integral_const]
  simp only [measureReal_restrict_apply_univ, smul_eq_mul, c]

/-- Cellwise Cauchy--Schwarz with the mean and positive mass. -/
lemma cellMean_energy_le (u : L²₃) (i : Fin 3 → Fin N) :
    (volume : Measure ℝ³).real (cell a b N i) *
      ‖cellMean a b N hab hN i u‖ ^ 2 ≤
        ∫ x in cell a b N i, ‖u x‖ ^ 2 := by
  let μ : Measure ℝ³ := volume.restrict (cell a b N i)
  let : IsFiniteMeasure μ := isFiniteMeasure_cell a b N hab hN i
  have hm := real_volume_cell_pos a b N hab hN i
  have hu : MemLp u 2 μ := (Lp.memLp u).mono_measure Measure.restrict_le_self
  have hcs := norm_integral_sq_le_measureReal_mul_integral_norm_sq μ hu
  rw [measureReal_restrict_apply_univ] at hcs
  rw [cellMean_apply, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hm.le), mul_pow]
  calc
    _ = ((volume : Measure ℝ³).real (cell a b N i))⁻¹ *
        ‖∫ x in cell a b N i, u x‖ ^ 2 := by
      field_simp [hm.ne']
    _ ≤ ((volume : Measure ℝ³).real (cell a b N i))⁻¹ *
        ((volume : Measure ℝ³).real (cell a b N i) *
          (∫ x in cell a b N i, ‖u x‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hm.le)
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hm.ne', one_mul]

/-- Averaging over the cells is a contraction on L²(ℝ³). -/
theorem cellAverages_norm_le (u : L²₃) :
    ‖cellAverages a b N hab hN u‖ ≤ ‖u‖ := by
  classical
  have hu : Integrable (fun x => ‖u x‖ ^ 2) (volume : Measure ℝ³) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have hb : ‖cellAverages a b N hab hN u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [cellAverages_norm_sq, MathPhys.L2.norm_sq (𝕜 := ℂ)]
    calc
      _ ≤ ∑ i : Fin 3 → Fin N, ∫ x in cell a b N i, ‖u x‖ ^ 2 :=
        Finset.sum_le_sum (fun i _ => cellMean_energy_le a b N hab hN u i)
      _ = ∫ x in ⋃ i : Fin 3 → Fin N, cell a b N i, ‖u x‖ ^ 2 :=
        (integral_iUnion_fintype (fun i => measurableSet_cell a b N i)
          (pairwise_disjoint_cell a b N hab hN) (fun _ => hu.integrableOn)).symm
      _ ≤ ∫ x, ‖u x‖ ^ 2 :=
        setIntegral_le_integral hu (Eventually.of_forall (fun x => sq_nonneg ‖u x‖))
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hb

end StrongCoupling.Analysis.Compactness

open MeasureTheory Set Filter
namespace StrongCoupling.Analysis.Compactness

/-- Summing the translated H¹ inequalities over the half-open
partition gives the `(3/2) mesh²` restricted error estimate. -/
theorem cellAverages_approximation_sq (g : WeakSpace 1)
    (a b : ℝ) (N : ℕ) (hab : a < b) (hN : 0 < N) :
    (∫ x in {x : ℝ³ | ∀ j : Fin 3, x j ∈ Ico a b},
      ‖g.val (MultiIndex.zero 1) x -
        cellAverages a b N hab hN (g.val (MultiIndex.zero 1)) x‖ ^ 2) ≤
      (3 / 2 : ℝ) * mesh a b N ^ 2 *
        (∫ x in {x : ℝ³ | ∀ j : Fin 3, x j ∈ Ico a b},
          ∑ j : Fin 3, ‖g.val (firstIndex j) x‖ ^ 2) := by
  classical
  let u := g.val (MultiIndex.zero 1)
  let v := cellAverages a b N hab hN u
  let E : ℝ³ → ℝ := fun x => ‖u x - v x‖ ^ 2
  let G : ℝ³ → ℝ := fun x =>
    ∑ j : Fin 3, ‖g.val (firstIndex j) x‖ ^ 2
  have hE : Integrable E volume := by
    have hm : MemLp (fun x : ℝ³ => u x - v x) 2 volume :=
      (Lp.memLp u).sub (Lp.memLp v)
    exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hG : Integrable G volume := by
    apply integrable_finsetSum Finset.univ
    intro j _
    have hm : MemLp (g.val (firstIndex j)) 2 volume := Lp.memLp _
    exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hcell (i : Fin 3 → Fin N) :
      (∫ x in cell a b N i, E x) ≤
        (3 / 2 : ℝ) * mesh a b N ^ 2 * (∫ x in cell a b N i, G x) := by
    let C := cell a b N i
    let D := translatedCoordinateCube (lowerCorner a b N i) (mesh a b N)
    have hae : C =ᵐ[(volume : Measure ℝ³)] D :=
      cell_ae_eq_closed a b N i
    have hmass : (volume : Measure ℝ³).real C =
        (volume : Measure ℝ³).real D := by
      exact congrArg ENNReal.toReal (measure_congr hae)
    have hmean : (∫ x in C, u x) = ∫ x in D, u x := setIntegral_congr_set hae
    have hcenter : (∫ x in C, ‖u x -
        ((volume : Measure ℝ³).real C)⁻¹ • (∫ y in C, u y)‖^2) =
        ∫ x in D, ‖u x -
          ((volume : Measure ℝ³).real D)⁻¹ • (∫ y in D, u y)‖^2 := by
      rw [hmass, hmean]
      exact setIntegral_congr_set hae
    have hmeanAE : ∀ᵐ x ∂(volume : Measure ℝ³).restrict C,
        v x = ((volume : Measure ℝ³).real C)⁻¹ • (∫ y in C, u y) := by
      have hp := ae_restrict_of_ae (s := C) (cellAverages_ae_cell a b N hab hN u i)
      filter_upwards [hp, ae_restrict_mem (measurableSet_cell a b N i)] with x hx hxi
      exact hx hxi
    calc
      (∫ x in C, E x) = ∫ x in C, ‖u x -
          ((volume : Measure ℝ³).real C)⁻¹ • (∫ y in C, u y)‖^2 := by
        apply integral_congr_ae
        filter_upwards [hmeanAE] with x hx
        change ‖u x - v x‖^2 = _
        rw [hx]
      _ = ∫ x in D, ‖u x -
          ((volume : Measure ℝ³).real D)⁻¹ • (∫ y in D, u y)‖^2 := hcenter
      _ ≤ (3 / 2 : ℝ) * mesh a b N ^ 2 * (∫ x in D, G x) :=
        poincare_translatedCube g (lowerCorner a b N i)
          (mesh a b N) (mesh_pos a b N hab hN)
      _ = (3 / 2 : ℝ) * mesh a b N ^ 2 * (∫ x in C, G x) := by
        rw [setIntegral_congr_set hae]
  have hsumE : (∫ x in {x : ℝ³ | ∀ j : Fin 3, x j ∈ Ico a b}, E x) =
      ∑ i : Fin 3 → Fin N, ∫ x in cell a b N i, E x := by
    rw [← iUnion_cell a b N hab hN]
    exact integral_iUnion_fintype (fun i => measurableSet_cell a b N i)
      (pairwise_disjoint_cell a b N hab hN) (fun _ => hE.integrableOn)
  have hsumG : (∫ x in {x : ℝ³ | ∀ j : Fin 3, x j ∈ Ico a b}, G x) =
      ∑ i : Fin 3 → Fin N, ∫ x in cell a b N i, G x := by
    rw [← iUnion_cell a b N hab hN]
    exact integral_iUnion_fintype (fun i => measurableSet_cell a b N i)
      (pairwise_disjoint_cell a b N hab hN) (fun _ => hG.integrableOn)
  change (∫ x in {x : ℝ³ | ∀ j : Fin 3, x j ∈ Ico a b}, E x) ≤
    (3 / 2 : ℝ) * mesh a b N ^ 2 *
      (∫ x in {x : ℝ³ | ∀ j : Fin 3, x j ∈ Ico a b}, G x)
  rw [hsumE, hsumG, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => hcell i)

end StrongCoupling.Analysis.Compactness
