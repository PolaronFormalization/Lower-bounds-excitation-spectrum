module

public import StrongCoupling.Analysis.Compactness.Coordinates
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Splitting off one coordinate of a cube

The coordinate split preserves the restricted product measure. Integrating a line
energy over the cube gives the corresponding partial derivative energy times the side
length.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

open StrongCoupling.Analysis.Sobolev

open MeasureTheory Set
open scoped ENNReal

namespace StrongCoupling.Analysis.Compactness

/-- Split the selected real coordinate from the other two coordinates of ℝ³. -/
def euclideanCoordinateSplit (j : Fin 3) :
    ℝ³ ≃ᵐ ℝ × (Fin 2 → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) j)

@[simp] lemma euclideanCoordinateSplit_symm_selected (j : Fin 3) (r : ℝ) (v : Fin 2 → ℝ) :
    (euclideanCoordinateSplit j).symm (r, v) j = r := by
  change Fin.insertNth (α := fun _ : Fin 3 => ℝ) j r v j = r
  exact Fin.insertNth_apply_same (α := fun _ : Fin 3 => ℝ) j r v

@[simp] lemma euclideanCoordinateSplit_symm_complement (j : Fin 3) (r : ℝ)
    (v : Fin 2 → ℝ) (k : Fin 2) :
    (euclideanCoordinateSplit j).symm (r, v) (j.succAbove k) = v k := by
  change Fin.insertNth (α := fun _ : Fin 3 => ℝ) j r v (j.succAbove k) = v k
  exact Fin.insertNth_apply_succAbove (α := fun _ : Fin 3 => ℝ) j r v k

lemma toLp_preimage_coordinateCube (a b : ℝ) :
    (WithLp.toLp 2 : (Fin 3 → ℝ) → ℝ³) ⁻¹' coordinateCube a b =
      Set.univ.pi (fun _ : Fin 3 => Icc a b) := by
  ext x
  change (∀ j : Fin 3, x j ∈ Icc a b) ↔ x ∈ Set.univ.pi (fun _ : Fin 3 => Icc a b)
  simp only [mem_pi, mem_univ, forall_const]

/-- The canonical PiLp volume transport restricted to the coordinate cube. -/
lemma measurePreserving_toLp_coordinateCube (a b : ℝ) :
    MeasurePreserving (WithLp.toLp 2 : (Fin 3 → ℝ) → ℝ³)
      (Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ).restrict (Icc a b)))
      ((volume : Measure ℝ³).restrict (coordinateCube a b)) := by
  have hp := (PiLp.volume_preserving_toLp (Fin 3)).restrict_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding (coordinateCube a b)
  rw [toLp_preimage_coordinateCube, volume_pi, Measure.restrict_pi_pi] at hp
  exact hp

/-- Reconstructing a selected coordinate and its complement preserves the exact
cube-restricted spatial volume, with each scalar coordinate restricted to `[a,b]`. -/
lemma measurePreserving_coordinateCube_reconstruction (a b : ℝ) (j : Fin 3) :
    MeasurePreserving (euclideanCoordinateSplit j).symm
      (((volume : Measure ℝ).restrict (Icc a b)).prod
        (Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ).restrict (Icc a b))))
      ((volume : Measure ℝ³).restrict (coordinateCube a b)) := by
  let ν : Measure ℝ := volume.restrict (Icc a b)
  let : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top⟩
  have hs := MeasurePreserving.symm
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) j)
    (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => ν) j)
  convert (measurePreserving_toLp_coordinateCube a b).comp hs using 1
  funext p
  rfl

/-- A function on the cube is integrable exactly when its pullback to the
split coordinates is integrable. -/
theorem integrable_coordinateCube_split_iff
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a b : ℝ) (j : Fin 3) (G : ℝ³ → F) :
    Integrable (fun p : ℝ × (Fin 2 → ℝ) => G ((euclideanCoordinateSplit j).symm p))
      (((volume : Measure ℝ).restrict (Icc a b)).prod
        (Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ).restrict (Icc a b)))) ↔
      IntegrableOn G (coordinateCube a b) volume :=
  (measurePreserving_coordinateCube_reconstruction a b j).integrable_comp_emb
    (euclideanCoordinateSplit j).symm.measurableEmbedding

/-- Fubini with any selected coordinate first, on the spatial cube. -/
theorem integral_coordinateCube_split
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a b : ℝ) (j : Fin 3) (G : ℝ³ → F)
    (hG : IntegrableOn G (coordinateCube a b) volume) :
    (∫ x in coordinateCube a b, G x) =
      ∫ r in Icc a b, ∫ v : Fin 2 → ℝ,
        G ((euclideanCoordinateSplit j).symm (r, v))
          ∂Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ).restrict (Icc a b)) := by
  let ν : Measure ℝ := volume.restrict (Icc a b)
  let : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top⟩
  have hp := measurePreserving_coordinateCube_reconstruction a b j
  have hi := (integrable_coordinateCube_split_iff a b j G).mpr hG
  calc
    (∫ x in coordinateCube a b, G x) =
        ∫ p : ℝ × (Fin 2 → ℝ), G ((euclideanCoordinateSplit j).symm p)
          ∂ν.prod (Measure.pi (fun _ : Fin 2 => ν)) :=
      (hp.integral_comp (euclideanCoordinateSplit j).symm.measurableEmbedding G).symm
    _ = _ := integral_prod _ hi

end StrongCoupling.Analysis.Compactness

open MeasureTheory Set

namespace StrongCoupling.Analysis.Compactness

/-- Replacing the selected coordinate leaves its complementary tuple fixed. -/
lemma coordinateReplace_reconstruction (j : Fin 3) (r t : ℝ) (v : Fin 2 → ℝ) :
    coordinateReplace j ((euclideanCoordinateSplit j).symm (r, v)) t =
      (euclideanCoordinateSplit j).symm (t, v) := by
  apply WithLp.ofLp_injective 2
  apply funext
  change ∀ i : Fin 3,
    coordinateReplace j ((euclideanCoordinateSplit j).symm (r, v)) t i =
      (euclideanCoordinateSplit j).symm (t, v) i
  apply (Fin.forall_iff_succAbove (P := fun i : Fin 3 =>
    coordinateReplace j ((euclideanCoordinateSplit j).symm (r, v)) t i =
      (euclideanCoordinateSplit j).symm (t, v) i) j).mpr
  constructor
  · simp [coordinateReplace_apply]
  · intro k
    simp [coordinateReplace_apply, Fin.succAbove_ne]

/-- The exact finite-cube resampling marginal, with integrability proved by
Fubini on the already accepted selected-coordinate product measure. -/
theorem coordinateCube_resampling_integrable_integral (a b : ℝ) (hab : a ≤ b)
    (j : Fin 3) (G : ℝ³ → ℝ)
    (hG : IntegrableOn G (coordinateCube a b) volume) :
    IntegrableOn (fun x => ∫ t in Icc a b, G (coordinateReplace j x t))
        (coordinateCube a b) volume ∧
      (∫ x in coordinateCube a b, ∫ t in Icc a b, G (coordinateReplace j x t)) =
        (b - a) * (∫ x in coordinateCube a b, G x) := by
  let ν : Measure ℝ := volume.restrict (Icc a b)
  let : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top⟩
  let ρ : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 => ν)
  let H : ℝ³ → ℝ := fun x =>
    ∫ t in Icc a b, G (coordinateReplace j x t)
  have hK : Integrable (fun p : ℝ × (Fin 2 → ℝ) =>
      G ((euclideanCoordinateSplit j).symm p)) (ν.prod ρ) :=
    (integrable_coordinateCube_split_iff a b j G).mpr hG
  have heq (r : ℝ) (v : Fin 2 → ℝ) :
      H ((euclideanCoordinateSplit j).symm (r, v)) =
        ∫ t, G ((euclideanCoordinateSplit j).symm (t, v)) ∂ν := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun t =>
      congrArg G (coordinateReplace_reconstruction j r t v))
  have hsection : Integrable (fun v => ∫ t,
      G ((euclideanCoordinateSplit j).symm (t, v)) ∂ν) ρ := hK.integral_prod_right
  have hHp : Integrable (fun p : ℝ × (Fin 2 → ℝ) =>
      H ((euclideanCoordinateSplit j).symm p)) (ν.prod ρ) := by
    apply (hsection.comp_snd ν).congr
    filter_upwards [] with p
    exact (heq p.1 p.2).symm
  have hH : IntegrableOn H (coordinateCube a b) volume :=
    (integrable_coordinateCube_split_iff a b j H).mp hHp
  have hswap : (∫ v, ∫ t,
      G ((euclideanCoordinateSplit j).symm (t, v)) ∂ν ∂ρ) =
        ∫ t, ∫ v, G ((euclideanCoordinateSplit j).symm (t, v)) ∂ρ ∂ν :=
    (integral_integral_swap hK).symm
  have hmass : ν.real univ = b - a := by
    dsimp [ν]
    rw [measureReal_restrict_apply_univ]
    change ((volume : Measure ℝ) (Icc a b)).toReal = _
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  refine ⟨hH, ?_⟩
  change (∫ x in coordinateCube a b, H x) = _
  calc
    (∫ x in coordinateCube a b, H x) =
        ν.real univ * (∫ v, ∫ t, G ((euclideanCoordinateSplit j).symm (t, v)) ∂ν ∂ρ) := by
      rw [integral_coordinateCube_split a b j H hH]
      simp_rw [heq]
      rw [integral_const, smul_eq_mul]
    _ = ν.real univ * (∫ x in coordinateCube a b, G x) := by
      rw [hswap]
      congr 1
      exact (integral_coordinateCube_split a b j G hG).symm
    _ = _ := by rw [hmass]

/-- Square integrability of the compact-test coordinate derivative
supplies the required cube integrability directly. -/
lemma integrableOn_test_coordinateEnergy (φ : Test)
    (a b : ℝ) (j : Fin 3) :
    IntegrableOn (fun x => ‖fderiv ℝ φ.val x (axis j)‖ ^ 2)
      (coordinateCube a b) volume := by
  let ψ : Test := Test.coordinateDerivative j φ
  have hm : MemLp (ψ.val : ℝ³ → ℂ) 2
      (volume : Measure ℝ³) := ψ.val.memLp 2 volume
  have hi : Integrable (fun x : ℝ³ => ‖ψ.val x‖ ^ 2)
      (volume : Measure ℝ³) :=
    (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have he (x : ℝ³) : ψ.val x =
      fderiv ℝ φ.val x (axis j) :=
    Test.coordinateDerivative_apply j φ x
  have hi' : Integrable (fun x : ℝ³ =>
      ‖fderiv ℝ φ.val x (axis j)‖ ^ 2) (volume : Measure ℝ³) :=
    hi.congr (Filter.Eventually.of_forall (fun x => congrArg (fun z : ℂ => ‖z‖ ^ 2) (he x)))
  exact hi'.integrableOn

/-- The line energy is integrable on the cube. -/
lemma integrableOn_cubeCoordinateEnergy (φ : Test)
    (a b : ℝ) (hab : a ≤ b) (j : Fin 3) :
    IntegrableOn (cubeCoordinateEnergy φ.val a b j) (coordinateCube a b) volume :=
  (coordinateCube_resampling_integrable_integral a b hab j
    (fun x => ‖fderiv ℝ φ.val x (axis j)‖ ^ 2)
    (integrableOn_test_coordinateEnergy φ a b j)).1

/-- Exactly one factor of the side length is contributed by the unused
selected base coordinate. -/
theorem integral_cubeCoordinateEnergy (φ : Test)
    (a b : ℝ) (hab : a ≤ b) (j : Fin 3) :
    (∫ x in coordinateCube a b, cubeCoordinateEnergy φ.val a b j x) =
      (b - a) * (∫ x in coordinateCube a b, ‖fderiv ℝ φ.val x (axis j)‖ ^ 2) :=
  (coordinateCube_resampling_integrable_integral a b hab j
    (fun x => ‖fderiv ℝ φ.val x (axis j)‖ ^ 2)
    (integrableOn_test_coordinateEnergy φ a b j)).2

end StrongCoupling.Analysis.Compactness
