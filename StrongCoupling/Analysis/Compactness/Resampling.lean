module

public import StrongCoupling.Analysis.Compactness.Marginals

/-!
# Swapping one coordinate between two points

Swapping selected coordinates preserves the product of the restricted volumes. In
particular, the mixed points in the coordinate path have uniform marginals.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

open StrongCoupling.Analysis.Sobolev

open MeasureTheory Set

namespace StrongCoupling.Analysis.Compactness

/-- The two coordinates left over after extracting the chosen axis. -/
abbrev ComplementCoordinates := Fin 2 → ℝ

/-- Exchange the distinguished real coordinates in the two factors. -/
def splitCoordinateSwap :
    ((ℝ × ComplementCoordinates) × (ℝ × ComplementCoordinates)) ≃ᵐ
      ((ℝ × ComplementCoordinates) × (ℝ × ComplementCoordinates)) where
  toFun p := ((p.2.1, p.1.2), (p.1.1, p.2.2))
  invFun p := ((p.2.1, p.1.2), (p.1.1, p.2.2))
  left_inv p := rfl
  right_inv p := rfl
  measurable_toFun := by
    change Measurable (fun p : (ℝ × ComplementCoordinates) × (ℝ × ComplementCoordinates) =>
      ((p.2.1, p.1.2), (p.1.1, p.2.2)))
    fun_prop
  measurable_invFun := by
    change Measurable (fun p : (ℝ × ComplementCoordinates) × (ℝ × ComplementCoordinates) =>
      ((p.2.1, p.1.2), (p.1.1, p.2.2)))
    fun_prop

private lemma measurePreserving_splitCoordinateSwap (ν : Measure ℝ)
    (ρ : Measure ComplementCoordinates) [SFinite ν] [SFinite ρ] :
    MeasurePreserving splitCoordinateSwap ((ν.prod ρ).prod (ν.prod ρ))
      ((ν.prod ρ).prod (ν.prod ρ)) := by
  have h1 := measurePreserving_prodAssoc ν ρ ν
  have h2 := (MeasurePreserving.id ν).prod (Measure.measurePreserving_swap (μ := ρ) (ν := ν))
  have h3 := Measure.measurePreserving_swap (μ := ν) (ν := ν.prod ρ)
  have ht : MeasurePreserving
      (fun p : (ℝ × ComplementCoordinates) × ℝ => ((p.2, p.1.2), p.1.1))
      ((ν.prod ρ).prod ν) ((ν.prod ρ).prod ν) := by
    convert h3.comp (h2.comp h1) using 1
    funext p
    rfl
  have hc := measurePreserving_prodAssoc (ν.prod ρ) ν ρ
  have ha := MeasurePreserving.symm
    (MeasurableEquiv.prodAssoc : ((ℝ × ComplementCoordinates) × ℝ) × ComplementCoordinates ≃ᵐ
      (ℝ × ComplementCoordinates) × (ℝ × ComplementCoordinates)) hc
  have hb := ht.prod (MeasurePreserving.id ρ)
  convert hc.comp (hb.comp ha) using 1
  funext p
  rfl

/-- Exchange only the selected coordinate between two spatial vectors. -/
def cubeCoordinateSwap (j : Fin 3) :
    (ℝ³ × ℝ³) ≃ᵐ
      (ℝ³ × ℝ³) :=
  let e := (euclideanCoordinateSplit j).prodCongr (euclideanCoordinateSplit j)
  e.trans (splitCoordinateSwap.trans e.symm)

lemma cubeCoordinateSwap_apply (j : Fin 3) (x y : ℝ³) :
    cubeCoordinateSwap j (x, y) =
      (coordinateReplace j x (y j), coordinateReplace j y (x j)) := by
  have hrec (x : ℝ³) (t : ℝ) :
      (euclideanCoordinateSplit j).symm (t, ((euclideanCoordinateSplit j) x).2) =
        coordinateReplace j x t := by
    have he := (coordinateReplace_reconstruction j
      (((euclideanCoordinateSplit j) x).1) t (((euclideanCoordinateSplit j) x).2)).symm
    simpa only [Prod.eta, MeasurableEquiv.symm_apply_apply] using he
  change ((euclideanCoordinateSplit j).symm
      ((((euclideanCoordinateSplit j) y).1), ((euclideanCoordinateSplit j) x).2),
    (euclideanCoordinateSplit j).symm
      ((((euclideanCoordinateSplit j) x).1), ((euclideanCoordinateSplit j) y).2)) = _
  change ((euclideanCoordinateSplit j).symm (y j, ((euclideanCoordinateSplit j) x).2),
    (euclideanCoordinateSplit j).symm (x j, ((euclideanCoordinateSplit j) y).2)) = _
  rw [hrec, hrec]

/-- The exchange preserves the joint restricted cube measure. -/
theorem measurePreserving_cubeCoordinateSwap (a b : ℝ) (j : Fin 3) :
    MeasurePreserving (cubeCoordinateSwap j)
      (((volume : Measure ℝ³).restrict (coordinateCube a b)).prod
        ((volume : Measure ℝ³).restrict (coordinateCube a b)))
      (((volume : Measure ℝ³).restrict (coordinateCube a b)).prod
        ((volume : Measure ℝ³).restrict (coordinateCube a b))) := by
  let ν : Measure ℝ := volume.restrict (Icc a b)
  let : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top⟩
  let ρ : Measure ComplementCoordinates := Measure.pi (fun _ : Fin 2 => ν)
  have hr := measurePreserving_coordinateCube_reconstruction a b j
  have he := MeasurePreserving.symm (euclideanCoordinateSplit j).symm hr
  have hpair := he.prod he
  have hback := hr.prod hr
  have hswap := measurePreserving_splitCoordinateSwap ν ρ
  convert hback.comp (hswap.comp hpair) using 1
  funext p
  rfl

/-- Any integrable scalar function has the same first-vector marginal after
borrowing a selected coordinate from the second vector. -/
theorem integral_cubeCoordinateSwap (a b : ℝ) (j : Fin 3)
    (F : ℝ³ → ℝ) (hF : IntegrableOn F (coordinateCube a b) volume) :
    Integrable (fun p : ℝ³ × ℝ³ =>
        F (coordinateReplace j p.1 (p.2 j)))
      (((volume : Measure ℝ³).restrict (coordinateCube a b)).prod
        ((volume : Measure ℝ³).restrict (coordinateCube a b))) ∧
      (∫ x in coordinateCube a b, ∫ y in coordinateCube a b,
        F (coordinateReplace j x (y j))) =
          (volume : Measure ℝ³).real (coordinateCube a b) *
            (∫ x in coordinateCube a b, F x) := by
  let μ : Measure ℝ³ := volume.restrict (coordinateCube a b)
  let ν : Measure ℝ := volume.restrict (Icc a b)
  let : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top⟩
  have hr := measurePreserving_coordinateCube_reconstruction a b j
  let : IsFiniteMeasure μ := by
    dsimp [μ]
    rw [← hr.map_eq]
    infer_instance
  have hp := measurePreserving_cubeCoordinateSwap a b j
  have hfirst : Integrable (fun p : ℝ³ × ℝ³ => F p.1)
      (μ.prod μ) := hF.comp_fst μ
  have hcomp : Integrable
      (fun p : ℝ³ × ℝ³ => F ((cubeCoordinateSwap j p).1))
      (μ.prod μ) := hp.integrable_comp_of_integrable hfirst
  have hmixed : Integrable
      (fun p : ℝ³ × ℝ³ =>
        F (coordinateReplace j p.1 (p.2 j))) (μ.prod μ) := by
    apply hcomp.congr
    filter_upwards [] with p
    rw [cubeCoordinateSwap_apply j p.1 p.2]
  refine ⟨hmixed, ?_⟩
  calc
    (∫ x in coordinateCube a b, ∫ y in coordinateCube a b,
        F (coordinateReplace j x (y j))) =
        ∫ p, F ((cubeCoordinateSwap j p).1) ∂μ.prod μ := by
      rw [integral_prod _ hcomp]
      apply integral_congr_ae
      filter_upwards [] with x
      apply integral_congr_ae
      filter_upwards [] with y
      rw [cubeCoordinateSwap_apply]
    _ = ∫ p, F p.1 ∂μ.prod μ :=
      hp.integral_comp (cubeCoordinateSwap j).measurableEmbedding (fun p => F p.1)
    _ = μ.real univ * (∫ x, F x ∂μ) := by
      rw [integral_prod _ hfirst]
      simp_rw [integral_const, smul_eq_mul]
      rw [integral_const_mul]
    _ = _ := by rw [show μ.real univ = (volume : Measure ℝ³).real
        (coordinateCube a b) from measureReal_restrict_apply_univ
          (μ := (volume : Measure ℝ³)) (coordinateCube a b)]

end StrongCoupling.Analysis.Compactness
