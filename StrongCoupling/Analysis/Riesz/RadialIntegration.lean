module

public import MathPhys.Analysis.Measure.Multiplier
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Riesz.Fourier
public import StrongCoupling.Analysis.Riesz.SphericalCoordinates
public import StrongCoupling.Analysis.Sobolev

/-!
# Integration in spherical coordinates
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Set
open scoped ENNReal

namespace StrongCoupling.Analysis.Riesz

lemma volume_spatialPolarCut : (volume : Measure ℝ³) spatialPolarCut = 0 := by
  let T : ℝ³ →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hproper : T.toLinearMap.ker ≠ ⊤ := by
    intro htop
    have hv : EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ∈ T.toLinearMap.ker := by
      rw [htop]
      trivial
    have he := LinearMap.mem_ker.mp hv
    simp [T] at he
  have hnull := MeasureTheory.Measure.addHaar_submodule (volume : Measure ℝ³)
    T.toLinearMap.ker hproper
  apply measure_mono_null _ hnull
  intro x hx
  change T x = 0
  exact hx.1

lemma volume_restrict_spatialPolarImage :
    (volume : Measure ℝ³).restrict
      (spatialPolarChart '' spatialPolarDomain) = volume := by
  rw [image_spatialPolarChart]
  apply Measure.restrict_eq_self_of_ae_mem
  apply ae_iff.mpr
  simp only [mem_compl_iff, not_not]
  change (volume : Measure ℝ³) spatialPolarCut = 0
  exact volume_spatialPolarCut

private lemma spatialPolar_hasFDerivWithinAt (p : ℝ³)
    (hp : p ∈ spatialPolarDomain) :
    HasFDerivWithinAt spatialPolarChart (spatialPolarDerivative p) spatialPolarDomain p :=
  (hasFDerivAt_spatialPolarChart hp).hasFDerivWithinAt

/-- The nonnegative source formula, inherited from the general Jacobian endpoint.
The library endpoint even permits integrands without a measurability hypothesis. -/
theorem lintegral_spatialPolarChart (F : ℝ³ → ℝ≥0∞) :
    (∫⁻ x, F x ∂(volume : Measure ℝ³)) =
      ∫⁻ p in spatialPolarDomain, ENNReal.ofReal ((p 0) ^ 2) * F (spatialPolarChart p) := by
  calc
    (∫⁻ x, F x ∂(volume : Measure ℝ³)) =
        ∫⁻ x in spatialPolarChart '' spatialPolarDomain, F x := by
      rw [volume_restrict_spatialPolarImage]
    _ = ∫⁻ p in spatialPolarDomain,
        ENNReal.ofReal |(spatialPolarDerivative p).det| * F (spatialPolarChart p) :=
      lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
        isOpen_spatialPolarDomain.measurableSet spatialPolar_hasFDerivWithinAt
        injOn_spatialPolarChart F
    _ = _ := by
      apply setLIntegral_congr_fun isOpen_spatialPolarDomain.measurableSet
      intro p hp
      dsimp only
      rw [show |(spatialPolarDerivative p).det| = (p 0) ^ 2 from
        abs_det_spatialPolarDerivative hp]

/-- Full-space complex integrability is equivalent to integrability with the
actual radial Jacobian on the chart domain. -/
theorem integrable_spatialPolarChart_iff (F : ℝ³ → ℂ) :
    Integrable F (volume : Measure ℝ³) ↔
      IntegrableOn (fun p => ((p 0) ^ 2 : ℝ) • F (spatialPolarChart p))
        spatialPolarDomain volume := by
  have he := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    isOpen_spatialPolarDomain.measurableSet spatialPolar_hasFDerivWithinAt
    injOn_spatialPolarChart F
  change Integrable F ((volume : Measure ℝ³).restrict
    (spatialPolarChart '' spatialPolarDomain)) ↔ _ at he
  rw [volume_restrict_spatialPolarImage] at he
  apply he.trans
  apply integrableOn_congr_fun _ isOpen_spatialPolarDomain.measurableSet
  intro p hp
  dsimp only
  rw [show |(spatialPolarDerivative p).det| = (p 0) ^ 2 from
    abs_det_spatialPolarDerivative hp]

/-- The complex source formula; integrable inputs are covered by the preceding
integrability equivalence. As in the library, this also holds for totalized integrals. -/
theorem integral_spatialPolarChart (F : ℝ³ → ℂ) :
    (∫ x, F x ∂(volume : Measure ℝ³)) =
      ∫ p in spatialPolarDomain, ((p 0) ^ 2 : ℝ) • F (spatialPolarChart p) := by
  calc
    (∫ x, F x ∂(volume : Measure ℝ³)) =
        ∫ x in spatialPolarChart '' spatialPolarDomain, F x := by
      rw [volume_restrict_spatialPolarImage]
    _ = ∫ p in spatialPolarDomain,
        |(spatialPolarDerivative p).det| • F (spatialPolarChart p) :=
      integral_image_eq_integral_abs_det_fderiv_smul volume
        isOpen_spatialPolarDomain.measurableSet spatialPolar_hasFDerivWithinAt
        injOn_spatialPolarChart F
    _ = _ := by
      apply setIntegral_congr_fun isOpen_spatialPolarDomain.measurableSet
      intro p hp
      dsimp only
      rw [show |(spatialPolarDerivative p).det| = (p 0) ^ 2 from
        abs_det_spatialPolarDerivative hp]

end StrongCoupling.Analysis.Riesz

end

section

open MeasureTheory Set
open scoped ENNReal Topology

namespace StrongCoupling.Analysis.Riesz

/-- The chart domain becomes exactly the product of the three source intervals. -/
lemma spatialPolarTuple_preimage_domain :
    euclideanTripleEquiv ⁻¹' spatialPolarDomain =
      Ioi (0 : ℝ) ×ˢ (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) := by
  ext t
  change (0 < t.1 ∧ -1 < t.2.1 ∧ t.2.1 < 1 ∧ -Real.pi < t.2.2 ∧ t.2.2 < Real.pi) ↔
    (0 < t.1 ∧ ((-1 < t.2.1 ∧ t.2.1 < 1) ∧ (-Real.pi < t.2.2 ∧ t.2.2 < Real.pi)))
  simp only [and_assoc]

private lemma spatialPolarTuple_restrict_volume :
    (volume : Measure (ℝ × (ℝ × ℝ))).restrict
      (euclideanTripleEquiv ⁻¹' spatialPolarDomain) =
      ((volume : Measure ℝ).restrict (Ioi 0)).prod
        (((volume : Measure ℝ).restrict (Ioo (-1) 1)).prod
          ((volume : Measure ℝ).restrict (Ioo (-Real.pi) Real.pi))) := by
  rw [spatialPolarTuple_preimage_domain]
  simp only [Measure.prod_restrict]
  rw [Measure.volume_eq_prod ℝ (ℝ × ℝ), Measure.volume_eq_prod ℝ ℝ]

/-- Fubini on the chart domain, in the specified scalar coordinate order. -/
theorem integral_spatialPolarDomain_eq_iterated
    (H : ℝ³ → ℂ) (hH : IntegrableOn H spatialPolarDomain volume) :
    (∫ p in spatialPolarDomain, H p) =
      ∫ r in Ioi (0 : ℝ), ∫ u in Ioo (-1 : ℝ) 1,
        ∫ θ in Ioo (-Real.pi) Real.pi, H (euclideanTripleEquiv (r, u, θ)) := by
  have hmp := measurePreserving_euclideanTripleEquiv
  have he := hmp.setIntegral_preimage_emb euclideanTripleEquiv.measurableEmbedding
    H spatialPolarDomain
  have ht := (hmp.integrableOn_comp_preimage
    euclideanTripleEquiv.measurableEmbedding).mpr hH
  change Integrable (fun t => H (euclideanTripleEquiv t))
    ((volume : Measure (ℝ × (ℝ × ℝ))).restrict
      (euclideanTripleEquiv ⁻¹' spatialPolarDomain)) at ht
  rw [spatialPolarTuple_restrict_volume] at ht
  rw [← he]
  change (∫ t, H (euclideanTripleEquiv t)
    ∂(volume : Measure (ℝ × (ℝ × ℝ))).restrict
      (euclideanTripleEquiv ⁻¹' spatialPolarDomain)) = _
  rw [spatialPolarTuple_restrict_volume, integral_prod _ ht]
  apply integral_congr_ae
  filter_upwards [ht.prod_right_ae] with r hr
  exact integral_prod _ hr

/-- Tonelli on the same domain for a nonnegative measurable integrand. -/
theorem lintegral_spatialPolarDomain_eq_iterated
    (H : ℝ³ → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ p in spatialPolarDomain, H p) =
      ∫⁻ r in Ioi (0 : ℝ), ∫⁻ u in Ioo (-1 : ℝ) 1,
        ∫⁻ θ in Ioo (-Real.pi) Real.pi, H (euclideanTripleEquiv (r, u, θ)) := by
  have hmp := measurePreserving_euclideanTripleEquiv
  have he := hmp.setLIntegral_comp_preimage_emb euclideanTripleEquiv.measurableEmbedding
    H spatialPolarDomain
  rw [← he]
  change (∫⁻ t, H (euclideanTripleEquiv t)
    ∂(volume : Measure (ℝ × (ℝ × ℝ))).restrict
      (euclideanTripleEquiv ⁻¹' spatialPolarDomain)) = _
  rw [spatialPolarTuple_restrict_volume]
  have hm : Measurable (fun t : ℝ × (ℝ × ℝ) => H (euclideanTripleEquiv t)) :=
    hH.comp euclideanTripleEquiv.measurable
  rw [lintegral_prod (fun t : ℝ × (ℝ × ℝ) => H (euclideanTripleEquiv t))
    hm.aemeasurable]
  apply lintegral_congr
  intro r
  have hmr : Measurable (fun t : ℝ × ℝ => H (euclideanTripleEquiv (r, t))) :=
    hm.comp (measurable_const.prodMk measurable_id)
  exact lintegral_prod (fun t : ℝ × ℝ => H (euclideanTripleEquiv (r, t)))
    hmr.aemeasurable

/-- The source spatial point is the already constructed chart on `(r,u,θ)`. -/
def spatialPolarPoint (r u θ : ℝ) : ℝ³ :=
  spatialPolarChart (euclideanTripleEquiv (r, u, θ))

private lemma measurable_spatialPolarChart : Measurable spatialPolarChart := by
  apply Continuous.measurable
  unfold spatialPolarChart
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i <;> fun_prop

/-- The nonnegative three-dimensional polar formula, with ordinary scalar measures. -/
theorem lintegral_spatialPolarChart_eq_iterated
    (F : ℝ³ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x, F x ∂(volume : Measure ℝ³)) =
      ∫⁻ r in Ioi (0 : ℝ), ∫⁻ u in Ioo (-1 : ℝ) 1,
        ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (r ^ 2) * F (spatialPolarPoint r u θ) := by
  rw [lintegral_spatialPolarChart]
  have hm : Measurable (fun p : ℝ³ =>
      ENNReal.ofReal ((p 0) ^ 2) * F (spatialPolarChart p)) :=
    ((ENNReal.continuous_ofReal.comp ((EuclideanSpace.proj 0 :
      ℝ³ →L[ℝ] ℝ).continuous.pow 2)).measurable).mul
      (hF.comp measurable_spatialPolarChart)
  exact lintegral_spatialPolarDomain_eq_iterated _ hm

/-- The integrable complex three-dimensional polar formula in source coordinate order. -/
theorem integral_spatialPolarChart_eq_iterated
    (F : ℝ³ → ℂ) (hF : Integrable F volume) :
    (∫ x, F x ∂(volume : Measure ℝ³)) =
      ∫ r in Ioi (0 : ℝ), ∫ u in Ioo (-1 : ℝ) 1,
        ∫ θ in Ioo (-Real.pi) Real.pi, (r ^ 2 : ℝ) • F (spatialPolarPoint r u θ) := by
  rw [integral_spatialPolarChart]
  exact integral_spatialPolarDomain_eq_iterated _ ((integrable_spatialPolarChart_iff F).mp hF)

end StrongCoupling.Analysis.Riesz

end

section

open MeasureTheory Set
open scoped ENNReal

namespace StrongCoupling.Analysis.Riesz

lemma norm_spatialPolarPoint {r u θ : ℝ} (hr : 0 < r)
    (hu : u ∈ Ioo (-1 : ℝ) 1) (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    ‖spatialPolarPoint r u θ‖ = r := by
  have hp : euclideanTripleEquiv (r, u, θ) ∈ spatialPolarDomain := by
    change 0 < r ∧ -1 < u ∧ u < 1 ∧ -Real.pi < θ ∧ θ < Real.pi
    exact ⟨hr, hu.1, hu.2, hθ.1, hθ.2⟩
  exact norm_spatialPolarChart hp

private lemma angular_ennreal_constant :
    ENNReal.ofReal (4 * Real.pi) = (2 : ℝ≥0∞) * ENNReal.ofReal (2 * Real.pi) := by
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  ring

private lemma angular_real_volume :
    (volume : Measure ℝ).real (Ioo (-Real.pi) Real.pi) = 2 * Real.pi := by
  change ((volume : Measure ℝ) (Ioo (-Real.pi) Real.pi)).toReal = _
  rw [Real.volume_Ioo, ENNReal.toReal_ofReal
    (show 0 ≤ Real.pi - (-Real.pi) by linarith [Real.pi_pos])]
  ring

private lemma height_real_volume : (volume : Measure ℝ).real (Ioo (-1 : ℝ) 1) = 2 := by
  change ((volume : Measure ℝ) (Ioo (-1 : ℝ) 1)).toReal = _
  rw [Real.volume_Ioo]
  norm_num

private lemma lintegral_radial_angular (F : ℝ → ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    (∫⁻ u in Ioo (-1 : ℝ) 1, ∫⁻ θ in Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal (r ^ 2) * F ‖spatialPolarPoint r u θ‖) =
      ENNReal.ofReal (4 * Real.pi) * (ENNReal.ofReal (r ^ 2) * F r) := by
  calc
    (∫⁻ u in Ioo (-1 : ℝ) 1, ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (r ^ 2) * F ‖spatialPolarPoint r u θ‖) =
        ∫⁻ _u in Ioo (-1 : ℝ) 1, ∫⁻ _θ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (r ^ 2) * F r := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro u hu
      dsimp only
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro θ hθ
      dsimp only
      rw [norm_spatialPolarPoint hr hu hθ]
    _ = _ := by
      rw [setLIntegral_const, setLIntegral_const, Real.volume_Ioo, Real.volume_Ioo]
      rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, angular_ennreal_constant]
      norm_num
      ring

/-- Radial integration on three-dimensional volume for nonnegative
measurable functions, with the source's exact factor `4π`. -/
theorem lintegral_radial_spatial (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x : ℝ³, F ‖x‖) =
      ENNReal.ofReal (4 * Real.pi) *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * F r := by
  rw [lintegral_spatialPolarChart_eq_iterated
    (fun x : ℝ³ => F ‖x‖) (hF.comp continuous_norm.measurable)]
  calc
    (∫⁻ r in Ioi (0 : ℝ), ∫⁻ u in Ioo (-1 : ℝ) 1,
        ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (r ^ 2) * F ‖spatialPolarPoint r u θ‖) =
        ∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal (4 * Real.pi) * (ENNReal.ofReal (r ^ 2) * F r) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro r hr
      dsimp only
      exact lintegral_radial_angular F hr
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

private lemma integral_radial_angular (F : ℝ → ℂ) {r : ℝ} (hr : 0 < r) :
    (∫ u in Ioo (-1 : ℝ) 1, ∫ θ in Ioo (-Real.pi) Real.pi,
      (r ^ 2 : ℝ) • F ‖spatialPolarPoint r u θ‖) =
      (4 * Real.pi : ℝ) • ((r ^ 2 : ℝ) • F r) := by
  calc
    (∫ u in Ioo (-1 : ℝ) 1, ∫ θ in Ioo (-Real.pi) Real.pi,
        (r ^ 2 : ℝ) • F ‖spatialPolarPoint r u θ‖) =
        ∫ _u in Ioo (-1 : ℝ) 1, ∫ _θ in Ioo (-Real.pi) Real.pi,
          (r ^ 2 : ℝ) • F r := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro u hu
      dsimp only
      apply setIntegral_congr_fun measurableSet_Ioo
      intro θ hθ
      dsimp only
      rw [norm_spatialPolarPoint hr hu hθ]
    _ = _ := by
      rw [setIntegral_const, setIntegral_const, angular_real_volume, height_real_volume,
        smul_smul]
      congr 1
      ring

/-- Radial integration for a complex function whose spatial representative
is integrable. The scalar integral uses ordinary real-line Lebesgue measure. -/
theorem integral_radial_spatial (F : ℝ → ℂ)
    (hF : Integrable (fun x : ℝ³ => F ‖x‖) volume) :
    (∫ x : ℝ³, F ‖x‖) =
      (4 * Real.pi : ℝ) • ∫ r in Ioi (0 : ℝ), (r ^ 2 : ℝ) • F r := by
  rw [integral_spatialPolarChart_eq_iterated _ hF]
  calc
    (∫ r in Ioi (0 : ℝ), ∫ u in Ioo (-1 : ℝ) 1,
        ∫ θ in Ioo (-Real.pi) Real.pi,
          (r ^ 2 : ℝ) • F ‖spatialPolarPoint r u θ‖) =
        ∫ r in Ioi (0 : ℝ), (4 * Real.pi : ℝ) • ((r ^ 2 : ℝ) • F r) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      dsimp only
      exact integral_radial_angular F hr
    _ = _ := integral_smul _ _

end StrongCoupling.Analysis.Riesz

end
