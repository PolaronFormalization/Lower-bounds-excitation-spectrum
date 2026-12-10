import ExcitationLowerBound.Electron.Localization.ElectronLocalizationCutoffInteractionIntegral
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Basic

/-!
# Electron Localization Form Norm Integral
-/

section

/-! Exact transport of the complete physical root-number action through the
electron localization multiplier, followed by its averaged norm identity. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- The actual root-number output of a localized free-form vector is the
localization of its original root-number output, at every center. -/
theorem electronLocalization_form_rootNumber_action (L : ℝ)
    (y : Spatial.EuclideanSpace3) (u : FreeFormDomain)
    (hr : u.val ∈ (physicalNumberPower (1/2 : ℝ)).domain) :
    physicalNumberPower (1/2 : ℝ)
      ⟨electronLocalization L y u.val, electronLocalization_form_rootNumber_domain L y u⟩ =
      electronLocalization L y (physicalNumberPower (1/2 : ℝ) ⟨u.val, hr⟩) := by
  let hloc := electronLocalization_form_rootNumber_domain L y u
  let N := physicalNumberPower (1/2 : ℝ) ⟨u.val, hr⟩
  let Ny := physicalNumberPower (1/2 : ℝ)
    ⟨electronLocalization L y u.val, hloc⟩
  have hcoord := bochnerDiagonal_coordinates (volume : Measure Spatial.EuclideanSpace3)
    Sector (numberPowerCoefficient (1/2 : ℝ))
    ⟨electronLocalization L y u.val, hloc⟩
  have hbase := bochnerDiagonal_coordinates (volume : Measure Spatial.EuclideanSpace3)
    Sector (numberPowerCoefficient (1/2 : ℝ)) ⟨u.val, hr⟩
  apply Lp.ext
  filter_upwards [hcoord, hbase, electronLocalization_ae L y u.val,
    electronLocalization_ae L y N] with x hc hb hu hN
  apply lp.ext
  funext n
  have hc' : Ny x n = (numberPowerCoefficient (1/2 : ℝ) n : ℂ) •
      (electronLocalization L y u.val) x n := by
    simpa only [Ny, physicalNumberPower, bochnerNumberPower] using hc n
  have hb' : N x n = (numberPowerCoefficient (1/2 : ℝ) n : ℂ) • u.val x n := by
    simpa only [N, physicalNumberPower, bochnerNumberPower] using hb n
  have hu' : (electronLocalization L y u.val) x n =
      (electronLocalizationCoefficient L y x : ℂ) • u.val x n :=
    congrArg (fun z : BosonicFockSpace => z n) hu
  have hN' : (electronLocalization L y N) x n =
      (electronLocalizationCoefficient L y x : ℂ) • N x n :=
    congrArg (fun z : BosonicFockSpace => z n) hN
  rw [hc', hu', hN', hb']
  simp only [smul_smul]
  ring

/-- The complete physical root-number energy is exactly preserved after
integrating over all electron-localization centers. -/
theorem electronLocalization_form_rootNumber_integral (L : ℝ) (hL : 0 < L)
    (u : FreeFormDomain)
    (hr : u.val ∈ (physicalNumberPower (1/2 : ℝ)).domain) :
    Integrable (fun y : Spatial.EuclideanSpace3 =>
      ‖physicalNumberPower (1/2 : ℝ)
        ⟨electronLocalization L y u.val,
          electronLocalization_form_rootNumber_domain L y u⟩‖ ^ 2) volume ∧
    (∫ y : Spatial.EuclideanSpace3,
      ‖physicalNumberPower (1/2 : ℝ)
        ⟨electronLocalization L y u.val,
          electronLocalization_form_rootNumber_domain L y u⟩‖ ^ 2 ∂volume) =
      ‖physicalNumberPower (1/2 : ℝ) ⟨u.val, hr⟩‖ ^ 2 := by
  let N := physicalNumberPower (1/2 : ℝ) ⟨u.val, hr⟩
  have heq (y : Spatial.EuclideanSpace3) :
      ‖physicalNumberPower (1/2 : ℝ)
        ⟨electronLocalization L y u.val,
          electronLocalization_form_rootNumber_domain L y u⟩‖ ^ 2 =
        ‖electronLocalization L y N‖ ^ 2 :=
    congrArg (fun z : ElectronPhononSpace => ‖z‖ ^ 2)
      (electronLocalization_form_rootNumber_action L y u hr)
  have hm := electronLocalization_mass_resolution L hL N
  constructor
  · simpa only [← heq] using hm.1
  · simp_rw [heq]
    exact hm.2

end Spatial.Analysis

end
end

section

/-! The exact original radial electron momentum norm is the sum of the three
coordinate momentum graph-output norms. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- Coordinate graph outputs determine the actual physical radial momentum
norm, with no cutoff or interaction assumption. -/
theorem freeMomentumModulus_norm_sq_of_coordinate_graph
    (v : ElectronPhononSpace) (hr : v ∈ freeMomentumModulus.domain)
    (d : Fin 3 → ElectronPhononSpace)
    (hg : ∀ j : Fin 3, (v, (-Complex.I) • d j) ∈
      (momentumOperator (H := BosonicFockSpace) j).graph) :
    ‖freeMomentumModulus ⟨v, hr⟩‖ ^ 2 =
      ∑ j : Fin 3, ‖d j‖ ^ 2 := by
  have hr' : v ∈ (absoluteMomentumPower (H := BosonicFockSpace) 1).domain := by
    simpa only [← freeMomentumModulus_eq_absoluteMomentumPower] using hr
  have hgraph : (v, freeMomentumModulus ⟨v, hr⟩) ∈
      (absoluteMomentumPower (H := BosonicFockSpace) 1).graph := by
    rw [← freeMomentumModulus_eq_absoluteMomentumPower]
    exact freeMomentumModulus.mem_graph ⟨v, hr⟩
  have hnorm := smoothCoreAbsoluteMomentum_norm_sq v
    (freeMomentumModulus ⟨v, hr⟩) (fun j => (-Complex.I) • d j)
    hgraph hg
  simpa only [norm_smul, norm_neg, Complex.norm_I, one_mul] using hnorm

/-- Direct coordinate-output version used for the unlocalized reference state. -/
theorem freeMomentumModulus_norm_sq_of_graph
    (v : ElectronPhononSpace) (hr : v ∈ freeMomentumModulus.domain)
    (d : Fin 3 → ElectronPhononSpace)
    (hg : ∀ j : Fin 3, (v, d j) ∈
      (momentumOperator (H := BosonicFockSpace) j).graph) :
    ‖freeMomentumModulus ⟨v, hr⟩‖ ^ 2 =
      ∑ j : Fin 3, ‖d j‖ ^ 2 := by
  have hgraph : (v, freeMomentumModulus ⟨v, hr⟩) ∈
      (absoluteMomentumPower (H := BosonicFockSpace) 1).graph := by
    rw [← freeMomentumModulus_eq_absoluteMomentumPower]
    exact freeMomentumModulus.mem_graph ⟨v, hr⟩
  exact smoothCoreAbsoluteMomentum_norm_sq v (freeMomentumModulus ⟨v, hr⟩)
    d hgraph hg

end Spatial.Analysis

end
end

section

/-! Averaged exact radial electron kinetic energy after localization, with
the genuine physical radial operator and its actual domain. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- Radial kinetic energy of the localized original vector, defined as zero
outside its radial operator domain (a null set for free-form inputs). -/
def electronLocalizationRadialEnergy (L : ℝ) (y : Spatial.EuclideanSpace3)
    (u : FreeFormDomain) : ℝ := by
  classical
  exact if hr : electronLocalization L y u.val ∈ freeMomentumModulus.domain then
    ‖freeMomentumModulus ⟨electronLocalization L y u.val, hr⟩‖ ^ 2 else 0

/-- The radial kinetic energy is integrable in the center variable and has
the exact source IMS error. -/
theorem electronLocalization_form_radial_integral (L : ℝ) (hL : 0 < L)
    (u : FreeFormDomain) :
    Integrable (fun y => electronLocalizationRadialEnergy L y u) volume ∧
    (∫ y : Spatial.EuclideanSpace3, electronLocalizationRadialEnergy L y u ∂volume) =
      ‖freeMomentumModulus
        ⟨u.val, freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖ ^ 2 +
      (L⁻¹ ^ 2 * ∑ j : Fin 3,
        ∫ z, electronLocalizationProfileDerivative j z ^ 2 ∂volume) * ‖u.val‖ ^ 2 := by
  obtain ⟨d, hgraph, hsum⟩ := electronLocalization_form_center_kinetic_coordinates L hL u
  have hpoint : (fun y => electronLocalizationRadialEnergy L y u) =ᵐ[volume]
      (fun y => ∑ j : Fin 3, ‖d j y‖ ^ 2) := by
    filter_upwards [hgraph, electronLocalization_form_radial_domain_ae L hL u] with y hy hr
    rw [electronLocalizationRadialEnergy, dite_eq_left hr]
    exact freeMomentumModulus_norm_sq_of_coordinate_graph
      (electronLocalization L y u.val) hr (fun j => d j y) hy
  have hDi (j : Fin 3) : Integrable (fun y => ‖d j y‖ ^ 2) volume :=
    (Lp.memLp (d j)).integrable_norm_pow (p := 2) (by norm_num)
  have hsumI : Integrable (fun y => ∑ j : Fin 3, ‖d j y‖ ^ 2) volume :=
    integrable_finsetSum Finset.univ (fun j _ => hDi j)
  have hEi : Integrable (fun y => electronLocalizationRadialEnergy L y u) volume :=
    hsumI.congr hpoint.symm
  refine ⟨hEi, ?_⟩
  rw [integral_congr_ae hpoint]
  rw [integral_finsetSum Finset.univ (fun j _ => hDi j)]
  have hsumD : (∑ j : Fin 3, ∫ y, ‖d j y‖ ^ 2 ∂volume) =
      ∑ j : Fin 3, ‖d j‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro j _
    exact (l2_norm_sq (𝕜 := ℂ) (d j)).symm
  rw [hsumD, hsum]
  have hbase : ‖freeMomentumModulus
      ⟨u.val, freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖ ^ 2 =
      ∑ j : Fin 3,
        ‖momentumOperator (H := BosonicFockSpace) j
          ⟨u.val, (electronLocalization_form_momentum_domination j u).choose⟩‖ ^ 2 := by
    apply freeMomentumModulus_norm_sq_of_graph u.val
      (freeForm_momentum_mem (show freeFormOperator.domain from u))
    intro j
    exact (momentumOperator (H := BosonicFockSpace) j).mem_graph
      ⟨u.val, (electronLocalization_form_momentum_domination j u).choose⟩
  rw [hbase]

end Spatial.Analysis

end
end

section

/-! Exact averaged free quadratic energy for the actual original
ElectronPhononSpace localization. Interaction and UV errors are separate. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

private def electronLocalizationOriginalRootInput (u : FreeFormDomain) :
    (physicalNumberPower (1/2 : ℝ)).domain :=
  ⟨u.val, by
    rw [← freeRootNumber_eq]
    exact freeForm_rootNumber_mem (show freeFormOperator.domain from u)⟩

/-- Complete free quadratic energy of a localized original-space vector,
using the actual radial and root-number operators. -/
def electronLocalizationFreeQuadratic (L : ℝ) (y : Spatial.EuclideanSpace3)
    (u : FreeFormDomain) : ℝ :=
  ‖electronLocalization L y u.val‖ ^ 2 +
    electronLocalizationRadialEnergy L y u +
    ‖physicalNumberPower (1/2 : ℝ)
      ⟨electronLocalization L y u.val,
        electronLocalization_form_rootNumber_domain L y u⟩‖ ^ 2

/-- Exact center-integrated free quadratic IMS. The complete root-number
term is unchanged and the sole error is the spatial kinetic cutoff term. -/
theorem electronLocalization_free_quadratic_integral (L : ℝ) (hL : 0 < L)
    (u : FreeFormDomain) :
    Integrable (electronLocalizationFreeQuadratic L · u) volume ∧
    (∫ y : Spatial.EuclideanSpace3,
      electronLocalizationFreeQuadratic L y u ∂volume) =
      ‖u.val‖ ^ 2 +
        ‖freeMomentumModulus
          ⟨u.val, freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖ ^ 2 +
        ‖physicalNumberPower (1/2 : ℝ) (electronLocalizationOriginalRootInput u)‖ ^ 2 +
        (L⁻¹ ^ 2 * ∑ j : Fin 3,
          ∫ z, electronLocalizationProfileDerivative j z ^ 2 ∂volume) * ‖u.val‖ ^ 2 := by
  have hm := electronLocalization_mass_resolution L hL u.val
  have hr := electronLocalization_form_radial_integral L hL u
  have hn := electronLocalization_form_rootNumber_integral L hL u
    (electronLocalizationOriginalRootInput u).property
  constructor
  · exact (hm.1.add hr.1).add hn.1
  · have hfirst := integral_add (hm.1.add hr.1) hn.1
    have hsecond := integral_add hm.1 hr.1
    change (∫ y : Spatial.EuclideanSpace3,
      (‖electronLocalization L y u.val‖ ^ 2 + electronLocalizationRadialEnergy L y u) +
        ‖physicalNumberPower (1/2 : ℝ)
          ⟨electronLocalization L y u.val,
            electronLocalization_form_rootNumber_domain L y u⟩‖ ^ 2 ∂volume) = _
    calc
      _ = (∫ y : Spatial.EuclideanSpace3,
          ‖electronLocalization L y u.val‖ ^ 2 + electronLocalizationRadialEnergy L y u ∂volume) +
          ∫ y : Spatial.EuclideanSpace3,
            ‖physicalNumberPower (1/2 : ℝ)
              ⟨electronLocalization L y u.val,
                electronLocalization_form_rootNumber_domain L y u⟩‖ ^ 2 ∂volume := by
        simpa only [Pi.add_apply] using hfirst
      _ = (∫ y : Spatial.EuclideanSpace3, ‖electronLocalization L y u.val‖ ^ 2 ∂volume) +
          (∫ y : Spatial.EuclideanSpace3, electronLocalizationRadialEnergy L y u ∂volume) +
          (∫ y : Spatial.EuclideanSpace3,
            ‖physicalNumberPower (1/2 : ℝ)
              ⟨electronLocalization L y u.val,
                electronLocalization_form_rootNumber_domain L y u⟩‖ ^ 2 ∂volume) := by
        rw [hsecond]
      _ = _ := by
        rw [hm.2, hr.2, hn.2]
        have hroot :
            (⟨u.val, (electronLocalizationOriginalRootInput u).property⟩ :
              (physicalNumberPower (1/2 : ℝ)).domain) =
              electronLocalizationOriginalRootInput u := by
          apply Subtype.ext
          rfl
        rw [hroot]
        ring

end Spatial.Analysis

end
end

section

/-! Center integrability of the exact original free-form graph norm. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- At a regular localization center, the graph norm is exactly the
physical mass, radial kinetic, and complete root-number energy. -/
theorem electronLocalization_form_norm_sq_at
    (L : ℝ) (y : Spatial.EuclideanSpace3) (u : FreeFormDomain)
    (hy : electronLocalization L y u.val ∈ freeFormOperator.domain) :
    ‖electronLocalizationFormAt L y u‖ ^ 2 =
      electronLocalizationFreeQuadratic L y u := by
  classical
  let uy : FreeFormDomain := electronLocalizationFormAt L y u
  have hv : uy.val = electronLocalization L y u.val := by
    change (if h : electronLocalization L y u.val ∈ freeFormOperator.domain then
      (⟨electronLocalization L y u.val, h⟩ : FreeFormDomain) else 0).val = _
    rw [dite_eq_left hy]
  have hn := freeForm_norm_identity uy
  have hr : uy.val ∈ freeMomentumModulus.domain :=
    freeForm_momentum_mem (show freeFormOperator.domain from uy)
  have hroot := electronLocalization_form_rootNumber_domain L y u
  let rootOutput : ElectronPhononSpace := freeRootNumber
    ⟨uy.val, freeForm_rootNumber_mem (show freeFormOperator.domain from uy)⟩
  have hrootGraph : (uy.val, rootOutput) ∈ freeRootNumber.graph :=
    (freeRootNumber).mem_graph
      ⟨uy.val, freeForm_rootNumber_mem (show freeFormOperator.domain from uy)⟩
  have hgraphEq := congrArg
    (fun T : ElectronPhononSpace →ₗ.[ℂ] ElectronPhononSpace => T.graph)
    freeRootNumber_eq
  rw [hgraphEq] at hrootGraph
  have hrootEq :
      rootOutput =
      physicalNumberPower (1/2 : ℝ)
        ⟨electronLocalization L y u.val, hroot⟩ := by
    exact (physicalNumberPower (1/2 : ℝ)).mem_graph_snd_inj
      hrootGraph ((physicalNumberPower (1/2 : ℝ)).mem_graph
        ⟨electronLocalization L y u.val, hroot⟩) hv
  change ‖uy‖ ^ 2 = ‖uy.val‖ ^ 2 +
    ‖freeMomentumModulus
      ⟨uy.val, freeForm_momentum_mem (show freeFormOperator.domain from uy)⟩‖ ^ 2 +
    ‖rootOutput‖ ^ 2 at hn
  rw [hrootEq] at hn
  have hr' : electronLocalization L y u.val ∈ freeMomentumModulus.domain := hv ▸ hr
  have hpinput :
      (⟨uy.val, freeForm_momentum_mem (show freeFormOperator.domain from uy)⟩ :
        freeMomentumModulus.domain) =
      ⟨electronLocalization L y u.val, hr'⟩ :=
    Subtype.ext hv
  have hnorm : ‖uy.val‖ ^ 2 = ‖electronLocalization L y u.val‖ ^ 2 :=
    congrArg (fun w : ElectronPhononSpace => ‖w‖ ^ 2) hv
  rw [hpinput, hnorm] at hn
  change ‖uy‖ ^ 2 =
    ‖electronLocalization L y u.val‖ ^ 2 +
      ‖freeMomentumModulus ⟨electronLocalization L y u.val, hr'⟩‖ ^ 2 +
      ‖physicalNumberPower (1/2 : ℝ)
        ⟨electronLocalization L y u.val, hroot⟩‖ ^ 2 at hn
  simpa only [electronLocalizationFreeQuadratic,
    electronLocalizationRadialEnergy, dite_eq_left hr'] using hn

/-- The localized original free-form norm squared has a finite center
integral, with the exact free quadratic energy as integrand. -/
theorem electronLocalization_form_norm_sq_integral (L : ℝ) (hL : 0 < L)
    (u : FreeFormDomain) :
    Integrable (fun y : Spatial.EuclideanSpace3 =>
      ‖electronLocalizationFormAt L y u‖ ^ 2) volume ∧
    (∫ y : Spatial.EuclideanSpace3,
      ‖electronLocalizationFormAt L y u‖ ^ 2 ∂volume) =
      ∫ y : Spatial.EuclideanSpace3,
        electronLocalizationFreeQuadratic L y u ∂volume := by
  classical
  have hpoint :
      (fun y : Spatial.EuclideanSpace3 =>
        ‖electronLocalizationFormAt L y u‖ ^ 2) =ᵐ[volume]
      (fun y : Spatial.EuclideanSpace3 =>
        electronLocalizationFreeQuadratic L y u) := by
    filter_upwards [electronLocalization_form_domain_ae L hL u] with y hy
    exact electronLocalization_form_norm_sq_at L y u hy
  have hquad := electronLocalization_free_quadratic_integral L hL u
  exact ⟨hquad.1.congr hpoint.symm, integral_congr_ae hpoint⟩

end Spatial.Analysis

end
end
