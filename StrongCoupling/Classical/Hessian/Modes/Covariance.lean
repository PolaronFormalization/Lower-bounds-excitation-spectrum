module

public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Hessian.Modes.Equation
public import StrongCoupling.Classical.Hessian.Modes.OddKernel
public import StrongCoupling.Classical.Hessian.Radial.Response
public import StrongCoupling.Analysis.Riesz.Newton

/-!
# Rotation covariance of the translation modes

The linearized form is invariant under orthogonal changes of variables.
Differentiate the profile along an arbitrary normal by combining its three
coordinate derivatives.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory
open scoped InnerProductSpace
namespace StrongCoupling.Pekar

private lemma translation_coulomb_orthogonal
    (ρ : ℝ³ → ℂ)
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (x : ℝ³) :
    coulombPotential (fun y => ρ (U y)) x = coulombPotential ρ (U x) := by
  unfold coulombPotential
  have he := (U.measurePreserving).integral_comp
    U.toHomeomorph.measurableEmbedding
    (fun y : ℝ³ => (‖U x - y‖⁻¹ : ℂ) * ρ y)
  calc
    _ = ∫ y : ℝ³,
        (‖U x - U y‖⁻¹ : ℂ) * ρ (U y) := by
          apply integral_congr_ae
          filter_upwards [] with y
          rw [← U.map_sub, U.norm_map]
    _ = _ := he

private lemma translation_unit_potential_orthogonal
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (x : ℝ³) :
    unitChoquardPotential (U x) = unitChoquardPotential x := by
  rw [unitChoquardPotential_radial_real,
    unitChoquardPotential_radial_real, U.norm_map]

private lemma translation_crossDensity_orthogonal
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (g : WeakSpace 1) :
    crossDensity unitChoquard (orthogonalIsometry U g)
      =ᵐ[volume]
        (fun x => crossDensity unitChoquard g (U x)) := by
  have hqU := (U.measurePreserving).quasiMeasurePreserving.ae
    unitChoquard_zeroth_ae
  have hg : (orthogonalIsometry U g).val (MultiIndex.zero 1)
      =ᵐ[volume] (fun x => g.val (MultiIndex.zero 1) (U x)) := by
    rw [orthogonalIsometry_zero]
    exact orthogonalPullback_ae U _
  filter_upwards [hg,
    unitChoquard_zeroth_ae, hqU] with x hg hq hqU
  change (orthogonalIsometry U g).val (MultiIndex.zero 1) x =
    g.val (MultiIndex.zero 1) (U x) at hg
  change unitChoquard.val (MultiIndex.zero 1) x =
    unitChoquardRepresentative x at hq
  change unitChoquard.val (MultiIndex.zero 1) (U x) =
    unitChoquardRepresentative (U x) at hqU
  unfold crossDensity
  rw [hg, hq, hqU,
    unitChoquardRepresentative_radial (U x) x (U.norm_map x)]

private lemma translation_linearizedCoulomb_orthogonal
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (g : WeakSpace 1) (x : ℝ³) :
    unitLinearizedCoulomb (orthogonalIsometry U g) x =
      unitLinearizedCoulomb g (U x) := by
  let ρ : ℝ³ → ℂ :=
    fun y => (crossDensity unitChoquard g y : ℂ)
  let σ : ℝ³ → ℂ :=
    fun y => (crossDensity unitChoquard
      (orthogonalIsometry U g) y : ℂ)
  have hd : σ =ᵐ[volume] (fun y => ρ (U y)) := by
    filter_upwards [translation_crossDensity_orthogonal U g] with y hy
    exact congrArg (fun t : ℝ => (t : ℂ)) hy
  have hpot : coulombPotential σ x =
      coulombPotential (fun y => ρ (U y)) x := by
    unfold coulombPotential
    apply integral_congr_ae
    filter_upwards [hd] with y hy
    exact congrArg (fun t : ℂ => (‖x - y‖⁻¹ : ℂ) * t) hy
  change coulombPotential σ x = coulombPotential ρ (U x)
  exact hpot.trans (translation_coulomb_orthogonal ρ U x)

private lemma translation_linearizedSource_orthogonal
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (g : WeakSpace 1) :
    unitLinearizedSource (orthogonalIsometry U g) =
      orthogonalPullback U (unitLinearizedSource g) := by
  apply Lp.ext
  have hg : (orthogonalIsometry U g).val (MultiIndex.zero 1)
      =ᵐ[volume] (fun x => g.val (MultiIndex.zero 1) (U x)) := by
    rw [orthogonalIsometry_zero]
    exact orthogonalPullback_ae U _
  have hsU := (U.measurePreserving).quasiMeasurePreserving.ae
    (unitLinearizedSource_ae g)
  filter_upwards [unitLinearizedSource_ae (orthogonalIsometry U g),
    orthogonalPullback_ae U (unitLinearizedSource g), hsU, hg]
      with x hs hp ht hx
  rw [hs, hp, ht, hx,
    translation_linearizedCoulomb_orthogonal U g x,
    translation_unit_potential_orthogonal U x,
    unitChoquardRepresentative_radial (U x) x (U.norm_map x)]

private lemma translation_testPairing_graph_inner
    (g k : WeakSpace 1) :
    unitLinearizedTestPairing g k =
      ⟪g, k⟫_ℂ -
        ⟪unitLinearizedSource g, k.val (MultiIndex.zero 1)⟫_ℂ := by
  have hinner : ⟪g, k⟫_ℂ =
      ⟪gradientMap g, gradientMap k⟫_ℂ +
        ⟪g.val (MultiIndex.zero 1),
          k.val (MultiIndex.zero 1)⟫_ℂ := by
    change ⟪g.val, k.val⟫_ℂ = _
    rw [PiLp.inner_apply, sum_firstOrderIndex, PiLp.inner_apply]
    simp only [gradientMap_apply]
    ring
  rw [unitLinearizedTestPairing, hinner]

theorem halfSpaceGround_testPairing_orthogonal
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (g k : WeakSpace 1) :
    unitLinearizedTestPairing (orthogonalIsometry U g)
      (orthogonalIsometry U k) = unitLinearizedTestPairing g k := by
  rw [translation_testPairing_graph_inner,
    translation_testPairing_graph_inner,
    (orthogonalIsometry U).inner_map_map,
    translation_linearizedSource_orthogonal,
    orthogonalIsometry_zero,
    (orthogonalPullback U).inner_map_map]

theorem halfSpaceForm_orthogonal
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (h k : RealWeakSpace 1) :
    unitLinearizedRealForm (realOrthogonalIsometry U h)
      (realOrthogonalIsometry U k) = unitLinearizedRealForm h k := by
  change (unitLinearizedTestPairing
    (orthogonalIsometry U (RealWeakSpace.toComplex h))
    (orthogonalIsometry U (RealWeakSpace.toComplex k))).re = _
  exact congrArg Complex.re (halfSpaceGround_testPairing_orthogonal U _ _)

theorem halfSpaceGround_realNull_orthogonal
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (h : RealWeakSpace 1)
    (hnull : ∀ k : RealWeakSpace 1, unitLinearizedRealForm h k = 0) :
    ∀ k : RealWeakSpace 1,
      unitLinearizedRealForm (realOrthogonalIsometry U h) k = 0 := by
  intro k
  have he := halfSpaceForm_orthogonal U h
    ((realOrthogonalIsometry U).symm k)
  rw [(realOrthogonalIsometry U).apply_symm_apply,
    hnull] at he
  exact he

end StrongCoupling.Pekar

end

section

namespace StrongCoupling.Pekar

theorem translationMode_axis_sum
    (n : ℝ³) (hn : ‖n‖ = 1) :
    translationMode n hn =
      ∑ j : Fin 3, (n j : ℝ) •
        translationMode (axis j)
          (axis_norm j) := by
  have hm (v : ℝ³) (hv : ‖v‖ = 1) :
      (translationMode v hv).val =
        -(halfSpaceModeSobolev v).val := by
    have he := congrArg (fun g : WeakSpace 1 => g.val)
      (halfSpaceGround_realMode_toComplex v hv)
    change (halfSpaceGround_realMode v hv).val =
      (halfSpaceModeSobolev v).val at he
    change (-halfSpaceGround_realMode v hv).val = _
    rw [Submodule.coe_neg, he]
  apply Subtype.ext
  change (translationMode n hn).val =
    (Submodule.subtype (realWeakGraph 1))
      (∑ j : Fin 3, (n j : ℝ) •
        translationMode (axis j)
          (axis_norm j))
  rw [map_sum]
  simp only [map_smul, Submodule.subtype_apply, hm]
  have he := congrArg (fun g : WeakSpace 1 => g.val)
    (halfSpaceModeSobolev_eq_axis_sum n)
  change (halfSpaceModeSobolev n).val =
    (Submodule.subtype (weakGraph 1))
      (∑ j : Fin 3, (n j : ℝ) •
        halfSpaceModeSobolev (axis j)) at he
  rw [map_sum] at he
  simp only [Submodule.subtype_apply] at he
  rw [he]
  simp only [Submodule.coe_smul_of_tower, Finset.sum_neg_distrib, smul_neg]

end StrongCoupling.Pekar

end
