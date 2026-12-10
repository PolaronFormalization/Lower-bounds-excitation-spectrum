module

public import StrongCoupling.Analysis.MinMax.Basic
public import Mathlib.Algebra.Order.GroupWithZero.OrderIso
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-!
# Changes of representation and energy units

Transport the trial spaces through an ambient isometry and commute a
positive affine energy change with the two conditioned extrema.
-/

@[expose] public section

set_option autoImplicit false

open Metric MathPhys MathPhys.Form
open scoped Topology InnerProductSpace

namespace StrongCoupling.MinMax

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The form with quadratic energy `a * q[u] + c * ‖u‖²`. Explicit complex
real embeddings keep the coefficients in the existing form's scalar field. -/
noncomputable def affineForm (q : Form E) (a c : ℝ) :
    Form E :=
  Complex.ofReal a • q + Complex.ofReal c • innerₛₗ ℂ

theorem affineForm_apply (q : Form E) (a c : ℝ) (u v : E) :
    affineForm q a c u v = Complex.ofReal a * q u v + Complex.ofReal c * ⟪u, v⟫_ℂ := rfl

theorem diagonal_affineForm (q : Form E) (a c : ℝ) (u : E) :
    diagonal (affineForm q a c) u = a * diagonal q u + c * ‖u‖ ^ 2 := by
  rw [diagonal, affineForm_apply, inner_self_eq_norm_sq_to_K]
  simp [diagonal, pow_two]

theorem lower_bound_affineForm (q : Form E)
    {b a : ℝ} (hb : ∀ u, b * ‖u‖ ^ 2 ≤ diagonal q u) (ha : 0 ≤ a) (c : ℝ) (u : E) :
    (a * b + c) * ‖u‖ ^ 2 ≤ diagonal (affineForm q a c) u := by
  rw [diagonal_affineForm]
  nlinarith [mul_le_mul_of_nonneg_left (hb u) ha]

theorem unitEnergySet_affineForm (q : Form E)
    (a c : ℝ) (V : Submodule ℂ E) :
    unitEnergySet (affineForm q a c) V = (fun r : ℝ => a * r + c) '' unitEnergySet q V := by
  unfold unitEnergySet
  rw [Set.image_image]
  apply Set.image_congr
  intro u hu
  have hnorm : ‖(u : E)‖ = 1 := by
    simpa only [Submodule.norm_coe, mem_sphere_iff_norm, sub_zero] using hu
  simp only [diagonal_affineForm, hnorm, one_pow, mul_one]

/-- Positive affine changes commute with the supremum over a nonempty
finite-dimensional unit sphere. -/
theorem rayleighSup_affineForm (q : Form E)
    {a : ℝ} (ha : 0 < a) (c : ℝ) (V : Submodule ℂ E)
    [FiniteDimensional ℂ V] [Nontrivial V] :
    rayleighSup (affineForm q a c) V = a * rayleighSup q V + c := by
  let e : ℝ ≃o ℝ := (OrderIso.mulLeft₀ a ha).trans (OrderIso.addRight c)
  unfold rayleighSup
  rw [unitEnergySet_affineForm]
  exact (e.map_csSup' (unitEnergySet_nonempty q V) (unitEnergySet_bddAbove q V)).symm

/-- Positive affine changes commute with the nth min-max value. The source
form's lower bound and the existence of a trial space establish the real
conditional infimum before the order isomorphism is applied. -/
theorem value_affineForm (q : Form E)
    {a : ℝ} (ha : 0 < a) (c : ℝ) {b : ℝ}
    (hb : ∀ u, b * ‖u‖ ^ 2 ≤ diagonal q u) {n : ℕ} (hn : 0 < n)
    (htrial : (trialSubspaces (E := E) n).Nonempty) :
    value (affineForm q a c) n = a * value q n + c := by
  let e : ℝ ≃o ℝ := (OrderIso.mulLeft₀ a ha).trans (OrderIso.addRight c)
  have hset : rayleighSup (affineForm q a c) '' trialSubspaces (E := E) n =
      e '' (rayleighSup q '' trialSubspaces (E := E) n) := by
    rw [Set.image_image]
    apply Set.image_congr
    intro V hV
    let : FiniteDimensional ℂ V := hV.1
    let : Nontrivial V := Module.nontrivial_of_finrank_pos (by rw [hV.2]; exact hn)
    exact rayleighSup_affineForm q ha c V
  unfold value
  rw [hset]
  exact (e.map_csInf' (htrial.image _) (rayleighSup_values_bddBelow q hb hn)).symm

private lemma isometric_trial_unitEnergySet
    (q : Form E) (r : Form F)
    (e : E ≃ₗᵢ[ℂ] F) (he : ∀ u, diagonal r (e u) = diagonal q u)
    {n : ℕ} (V : Submodule ℂ E) (hV : V ∈ trialSubspaces (E := E) n) :
    ∃ W : Submodule ℂ F, W ∈ trialSubspaces (E := F) n ∧ unitEnergySet r W = unitEnergySet q V := by
  let : FiniteDimensional ℂ V := hV.1
  let T : V →ₗ[ℂ] F := e.toLinearMap.comp V.subtype
  have hT : Function.Injective T := e.injective.comp Subtype.val_injective
  let W := T.range
  have hW : W ∈ trialSubspaces (E := F) n :=
    ⟨inferInstance,(LinearMap.finrank_range_of_inj hT).trans hV.2⟩
  refine ⟨W,hW,?_⟩
  ext a
  constructor
  · rintro ⟨w,hw,ha⟩
    have hwn : ‖w‖ = 1 := by simpa only [mem_sphere_iff_norm,sub_zero] using hw
    obtain ⟨u,hu⟩ := w.property
    have hu' : e (u : E) = w.val := hu
    have hun : ‖u‖ = 1 := by
      calc
        ‖u‖ = ‖e (u : E)‖ := (e.norm_map _).symm
        _ = ‖w‖ := congrArg norm hu'
        _ = 1 := hwn
    refine ⟨u,by simpa only [mem_sphere_iff_norm,sub_zero] using hun,?_⟩
    have h := he (u : E)
    rw [hu'] at h
    exact h.symm.trans ha
  · rintro ⟨u,hu,ha⟩
    let w : W := ⟨e (u : E),⟨u,rfl⟩⟩
    have hun : ‖u‖ = 1 := by simpa only [mem_sphere_iff_norm,sub_zero] using hu
    have hwn : ‖w‖ = 1 := (e.norm_map (u : E)).trans hun
    exact ⟨w,by simpa only [mem_sphere_iff_norm,sub_zero] using hwn,(he (u : E)).trans ha⟩

/-- Isometric transport preserves every algebraic-form min--max value on the
original ambient-norm domains; no continuity or closedness is assumed. -/
theorem value_eq_of_linearIsometryEquiv
    (q : Form E) (r : Form F)
    (e : E ≃ₗᵢ[ℂ] F) (he : ∀ u, diagonal r (e u) = diagonal q u) (n : ℕ) :
    value r n = value q n := by
  have hei (v : F) : diagonal q (e.symm v) = diagonal r v := by
    simpa only [LinearIsometryEquiv.apply_symm_apply] using (he (e.symm v)).symm
  unfold value
  apply congrArg sInf
  ext a
  constructor
  · rintro ⟨W,hW,ha⟩
    obtain ⟨V,hV,hunit⟩ := isometric_trial_unitEnergySet r q e.symm hei W hW
    refine ⟨V,hV,?_⟩
    change sSup (unitEnergySet q V) = a
    rw [hunit]
    exact ha
  · rintro ⟨V,hV,ha⟩
    obtain ⟨W,hW,hunit⟩ := isometric_trial_unitEnergySet q r e he V hV
    refine ⟨W,hW,?_⟩
    change sSup (unitEnergySet r W) = a
    rw [hunit]
    exact ha

end StrongCoupling.MinMax
