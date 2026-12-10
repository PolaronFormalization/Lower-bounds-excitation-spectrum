module

public import MathPhys.QFT.Fock.FieldSquare

/-!
# Continuity of normalized field products

Field products depend continuously on both one-particle coefficients
in operator norm after multiplication by `(N+1)⁻¹`. A quantitative
difference estimate follows from additivity of the actual fields and
the previously proved graph bound for their composition.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace Fock

theorem field_sub (f g : OneParticleSpace) (u : NumberRoot) :
    field (f - g) u = field f u - field g u := by
  rw [field_apply, field_apply, field_apply, creationOnRoot_sub, annihilationOnRoot_sub,
    LinearMap.sub_apply, LinearMap.sub_apply]
  abel

theorem fieldNumberRoot_sub (f g : OneParticleSpace) (u : number.domain) :
    fieldNumberRoot (f - g) u = fieldNumberRoot f u - fieldNumberRoot g u := by
  apply Subtype.ext
  simp only [Submodule.coe_sub, fieldNumberRoot_coe]
  exact field_sub f g (numberRootInput u)

theorem fieldProductMap_sub_left (f f' g : OneParticleSpace) :
    fieldProductMap (f - f') g = fieldProductMap f g - fieldProductMap f' g := by
  apply ContinuousLinearMap.ext
  intro u
  change fieldProductMap (f - f') g u = fieldProductMap f g u - fieldProductMap f' g u
  simp only [fieldProductMap_apply, field_sub]

theorem fieldProductMap_sub_right (f g g' : OneParticleSpace) :
    fieldProductMap f (g - g') = fieldProductMap f g - fieldProductMap f g' := by
  apply ContinuousLinearMap.ext
  intro u
  change fieldProductMap f (g - g') u = fieldProductMap f g u - fieldProductMap f g' u
  simp only [fieldProductMap_apply, fieldNumberRoot_sub]
  exact map_sub (field f).toFun _ _

theorem fieldProductMap_sub (f g f' g' : OneParticleSpace) :
    fieldProductMap f g - fieldProductMap f' g' =
      fieldProductMap (f - f') g + fieldProductMap f' (g - g') := by
  rw [fieldProductMap_sub_left, fieldProductMap_sub_right]
  abel

/-- Quantitative operator-norm continuity of the normalized, actual field product. -/
theorem fieldProductMap_sub_norm_le (f g f' g' : OneParticleSpace) :
    ‖fieldProductMap f g - fieldProductMap f' g'‖ ≤
      6 * (‖f - f'‖ * ‖g‖ + ‖f'‖ * ‖g - g'‖) := by
  rw [fieldProductMap_sub]
  calc
    _ ≤ ‖fieldProductMap (f - f') g‖ + ‖fieldProductMap f' (g - g')‖ := norm_add_le _ _
    _ ≤ 6 * ‖f - f'‖ * ‖g‖ + 6 * ‖f'‖ * ‖g - g'‖ :=
      add_le_add (fieldProductMap_norm_le _ _) (fieldProductMap_norm_le _ _)
    _ = _ := by ring

theorem fieldProductMap_continuous :
    Continuous (fun p : OneParticleSpace × OneParticleSpace => fieldProductMap p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht : Tendsto (fun q : OneParticleSpace × OneParticleSpace =>
      6 * (‖q.1 - p.1‖ * ‖q.2‖ + ‖p.1‖ * ‖q.2 - p.2‖)) (𝓝 p) (𝓝 0) := by
    have h := ((((continuous_fst.tendsto p).sub_const p.1).norm.mul (continuous_snd.tendsto p).norm).add
      ((((continuous_snd.tendsto p).sub_const p.2).norm).const_mul ‖p.1‖)).const_mul 6
    simpa only [sub_self, norm_zero, zero_mul, mul_zero, add_zero] using h
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun q => fieldProductMap_sub_norm_le q.1 q.2 p.1 p.2) ht

theorem fieldSquareMap_continuous :
    Continuous (fun f : OneParticleSpace => fieldProductMap f f) := by
  have h : Continuous (fun f : OneParticleSpace => (f, f)) := continuous_id.prodMk continuous_id
  exact Continuous.comp (g := fun p : OneParticleSpace × OneParticleSpace => fieldProductMap p.1 p.2)
    (f := fun f : OneParticleSpace => (f, f)) fieldProductMap_continuous h

end Fock
