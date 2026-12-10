module

public import StrongCoupling.Analysis.MinMax.Basic
public import Mathlib.Tactic.FieldSimp

/-!
# Rayleigh quotients and transport of trial spaces

An injective linear comparison map preserves the dimension of a trial
space. An estimate on unit vectors extends to its entire punctured space.
-/

@[expose] public section

set_option autoImplicit false

open Metric MathPhys MathPhys.Form
open scoped Topology InnerProductSpace

namespace StrongCoupling.MinMax

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The real diagonal has the quadratic complex homogeneity of the form. -/
theorem diagonal_smul (q : Form E) (c : ℂ) (u : E) :
    diagonal q (c • u) = ‖c‖ ^ 2 * diagonal q u := by
  simp only [diagonal, map_smulₛₗ, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul]
  rw [← mul_assoc, Complex.mul_conj']
  simp [pow_two]

/-- Normalizing a nonzero vector gives its Rayleigh quotient. -/
theorem diagonal_normalize (q : Form E) {u : E} (_hu : u ≠ 0) :
    diagonal q (((‖u‖ : ℂ)⁻¹) • u) = diagonal q u / ‖u‖ ^ 2 := by
  rw [diagonal_smul]
  simp only [norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg u)]
  ring

/-- Every nonzero vector in a finite trial space has Rayleigh quotient at
most that trial space's unit-energy supremum. -/
theorem rayleighQuotient_le_rayleighSup (q : Form E)
    (V : Submodule ℂ E) [FiniteDimensional ℂ V] {u : V} (hu : u ≠ 0) :
    diagonal q (u : E) / ‖(u : E)‖ ^ 2 ≤ rayleighSup q V := by
  have huE : (u : E) ≠ 0 := by
    intro h
    exact hu (Subtype.ext h)
  let v : V := ((‖u‖ : ℂ)⁻¹) • u
  have hv : ‖v‖ = 1 := norm_smul_inv_norm hu
  have h := diagonal_le_rayleighSup q V (u := v) hv
  change diagonal q (((‖(u : E)‖ : ℂ)⁻¹) • (u : E)) ≤ _ at h
  rwa [diagonal_normalize q huE] at h

theorem rayleighQuotient_smul (q : Form E)
    (c : ℂ) (hc : c ≠ 0) (u : E) :
    diagonal q (c • u) / ‖c • u‖ ^ 2 = diagonal q u / ‖u‖ ^ 2 := by
  rw [diagonal_smul, norm_smul, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc))

/-- An estimate on unit vectors of the trial space extends to
every nonzero vector of that space by quadratic homogeneity. -/
theorem rayleigh_transport_of_unit_bound (q : Form E)
    (b : Form F) (T : E →ₗ[ℂ] F) (a c : ℝ)
    (hunit : ∀ u : E, ‖u‖ = 1 → diagonal b (T u) / ‖T u‖ ^ 2 ≤ a * diagonal q u + c)
    (u : E) (hu : u ≠ 0) :
    diagonal b (T u) / ‖T u‖ ^ 2 ≤ a * (diagonal q u / ‖u‖ ^ 2) + c := by
  let z := ((‖u‖ : ℂ)⁻¹) • u
  have hz : ‖z‖ = 1 := norm_smul_inv_norm hu
  have hc : ((‖u‖ : ℂ)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast norm_ne_zero_iff.mpr hu)
  have h := hunit z hz
  change diagonal b (T (((‖u‖ : ℂ)⁻¹) • u)) / ‖T (((‖u‖ : ℂ)⁻¹) • u)‖ ^ 2 ≤ _ at h
  rw [map_smul, rayleighQuotient_smul b _ hc, diagonal_normalize q hu] at h
  exact h

/-- An injective linear transport satisfying a uniform Rayleigh-quotient
bound yields an upper bound for the target min-max value. -/
theorem value_le_of_injective_transport
    (q : Form E) (r : Form F)
    {n : ℕ} (hn : 0 < n) (V : Submodule ℂ E)
    (hV : V ∈ trialSubspaces (E := E) n)
    (T : V →ₗ[ℂ] F) (hT : Function.Injective T)
    {b : ℝ} (hr : ∀ v, b * ‖v‖ ^ 2 ≤ diagonal r v)
    {A B : ℝ} (hA : 0 ≤ A)
    (hquot : ∀ u : V, u ≠ 0 →
      diagonal r (T u) / ‖T u‖ ^ 2 ≤ A * (diagonal q (u : E) / ‖(u : E)‖ ^ 2) + B) :
    value r n ≤ A * rayleighSup q V + B := by
  let : FiniteDimensional ℂ V := hV.1
  let W : Submodule ℂ F := LinearMap.range T
  have hW : W ∈ trialSubspaces (E := F) n := by
    refine ⟨inferInstance, ?_⟩
    exact (LinearMap.finrank_range_of_inj hT).trans hV.2
  let : Nontrivial W := Module.nontrivial_of_finrank_pos (by rw [hW.2]; exact hn)
  apply (value_le_rayleighSup r hr hn hW).trans
  apply rayleighSup_le_of_unit_bound r W
  intro v hv
  have hvF : ‖(v : F)‖ = 1 := hv
  have hv0 : (v : F) ≠ 0 := norm_pos_iff.mp (by rw [hvF]; norm_num)
  obtain ⟨u, hu⟩ := LinearMap.mem_range.mp v.property
  have hu0 : u ≠ 0 := by
    intro hz
    apply hv0
    rw [← hu, hz, map_zero]
  have hnormalize : diagonal r (v : F) = diagonal r (T u) / ‖T u‖ ^ 2 := by
    rw [hu, hvF, one_pow, div_one]
  calc
    diagonal r (v : F) = diagonal r (T u) / ‖T u‖ ^ 2 := hnormalize
    _ ≤ A * (diagonal q (u : E) / ‖(u : E)‖ ^ 2) + B := hquot u hu0
    _ ≤ A * rayleighSup q V + B := by
      have h := mul_le_mul_of_nonneg_left (rayleighQuotient_le_rayleighSup q V hu0) hA
      linarith

end StrongCoupling.MinMax
