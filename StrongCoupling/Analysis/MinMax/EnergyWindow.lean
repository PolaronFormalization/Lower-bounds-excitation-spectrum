module

public import StrongCoupling.Analysis.MinMax.Injectivity
public import StrongCoupling.Analysis.MinMax.Transport

/-!
# Comparison on a fixed energy window

The map need only control unit vectors of energy at most `w`. Every
trial space either has supremum above this window or transports
injectively. Taking the infimum over the original trial spaces thus
requires no upper bound on the spectrum of the source form.
-/

@[expose] public section

set_option autoImplicit false

open MathPhys MathPhys.Form

namespace StrongCoupling.MinMax

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- A comparison with slope `a` and offset `b` below `w` gives a lower bound
capped at `w`. The constant `m` is a lower bound for the retained squared norm. -/
theorem min_window_le_value (q : Form E) (r : Form F) {n : ℕ} (hn : 0 < n)
    (htrial : (trialSubspaces (E := E) n).Nonempty)
    {d : ℝ} (hr : ∀ v, d * ‖v‖ ^ 2 ≤ diagonal r v)
    (T : E →ₗ[ℂ] F) {w a b m : ℝ} (ha : 0 < a) (hm : 0 < m)
    (hT : ∀ u : E, ‖u‖ = 1 → diagonal q u ≤ w →
      m ≤ ‖T u‖ ^ 2 ∧ diagonal r (T u) / ‖T u‖ ^ 2 ≤ a * diagonal q u + b) :
    min w ((value r n - b) / a) ≤ value q n := by
  apply le_csInf (htrial.image _)
  rintro _ ⟨V, hV, rfl⟩
  by_cases hlow : rayleighSup q V ≤ w
  · let : FiniteDimensional ℂ V := hV.1
    let S : V →ₗ[ℂ] F := T.comp V.subtype
    have hu (u : V) (h : ‖u‖ = 1) :
        m ≤ ‖S u‖ ^ 2 ∧ diagonal r (S u) / ‖S u‖ ^ 2 ≤ a * diagonal q (u : E) + b :=
      hT u h ((diagonal_le_rayleighSup q V h).trans hlow)
    have hinj := injective_of_unit_sq_norm_lower_bound S hm (fun u h => (hu u h).1)
    have hc : value r n ≤ a * rayleighSup q V + b := by
      apply value_le_of_injective_transport q r hn V hV S hinj hr ha.le
      intro u hne
      let z := ((‖u‖ : ℂ)⁻¹) • u
      have hz : ‖z‖ = 1 := norm_smul_inv_norm hne
      have hc : ((‖u‖ : ℂ)⁻¹) ≠ 0 :=
        inv_ne_zero (by exact_mod_cast norm_ne_zero_iff.mpr hne)
      have h := (hu z hz).2
      change diagonal r (S (((‖u‖ : ℂ)⁻¹) • u)) / ‖S (((‖u‖ : ℂ)⁻¹) • u)‖ ^ 2 ≤
        a * diagonal q (((‖(u : E)‖ : ℂ)⁻¹) • (u : E)) + b at h
      rw [map_smul, rayleighQuotient_smul r _ hc,
        diagonal_normalize q (fun he => hne (Subtype.ext he))] at h
      exact h
    exact (min_le_right _ _).trans ((div_le_iff₀ ha).mpr (by linarith only [hc]))
  · exact (min_le_left _ _).trans (le_of_not_ge hlow)

end StrongCoupling.MinMax
