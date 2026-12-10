module

public import StrongCoupling.Analysis.Oscillator.FiniteMode.Blocks
public import StrongCoupling.Analysis.Oscillator.OneMode.Canonical

/-!
# Operator actions on joint product coefficients
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open scoped Classical BigOperators
namespace StrongCoupling.Oscillator
variable {M : ℕ} {J : Type*}

private theorem product_update_argument (f : Fin M → OneModeCoordinates)
    (i : Fin M) (m : Fin M → ℕ) (n : ℕ) :
    (∏ l, f l (Function.update m i n l)) =
      f i n * ∏ l ∈ Finset.univ.erase i, f l (m l) := by
  rw [← Finset.mul_prod_erase Finset.univ (fun l => f l (Function.update m i n l)) (Finset.mem_univ i)]
  rw [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro l hl
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]

/-- A one-coordinate operator acts only on the selected factor of a product profile. -/
theorem modeProduct_shift_profile (f : Fin M → OneModeCoordinates) (i : Fin M)
    (j : J) (u v : FiniteModeCoordinates M J) (z : OneModeCoordinates)
    (σ : ℕ → ℕ) (a : ℕ → ℂ) (hu : HasModeProductCoefficients f j u)
    (hz : ∀ n, z n = a n * f i (σ n))
    (hv : ∀ m k, v (m,k) = a (m i) * u (Function.update m i (σ (m i)),k)) :
    HasModeProductCoefficients (Function.update f i z) j v := by
  intro m k
  rw [hv, hu, product_update_argument]
  rw [← Finset.mul_prod_erase Finset.univ
    (fun l => Function.update f i z l (m l)) (Finset.mem_univ i)]
  rw [Function.update_self, hz]
  have hp : (∏ l ∈ Finset.univ.erase i, Function.update f i z l (m l)) =
      ∏ l ∈ Finset.univ.erase i, f l (m l) := by
    apply Finset.prod_congr rfl
    intro l hl
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [hp]
  ring

/-- Adding vectors with common complementary factors adds their selected factors. -/
theorem modeProduct_add_selected (f : Fin M → OneModeCoordinates) (i : Fin M)
    (j : J) (u v : FiniteModeCoordinates M J) (z w : OneModeCoordinates)
    (hu : HasModeProductCoefficients (Function.update f i z) j u)
    (hv : HasModeProductCoefficients (Function.update f i w) j v) :
    HasModeProductCoefficients (Function.update f i (z+w)) j (u+v) := by
  intro m k
  change u (m,k) + v (m,k) = _
  rw [hu, hv]
  simp only [← Finset.mul_prod_erase Finset.univ
    (fun l => Function.update f i z l (m l)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ
    (fun l => Function.update f i w l (m l)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ
    (fun l => Function.update f i (z+w) l (m l)) (Finset.mem_univ i), Function.update_self]
  have hp (t : OneModeCoordinates) :
      (∏ l ∈ Finset.univ.erase i, Function.update f i t l (m l)) =
      ∏ l ∈ Finset.univ.erase i, f l (m l) := by
    apply Finset.prod_congr rfl
    intro l hl
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [hp z, hp w, hp (z+w)]
  change _ = _ * ((z (m i) + w (m i)) * _)
  ring

end StrongCoupling.Oscillator
