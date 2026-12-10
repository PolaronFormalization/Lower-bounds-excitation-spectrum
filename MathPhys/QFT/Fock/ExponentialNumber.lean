module

public import MathPhys.QFT.Fock.Exponential
public import MathPhys.QFT.Fock.NumberRoot
public import MathPhys.Analysis.Series.WeightedFactorial

/-!
# Number moments of exponential vectors

Every exponential and coherent vector belongs to every nonnegative
number-power domain, both shifted and unshifted. Multiplying its sectors
by `(n+1)^r` gives an actual square-summable vector, used later as the
coordinates for exponential graph cores.
-/

@[expose] public section

noncomputable section

namespace Fock

theorem exponential_mem_shiftedNumberPower (r : ℝ) (hr : 0 ≤ r) (g : OneParticleSpace) :
    exponential g ∈ (shiftedNumberPower r).domain := by
  rw [shiftedNumberPower_domain_iff]
  simpa only [exponential_apply, exponentialSector_norm_sq, mul_div_assoc] using
    MathPhys.Series.weightedFactorial_summable (2 * r) (‖g‖ ^ 2) (by positivity) (sq_nonneg _)

theorem exponential_mem_numberPower (r : ℝ) (hr : 0 ≤ r) (g : OneParticleSpace) :
    exponential g ∈ (numberPower r).domain := by
  rw [numberPower_domain_iff]
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg n) _) (sq_nonneg _))
    (fun n => mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (Nat.cast_nonneg n) (by linarith : (n : ℝ) ≤ n + 1)
        (by positivity : 0 ≤ 2 * r)) (sq_nonneg _))
  exact (shiftedNumberPower_domain_iff r _).mp (exponential_mem_shiftedNumberPower r hr g)

theorem exponential_mem_number (g : OneParticleSpace) : exponential g ∈ number.domain := by
  simpa only [numberPower_one] using exponential_mem_numberPower 1 zero_le_one g

theorem exponential_mem_numberRoot (g : OneParticleSpace) :
    exponential g ∈ (numberPower (1 / 2)).domain :=
  exponential_mem_numberPower (1 / 2) (by norm_num) g

def exponentialRoot (g : OneParticleSpace) : NumberRoot :=
  ⟨exponential g, exponential_mem_numberRoot g⟩

@[simp] theorem exponentialRoot_coe (g : OneParticleSpace) :
    (exponentialRoot g : Space) = exponential g := rfl

theorem coherent_mem_shiftedNumberPower (r : ℝ) (hr : 0 ≤ r) (g : OneParticleSpace) :
    coherent g ∈ (shiftedNumberPower r).domain :=
  Submodule.smul_mem _ _ (exponential_mem_shiftedNumberPower r hr g)

theorem coherent_mem_numberPower (r : ℝ) (hr : 0 ≤ r) (g : OneParticleSpace) :
    coherent g ∈ (numberPower r).domain :=
  Submodule.smul_mem _ _ (exponential_mem_numberPower r hr g)

theorem coherent_mem_number (g : OneParticleSpace) : coherent g ∈ number.domain :=
  Submodule.smul_mem _ _ (exponential_mem_number g)

theorem coherent_mem_numberRoot (g : OneParticleSpace) :
    coherent g ∈ (numberPower (1 / 2)).domain :=
  coherent_mem_numberPower (1 / 2) (by norm_num) g

def coherentRoot (g : OneParticleSpace) : NumberRoot :=
  ⟨coherent g, coherent_mem_numberRoot g⟩

@[simp] theorem coherentRoot_coe (g : OneParticleSpace) : (coherentRoot g : Space) = coherent g := rfl

/-- Weighted exponential coordinates, defined through the genuine maximal number power. -/
def weightedExponential (r : ℝ) (hr : 0 ≤ r) (g : OneParticleSpace) : Space :=
  shiftedNumberPower r ⟨exponential g, exponential_mem_shiftedNumberPower r hr g⟩

@[simp] theorem weightedExponential_apply (r : ℝ) (hr : 0 ≤ r)
    (g : OneParticleSpace) (n : ℕ) :
    weightedExponential r hr g n = ((((n : ℝ) + 1) ^ r : ℝ) : ℂ) • exponentialSector g n := rfl

end Fock
