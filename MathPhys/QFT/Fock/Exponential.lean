module

public import MathPhys.QFT.Fock.Tensor
public import MathPhys.QFT.Fock.Basic
public import MathPhys.Analysis.Operators.BlockShift
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Exponential and coherent Fock vectors

The exponential vector has sector `g^⊗n / √n!`, with scalar vacuum one.
Its square norm is `exp(‖g‖²)`. Multiplication by `exp(-‖g‖²/2)` gives
the normalized coherent vector. These are concrete square-summable
vectors in the existing Fock representation.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal

namespace Fock

theorem diagonalTensor_fixed (n : ℕ) (g : OneParticleSpace) (τ : Equiv.Perm (Fin n)) :
    permutation n τ (tensor n (fun _ => g)) = tensor n (fun _ => g) := by
  apply Lp.ext
  filter_upwards [permutation_ae n τ (tensor n (fun _ => g)),
    (permute_preserving n τ).quasiMeasurePreserving.ae (tensor_ae n (fun _ => g)),
    tensor_ae n (fun _ => g)] with k h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  simp only [tensorRep,permute_eq]
  exact Fintype.prod_equiv τ _ _ (fun _ => rfl)

/-- Concrete diagonal product in the existing symmetric sector, with literal scalar vacuum. -/
def tensorPower : (n : ℕ) → OneParticleSpace → Sector n
  | 0,_ => (1 : ℂ)
  | n+1,g => ⟨tensor (n+1) (fun _ => g),fun τ => diagonalTensor_fixed (n+1) g τ⟩

theorem tensorPower_norm (n : ℕ) (g : OneParticleSpace) : ‖tensorPower n g‖ = ‖g‖^n := by
  cases n with
  | zero =>
    change ‖(1 : ℂ)‖ = 1
    exact norm_one
  | succ n =>
    change ‖tensor (n+1) (fun _ => g)‖ = ‖g‖^(n+1)
    rw [tensor_norm]
    simp

def exponentialSector (g : OneParticleSpace) (n : ℕ) : Sector n :=
  (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) • tensorPower n g

theorem exponentialSector_norm_sq (g : OneParticleSpace) (n : ℕ) :
    ‖exponentialSector g n‖^2 = (‖g‖^2)^n / (n.factorial : ℝ) := by
  change ‖(((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) • tensorPower n g‖^2 = _
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_inv,abs_of_nonneg (Real.sqrt_nonneg _),
    tensorPower_norm,mul_pow,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [← pow_mul,← pow_mul]
  simp only [mul_comm,div_eq_mul_inv]

theorem exponentialSector_hasSum (g : OneParticleSpace) : HasSum (fun n => ‖exponentialSector g n‖^2) (Real.exp (‖g‖^2)) := by
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (‖g‖^2)
  convert h using 1
  · funext n
    rw [exponentialSector_norm_sq]
    simp only [smul_eq_mul,div_eq_mul_inv,mul_comm]
  · exact congrFun Real.exp_eq_exp_ℝ _

/-- Bundle only after the concrete raw sequence's square-summability is proved. -/
def exponential (g : OneParticleSpace) : Space :=
  ⟨exponentialSector g,(lp.memℓp_two_iff_sq _).mpr (exponentialSector_hasSum g).summable⟩

theorem exponential_apply (g : OneParticleSpace) (n : ℕ) : exponential g n = exponentialSector g n := rfl

theorem exponential_norm_sq (g : OneParticleSpace) : ‖exponential g‖^2 = Real.exp (‖g‖^2) := by
  rw [norm_sq_eq_tsum]
  exact (exponentialSector_hasSum g).tsum_eq

def coherent (g : OneParticleSpace) : Space :=
  ((Real.exp (-(‖g‖^2)/2) : ℝ) : ℂ) • exponential g

theorem exponential_vacuum (g : OneParticleSpace) : exponential g 0 = (1 : ℂ) := by
  change (((Real.sqrt ((0 : ℕ).factorial : ℝ))⁻¹ : ℝ) : ℂ) • (1 : ℂ) = _
  norm_num

theorem coherent_norm_sq (g : OneParticleSpace) : ‖coherent g‖^2 = 1 := by
  change ‖((Real.exp (-(‖g‖^2)/2) : ℝ) : ℂ) • exponential g‖^2 = 1
  rw [norm_smul,mul_pow,exponential_norm_sq,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),pow_two,← Real.exp_add,← Real.exp_add]
  have he : (-(‖g‖^2)/2 + -(‖g‖^2)/2) + ‖g‖^2 = 0 := by ring
  rw [he,Real.exp_zero]

theorem coherent_norm (g : OneParticleSpace) : ‖coherent g‖ = 1 := by
  have h := coherent_norm_sq g
  nlinarith [norm_nonneg (coherent g)]


end Fock
