module

public import MathPhys.QFT.Fock.TensorSplit
public import MathPhys.QFT.Fock.ExponentialInner
public import MathPhys.Analysis.Measure.TensorInner

/-!
# Creation and annihilation of exponential sectors

The diagonal tensors obey the normalized creation recursion. Annihilation
of the exponential sector is multiplication by `⟪f,g⟫`, with the factorial
coefficients absorbing the adjacent-sector square root.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace Fock

theorem tensorPower_embedding (n : ℕ) (g : OneParticleSpace) :
    sectorEmbedding n (tensorPower n g) = tensor n (fun _ => g) := by
  cases n with
  | zero => exact (tensor_zero _).symm
  | succ n => rfl

theorem creationSector_tensorPower (n : ℕ) (g : OneParticleSpace) :
    creationSector g n (tensorPower n g) =
      (Real.sqrt (n+1 : ℕ) : ℂ) • tensorPower (n+1) g := by
  apply (sectorEmbedding (n+1)).injective
  rw [creationSector_coe,map_smul,tensorPower_embedding,tensorPower_embedding,prepend_tensor]
  have he : Fin.cons g (fun _ : Fin n => g) = fun _ => g := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  rw [he,symmetrizer_of_fixed (n+1) _ (diagonalTensor_fixed (n+1) g)]

theorem annihilationSector_tensorPower (n : ℕ) (f g : OneParticleSpace) :
    annihilationSector f n (tensorPower (n+1) g) =
      ((Real.sqrt (n+1 : ℕ) : ℂ) * ⟪f,g⟫_ℂ) • tensorPower n g := by
  apply ext_inner_left ℂ
  intro u
  rw [← creationSector_pairing,inner_smul_right,
    ← (sectorEmbedding (n+1)).inner_map_map,creationSector_coe,tensorPower_embedding,
    inner_smul_left,symmetrizer_pairing,
    symmetrizer_of_fixed (n+1) _ (diagonalTensor_fixed (n+1) g)]
  rw [← (splitSector n 0).inner_map_map,splitSector_prepend,tensor_split,MathPhys.L2.tensor_inner]
  rw [← tensorPower_embedding, (sectorEmbedding n).inner_map_map]
  simp only [Complex.conj_ofReal]
  ring

theorem exponentialCoefficient_step (n : ℕ) :
    (Real.sqrt ((n+1).factorial : ℝ))⁻¹ * Real.sqrt (n+1 : ℕ) =
      (Real.sqrt (n.factorial : ℝ))⁻¹ := by
  rw [Nat.factorial_succ,Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg (α := ℝ) (n+1))]
  have hn : Real.sqrt (n+1 : ℕ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  field_simp

theorem exponentialCoefficient_creation (n : ℕ) :
    Real.sqrt (n+1 : ℕ) * (Real.sqrt (n.factorial : ℝ))⁻¹ =
      (n+1 : ℕ) * (Real.sqrt ((n+1).factorial : ℝ))⁻¹ := by
  have h := exponentialCoefficient_step n
  calc
    _ = Real.sqrt (n+1 : ℕ) * ((Real.sqrt ((n+1).factorial : ℝ))⁻¹ * Real.sqrt (n+1 : ℕ)) := by rw [h]
    _ = Real.sqrt (n+1 : ℕ) ^ 2 * (Real.sqrt ((n+1).factorial : ℝ))⁻¹ := by ring
    _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]

/-- The diagonal creation recursion, with the exact exponential-sector factorials. -/
theorem creationSector_exponential (n : ℕ) (g : OneParticleSpace) :
    creationSector g n (exponentialSector g n) =
      (n+1 : ℂ) • exponentialSector g (n+1) := by
  unfold exponentialSector
  rw [map_smul,creationSector_tensorPower,smul_smul,smul_smul]
  congr 1
  have h := congrArg (fun a : ℝ => (a : ℂ)) (exponentialCoefficient_creation n)
  push_cast at h
  simpa only [Complex.ofReal_inv, Nat.cast_add, Nat.cast_one, mul_comm] using h

/-- The actual annihilation sector has the coherent eigenvalue after normalization. -/
theorem annihilationSector_exponential (n : ℕ) (f g : OneParticleSpace) :
    annihilationSector f n (exponentialSector g (n+1)) = ⟪f,g⟫_ℂ • exponentialSector g n := by
  unfold exponentialSector
  rw [map_smul,annihilationSector_tensorPower,smul_smul,smul_smul]
  have hc := congrArg (fun a : ℝ => (a : ℂ)) (exponentialCoefficient_step n)
  rw [Complex.ofReal_mul] at hc
  congr 1
  calc
    _ = ((((Real.sqrt ((n+1).factorial : ℝ))⁻¹ : ℝ) : ℂ) *
        (Real.sqrt (n+1 : ℕ) : ℂ)) * ⟪f,g⟫_ℂ := by ring
    _ = _ := by rw [hc]; ring

end Fock
