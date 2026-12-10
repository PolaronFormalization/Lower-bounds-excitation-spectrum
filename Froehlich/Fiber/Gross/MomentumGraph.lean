module

public import Froehlich.Fiber.Gross.Graph
public import Froehlich.Fiber.Kinetic
public import MathPhys.QFT.Fock.NumberEnergy
public import MathPhys.QFT.Fock.EnergyField
public import MathPhys.QFT.Fock.Field

/-!
# Particle momentum on the complete free graph domain

The physical particle momentum in the fiber is `p = P - P_f`. Multiplying
its graph action by `(N+1)^(1/2)` gives the bounded coefficient
`sqrt(n+1) (P_j-Σk_j) / (1+h₀)`, with norm at most one half. Consequently
`φ(f) p_j` is a bounded map from shifted free graph coordinates to Fock
space with norm at most `‖f‖`. The number-domain input and momentum action
are proved explicitly, including the scalar vacuum sector.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace

namespace Froehlich.Fiber.Gross

/-- Normalized coefficient of `(N+1)^(1/2) p_j (H₀+1)⁻¹`. -/
def momentumRootRatio (P : Fock.Momentum) (j : Fin 3) (n : ℕ) (k : Fock.Configuration n) : ℝ :=
  Fock.numberWeight n * (P j - Fock.sectorMomentum n k j) / (1 + freeSymbol P n k)

theorem momentumRootRatio_measurable (P : Fock.Momentum) (j : Fin 3) (n : ℕ) :
    Measurable (momentumRootRatio P j n) := by
  unfold momentumRootRatio
  exact (measurable_const.mul (measurable_const.sub
    ((PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 => ℝ) j).measurable.comp
      (Fock.sectorMomentum_measurable n)))).div
    (measurable_const.add (freeSymbol_measurable P n))

theorem momentumRootRatio_permutation (P : Fock.Momentum) (j : Fin 3) (n : ℕ)
    (τ : Equiv.Perm (Fin n)) (k : Fock.Configuration n) :
    momentumRootRatio P j n (fun i => k (τ i)) = momentumRootRatio P j n k := by
  simp only [momentumRootRatio, Fock.sectorMomentum_permutation, freeSymbol_permutation]

/-- The mixed number-momentum graph weight has the sharp uniform bound one half. -/
theorem momentumRootRatio_bound (P : Fock.Momentum) (j : Fin 3) (n : ℕ) (k : Fock.Configuration n) :
    |momentumRootRatio P j n k| ≤ 1 / 2 := by
  have hc : |P j - Fock.sectorMomentum n k j| ≤ ‖Fock.sectorMomentum n k - P‖ := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs, norm_sub_rev P] using
      PiLp.norm_apply_le (P - Fock.sectorMomentum n k) j
  have hd : 0 < 1 + freeSymbol P n k := by linarith [freeSymbol_nonneg P n k]
  rw [momentumRootRatio, abs_div, abs_mul,
    abs_of_pos (Fock.numberWeight_pos n), abs_of_pos hd]
  apply (div_le_iff₀ hd).mpr
  have hm := mul_le_mul_of_nonneg_left hc (Fock.numberWeight_pos n).le
  have hs := sq_nonneg (Fock.numberWeight n - ‖Fock.sectorMomentum n k - P‖)
  rw [sub_sq, Fock.numberWeight_sq] at hs
  unfold freeSymbol
  nlinarith

/-- The normalized mixed multiplier on one particle sector. -/
def momentumRootSector (P : Fock.Momentum) (j : Fin 3) (n : ℕ) :
    Fock.Sector n →L[ℂ] Fock.Sector n :=
  Fock.sectorMultiplier n (fun k => (momentumRootRatio P j n k : ℂ))
    (Complex.continuous_ofReal.measurable.comp (momentumRootRatio_measurable P j n))
    (fun τ k => congrArg (fun r : ℝ => (r : ℂ)) (momentumRootRatio_permutation P j n τ k))
    (C := 1 / 2) (fun k => by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using momentumRootRatio_bound P j n k)

theorem momentumRootSector_norm_le (P : Fock.Momentum) (j : Fin 3) (n : ℕ) :
    ‖momentumRootSector P j n‖ ≤ 1 / 2 := by
  apply Fock.sectorMultiplier_opNorm_le n _ _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)

/-- The bounded action `(N+1)^(1/2) p_j (H₀+1)⁻¹` on Fock coordinates. -/
def momentumRootGraph (P : Fock.Momentum) (j : Fin 3) : Fock.Space →L[ℂ] Fock.Space :=
  lp.diagonalMap (momentumRootSector P j) (by norm_num) (momentumRootSector_norm_le P j)

theorem momentumRootGraph_norm_le (P : Fock.Momentum) (j : Fin 3) :
    ‖momentumRootGraph P j‖ ≤ 1 / 2 :=
  lp.diagonalMap_opNorm_le _ (by norm_num) (momentumRootSector_norm_le P j)

theorem momentumRootGraph_ae (P : Fock.Momentum) (j : Fin 3) (u : Fock.Space) (n : ℕ) :
    (fun k => (momentumRootRatio P j n k : ℂ) * Fock.sectorEmbedding n (u n) k) =ᵐ[Fock.sectorMeasure n]
      Fock.sectorEmbedding n (momentumRootGraph P j u n) :=
  Fock.sectorMultiplier_ae n _ _ _ _ (u n)

/-- The particle momentum applied to the free resolvent. -/
def momentumGraph (P : Fock.Momentum) (j : Fin 3) : Fock.Space →L[ℂ] Fock.Space :=
  Fock.numberEmbedding.comp (momentumRootGraph P j)

/-- The same momentum action with its actual number-root-domain membership. -/
def momentumNumberInput (P : Fock.Momentum) (j : Fin 3) : Fock.Space →ₗ[ℂ] Fock.NumberRoot :=
  Fock.numberInput.comp (momentumRootGraph P j).toLinearMap

@[simp] theorem momentumNumberInput_coe (P : Fock.Momentum) (j : Fin 3) (u : Fock.Space) :
    (momentumNumberInput P j u : Fock.Space) = momentumGraph P j u := rfl

theorem momentumNumberInput_shifted (P : Fock.Momentum) (j : Fin 3) (u : Fock.Space) :
    Fock.shiftedNumberPower (1 / 2) (Fock.shiftedRootInput (momentumNumberInput P j u)) =
      momentumRootGraph P j u := Fock.numberInput_shifted _

/-- The bounded graph map is the literal particle momentum on the physical graph vector. -/
theorem momentumGraph_ae (P : Fock.Momentum) (j : Fin 3) (u : Fock.Space) (n : ℕ) :
    (fun k => ((P j - Fock.sectorMomentum n k j : ℝ) : ℂ) *
      Fock.sectorEmbedding n (graphEmbedding P u n) k) =ᵐ[Fock.sectorMeasure n]
        Fock.sectorEmbedding n (momentumGraph P j u n) := by
  have hn : Fock.sectorEmbedding n (momentumGraph P j u n) =ᵐ[Fock.sectorMeasure n]
      fun k => (((Fock.numberWeight n)⁻¹ : ℝ) : ℂ) •
        Fock.sectorEmbedding n (momentumRootGraph P j u n) k := by
    change Fock.sectorEmbedding n (((((Fock.numberWeight n)⁻¹ : ℝ) : ℂ)) •
      momentumRootGraph P j u n) =ᵐ[Fock.sectorMeasure n] _
    rw [map_smul]
    exact Lp.coeFn_smul _ _
  filter_upwards [graphEmbedding_ae P u n, momentumRootGraph_ae P j u n, hn] with k hg hm hn
  rw [hn, ← hm, ← hg]
  change ((P j - Fock.sectorMomentum n k j : ℝ) : ℂ) *
      (graphReciprocal P n k * _) =
        (((Fock.numberWeight n)⁻¹ : ℝ) : ℂ) * ((momentumRootRatio P j n k : ℂ) * _)
  have hw : (Fock.numberWeight n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Fock.numberWeight_pos n).ne'
  simp only [momentumRootRatio, graphReciprocal, Complex.ofReal_mul,
    Complex.ofReal_inv, div_eq_mul_inv]
  field_simp [hw]

/-- The sign agrees with physical particle momentum `P - P_f`, opposite to `kinetic`. -/
theorem momentumGraph_eq_kinetic (P : Fock.Momentum) (j : Fin 3) (u : Fock.Space) :
    momentumGraph P j u = -kinetic P j (graphEnergyInput P u) := by
  apply lp.ext
  funext n
  apply (Fock.sectorEmbedding n).injective
  apply Lp.ext
  have hk := kinetic_ae P j (graphEnergyInput P u) n
  rw [graphEnergyInput_embedding] at hk
  have hn : Fock.sectorEmbedding n ((-kinetic P j (graphEnergyInput P u)) n) =ᵐ[Fock.sectorMeasure n]
      fun k => -Fock.sectorEmbedding n (kinetic P j (graphEnergyInput P u) n) k := by
    change Fock.sectorEmbedding n (-kinetic P j (graphEnergyInput P u) n) =ᵐ[Fock.sectorMeasure n] _
    rw [map_neg]
    exact Lp.coeFn_neg _
  filter_upwards [momentumGraph_ae P j u n, hk, hn] with k hm hk hn
  rw [← hm, hn, ← hk]
  simp only [kineticSymbol, Complex.ofReal_sub, smul_eq_mul]
  ring

/-- The field followed by physical particle momentum, on complete graph coordinates. -/
def fieldMomentumGraph (P : Fock.Momentum) (j : Fin 3) (f : Fock.OneParticleSpace) :
    Fock.Space →L[ℂ] Fock.Space :=
  (Fock.numberEnergy.creationMap f + Fock.numberEnergy.annihilationMap f).comp (momentumRootGraph P j)

@[simp] theorem fieldMomentumGraph_apply (P : Fock.Momentum) (j : Fin 3) (f : Fock.OneParticleSpace)
    (u : Fock.Space) :
    fieldMomentumGraph P j f u = Fock.field f (momentumNumberInput P j u) := rfl

/-- The sharp graph bound for the mixed field-momentum term. -/
theorem fieldMomentumGraph_norm_le (P : Fock.Momentum) (j : Fin 3) (f : Fock.OneParticleSpace) :
    ‖fieldMomentumGraph P j f‖ ≤ ‖f‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro u
  rw [fieldMomentumGraph_apply]
  have h := Fock.field_norm_le f (momentumNumberInput P j u)
  rw [momentumNumberInput_shifted] at h
  have hm := (momentumRootGraph P j).le_of_opNorm_le (momentumRootGraph_norm_le P j) u
  nlinarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ 2 * ‖f‖ by positivity)]

theorem fieldMomentumGraph_sub (P : Fock.Momentum) (j : Fin 3) (f g : Fock.OneParticleSpace) :
    fieldMomentumGraph P j (f - g) = fieldMomentumGraph P j f - fieldMomentumGraph P j g := by
  apply ContinuousLinearMap.ext
  intro u
  simp only [sub_apply, fieldMomentumGraph_apply, Fock.field_apply,
    Fock.creationOnRoot_sub, Fock.annihilationOnRoot_sub, LinearMap.sub_apply]
  abel

/-- The mixed graph action depends Lipschitz continuously on its L² coefficient. -/
theorem fieldMomentumGraph_lipschitz (P : Fock.Momentum) (j : Fin 3) :
    LipschitzWith 1 (fieldMomentumGraph P j) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, ← fieldMomentumGraph_sub]
  exact fieldMomentumGraph_norm_le P j (f - g)

end Froehlich.Fiber.Gross
