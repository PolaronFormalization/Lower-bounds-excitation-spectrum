module

public import MathPhys.QFT.Fock.Exponential

/-!
# Inner products of exponential vectors

The scalar-vacuum normalization gives the exact Gram identity
`⟪exponential f, exponential g⟫ = exp ⟪f,g⟫`. In particular the
concrete exponential-vector map is norm-continuous.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace Topology

namespace Fock

theorem tensorPower_inner (n : ℕ) (f g : OneParticleSpace) :
    ⟪tensorPower n f,tensorPower n g⟫_ℂ = ⟪f,g⟫_ℂ^n := by
  cases n with
  | zero =>
    change ⟪(1:ℂ),(1:ℂ)⟫_ℂ = _
    simp
  | succ n =>
    change ⟪tensor (n+1) (fun _ => f),tensor (n+1) (fun _ => g)⟫_ℂ = _
    rw [tensor_inner]
    simp

theorem exponentialSector_inner (n : ℕ) (f g : OneParticleSpace) :
    ⟪exponentialSector f n,exponentialSector g n⟫_ℂ = ⟪f,g⟫_ℂ^n/(n.factorial:ℂ) := by
  unfold exponentialSector
  rw [inner_smul_left,inner_smul_right,tensorPower_inner]
  simp only [Complex.conj_ofReal]
  have hc : (((Real.sqrt (n.factorial:ℝ))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt (n.factorial:ℝ))⁻¹ : ℝ) : ℂ) = (n.factorial:ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul,← mul_inv,← pow_two,Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n.factorial)]
    push_cast
    rfl
  calc
    _ = ((((Real.sqrt (n.factorial:ℝ))⁻¹ : ℝ) : ℂ)*
        (((Real.sqrt (n.factorial:ℝ))⁻¹ : ℝ) : ℂ))*⟪f,g⟫_ℂ^n := by ring
    _ = _ := by rw [hc]; ring

theorem exponential_inner (f g : OneParticleSpace) :
    ⟪exponential f,exponential g⟫_ℂ = Complex.exp ⟪f,g⟫_ℂ := by
  have hi : HasSum (fun n : ℕ => ⟪f,g⟫_ℂ^n/(n.factorial:ℂ))
      ⟪exponential f,exponential g⟫_ℂ := by
    convert lp.hasSum_inner (exponential f) (exponential g) using 1
    funext n
    exact (exponentialSector_inner n f g).symm
  have he := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ⟪f,g⟫_ℂ
  have he' : HasSum (fun n : ℕ => ⟪f,g⟫_ℂ^n/(n.factorial:ℂ)) (Complex.exp ⟪f,g⟫_ℂ) := by
    convert he using 1
    · funext n
      simp only [smul_eq_mul,div_eq_mul_inv,mul_comm]
    · exact congrFun Complex.exp_eq_exp_ℂ _
  exact hi.unique he'

theorem exponential_continuous : Continuous exponential := by
  apply continuous_iff_continuousAt.mpr
  intro g
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have he (f : OneParticleSpace) :
      ‖exponential f - exponential g‖ ^ 2 =
        Real.exp (‖f‖ ^ 2) + Real.exp (‖g‖ ^ 2) - 2 * (Complex.exp ⟪f,g⟫_ℂ).re := by
    rw [norm_sub_sq (𝕜 := ℂ), exponential_norm_sq, exponential_norm_sq, exponential_inner]
    change Real.exp (‖f‖ ^ 2) - 2 * (Complex.exp ⟪f,g⟫_ℂ).re + Real.exp (‖g‖ ^ 2) = _
    ring
  have hs : Tendsto (fun f => ‖exponential f - exponential g‖ ^ 2) (𝓝 g) (𝓝 0) := by
    simp_rw [he]
    have hc : Continuous (fun f : OneParticleSpace =>
        Real.exp (‖f‖ ^ 2) + Real.exp (‖g‖ ^ 2) - 2 * (Complex.exp ⟪f,g⟫_ℂ).re) := by
      fun_prop
    convert hc.tendsto g using 1
    rw [← he g, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp hs
  change Tendsto (fun f => Real.sqrt (‖exponential f - exponential g‖ ^ 2)) (𝓝 g) (𝓝 (Real.sqrt 0)) at h
  simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using h

end Fock
