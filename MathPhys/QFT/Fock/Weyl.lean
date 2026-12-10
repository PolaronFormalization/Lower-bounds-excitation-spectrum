module

public import MathPhys.QFT.Fock.WeylCore

/-!
# Bosonic Weyl unitaries

The concrete Weyl isometry is onto, with inverse displacement `-f`.
The resulting unitary satisfies `W(f)W(g)=exp(-i Im⟪f,g⟫)W(f+g)`
and has the prescribed action on every exponential vector.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace Fock

theorem Weyl.coefficient_comp (f g h : OneParticleSpace) :
    Weyl.coefficient g h * Weyl.coefficient f (h+g) =
      Complex.exp (-Complex.I * ((⟪f,g⟫_ℂ).im:ℂ)) * Weyl.coefficient (f+g) h := by
  unfold Weyl.coefficient
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [norm_add_sq (𝕜 := ℂ)]
  simp only [inner_add_right, inner_add_left]
  push_cast
  have hz := Complex.re_add_im ⟪f,g⟫_ℂ
  linear_combination hz


theorem exponential_ext {A B : Space →L[ℂ] Space}
    (h : ∀ g : OneParticleSpace, A (exponential g) = B (exponential g)) : A = B := by
  have hd : Dense (Submodule.span ℂ (Set.range exponential) : Set Space) := by
    rw [← Finsupp.range_linearCombination]
    change Dense (LinearMap.range Weyl.input : Set Space)
    rw [Weyl.core_range]
    exact exponentialSpan_dense ⊤ (by simp)
  apply ContinuousLinearMap.ext_on hd
  rintro u ⟨g,rfl⟩
  exact h g

theorem Weyl.isometry_mul (f g : OneParticleSpace) :
    (Weyl.isometry f).toContinuousLinearMap.comp (Weyl.isometry g).toContinuousLinearMap =
      Complex.exp (-Complex.I * ((⟪f,g⟫_ℂ).im:ℂ)) • (Weyl.isometry (f+g)).toContinuousLinearMap := by
  apply exponential_ext
  intro h
  change Weyl.isometry f (Weyl.isometry g (exponential h)) =
    Complex.exp (-Complex.I * ((⟪f,g⟫_ℂ).im:ℂ)) • Weyl.isometry (f+g) (exponential h)
  rw [Weyl.isometry_exponential, Weyl.isometry_exponential]
  unfold Weyl.shiftedExponential
  rw [map_smul, Weyl.isometry_exponential]
  unfold Weyl.shiftedExponential
  rw [smul_smul, smul_smul, Weyl.coefficient_comp]
  congr 2
  abel

theorem Weyl.isometry_zero : (Weyl.isometry 0).toContinuousLinearMap = ContinuousLinearMap.id ℂ Space := by
  apply exponential_ext
  intro g
  change Weyl.isometry 0 (exponential g) = exponential g
  rw [Weyl.isometry_exponential]
  simp [Weyl.shiftedExponential, Weyl.coefficient]


theorem Weyl.isometry_inverse_right (f : OneParticleSpace) (u : Space) :
    Weyl.isometry f (Weyl.isometry (-f) u) = u := by
  have h := Weyl.isometry_mul f (-f)
  have hi : (⟪f,f⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) f
  rw [add_neg_cancel, Weyl.isometry_zero] at h
  simp only [inner_neg_right, Complex.neg_im, hi, neg_zero, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero, one_smul] at h
  exact congrArg (fun T : Space →L[ℂ] Space => T u) h

theorem Weyl.isometry_inverse_left (f : OneParticleSpace) (u : Space) :
    Weyl.isometry (-f) (Weyl.isometry f u) = u := by
  simpa only [neg_neg] using Weyl.isometry_inverse_right (-f) u

theorem Weyl.isometry_surjective (f : OneParticleSpace) : Function.Surjective (Weyl.isometry f) :=
  fun u => ⟨Weyl.isometry (-f) u, Weyl.isometry_inverse_right f u⟩

/-- The bosonic displacement unitary, constructed from its exponential-vector action. -/
def weyl (f : OneParticleSpace) : Space ≃ₗᵢ[ℂ] Space :=
  LinearIsometryEquiv.ofSurjective (Weyl.isometry f) (Weyl.isometry_surjective f)

theorem weyl_apply (f : OneParticleSpace) (u : Space) : weyl f u = Weyl.isometry f u := rfl

theorem weyl_symm (f : OneParticleSpace) (u : Space) :
    (weyl f).symm u = weyl (-f) u := by
  apply (weyl f).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (Weyl.isometry_inverse_right f u).symm

theorem weyl_adjoint (f : OneParticleSpace) :
    (weyl f : Space →L[ℂ] Space).adjoint = (weyl (-f) : Space →L[ℂ] Space) := by
  rw [LinearIsometryEquiv.adjoint_eq_symm]
  apply ContinuousLinearMap.ext
  intro u
  exact weyl_symm f u

theorem weyl_exponential (f g : OneParticleSpace) :
    weyl f (exponential g) = Weyl.coefficient f g • exponential (g+f) :=
  Weyl.isometry_exponential f g

theorem weyl_unique (f : OneParticleSpace) (T : Space →L[ℂ] Space)
    (hT : ∀ g, T (exponential g) = Weyl.coefficient f g • exponential (g+f)) :
    T = (weyl f : Space →L[ℂ] Space) := by
  apply exponential_ext
  intro g
  exact (hT g).trans (weyl_exponential f g).symm


/-- Weyl multiplication with the phase for an inner product linear in its second entry. -/
theorem weyl_mul (f g : OneParticleSpace) :
    (weyl f : Space →L[ℂ] Space).comp (weyl g : Space →L[ℂ] Space) =
      Complex.exp (-Complex.I * ((⟪f,g⟫_ℂ).im:ℂ)) • (weyl (f+g) : Space →L[ℂ] Space) :=
  Weyl.isometry_mul f g

theorem weyl_norm (f : OneParticleSpace) : ‖(weyl f : Space →L[ℂ] Space)‖ = 1 := by
  apply le_antisymm
  · apply (weyl f : Space →L[ℂ] Space).opNorm_le_bound (by norm_num : (0:ℝ) ≤ 1)
    intro u
    change ‖weyl f u‖ ≤ 1*‖u‖
    rw [LinearIsometryEquiv.norm_map, one_mul]
  · have hv : ‖exponential 0‖ = 1 := by
      have hs := exponential_norm_sq (0:OneParticleSpace)
      simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), Real.exp_zero] at hs
      nlinarith [norm_nonneg (exponential 0)]
    have h := (weyl f : Space →L[ℂ] Space).le_opNorm (exponential 0)
    change ‖weyl f (exponential 0)‖ ≤
      ‖(weyl f : Space →L[ℂ] Space)‖ * ‖exponential 0‖ at h
    rwa [LinearIsometryEquiv.norm_map, hv, mul_one] at h

end Fock
