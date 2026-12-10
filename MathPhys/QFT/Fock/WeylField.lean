module

public import MathPhys.QFT.Fock.WeylNumberRoot

/-!
# Weyl covariance of fields on the complete number-root domain

The displaced number-root coordinates form a bounded map. Creation and
annihilation covariance therefore extend from exponential vectors to
every vector in `D(N¹ᐟ²)`. In particular the ordinary field transforms
by the scalar `2 Re⟪g,f⟫`, with all domain inputs explicit.
-/

@[expose] public section

noncomputable section

open scoped Topology InnerProductSpace

namespace Fock

theorem weylRootCoordinates_bound (f : OneParticleSpace) (u : Space) :
    ‖numberRootCoordinates (weylRootInput f (numberInput u))‖ ≤ (2 + ‖f‖) * ‖u‖ := by
  let v := weylRootInput f (numberInput u)
  have he := shiftedRoot_norm_sq_eq v
  have hs : ‖numberRootCoordinates v‖ ≤ ‖numberPower (1 / 2) v‖ + ‖(v : Space)‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    change ‖shiftedNumberPower (1 / 2) (shiftedRootInput v)‖ ^ 2 ≤ _
    rw [he]
    nlinarith [mul_nonneg (norm_nonneg (numberPower (1 / 2) v)) (norm_nonneg (v : Space))]
  have hv : ‖(v : Space)‖ = ‖numberEmbedding u‖ := (weyl f).norm_map _
  calc
    _ ≤ ‖numberPower (1 / 2) v‖ + ‖(v : Space)‖ := hs
    _ ≤ (‖numberPower (1 / 2) (numberInput u)‖ + ‖f‖ * ‖numberEmbedding u‖) +
        ‖numberEmbedding u‖ := by
      rw [hv]
      exact add_le_add (weyl_numberRoot_bound f (numberInput u)) le_rfl
    _ ≤ (‖u‖ + ‖f‖ * ‖u‖) + ‖u‖ :=
      add_le_add (add_le_add (numberRootMap_bound u)
        (mul_le_mul_of_nonneg_left (numberEmbedding_norm_le u) (norm_nonneg _)))
        (numberEmbedding_norm_le u)
    _ = _ := by ring

/-- Weyl displacement as a bounded map in complete shifted-number-root coordinates. -/
def weylRootCoordinates (f : OneParticleSpace) : Space →L[ℂ] Space :=
  ((shiftedNumberPower (1 / 2)).toFun.comp
    (shiftedRootInput.comp ((weylRootInput f).comp numberInput))).mkContinuous (2 + ‖f‖) (fun u => by
      change ‖numberRootCoordinates (weylRootInput f (numberInput u))‖ ≤ (2 + ‖f‖) * ‖u‖
      exact weylRootCoordinates_bound f u)

@[simp] theorem numberInput_weylRootCoordinates (f : OneParticleSpace) (u : Space) :
    numberInput (weylRootCoordinates f u) = weylRootInput f (numberInput u) :=
  numberInput_coordinates _

theorem weyl_creation_map (f g : OneParticleSpace) :
    (numberEnergy.creationMap g).comp (weylRootCoordinates f) =
      (weyl f : Space →L[ℂ] Space).comp
        (numberEnergy.creationMap g + ⟪f, g⟫_ℂ • numberEmbedding) := by
  apply ContinuousLinearMap.ext_on (weightedExponential_span_dense (1 / 2) (by norm_num) ⊤ (by simp))
  rintro x ⟨h, rfl⟩
  change creationOnRoot g (numberInput (weylRootCoordinates f
    (weightedExponential (1 / 2) (by norm_num) h))) = weyl f
      (creationOnRoot g (numberInput (weightedExponential (1 / 2) (by norm_num) h)) +
        ⟪f, g⟫_ℂ • numberEmbedding (weightedExponential (1 / 2) (by norm_num) h))
  rw [numberInput_weylRootCoordinates, numberEmbedding_weightedExponential]
  apply weyl_creation_exponential f g h _ _
  · exact numberEmbedding_weightedExponential h
  · simp only [weylRootInput_coe, numberInput_coe, numberEmbedding_weightedExponential]

theorem weyl_annihilation_map (f g : OneParticleSpace) :
    (numberEnergy.annihilationMap g).comp (weylRootCoordinates f) =
      (weyl f : Space →L[ℂ] Space).comp
        (numberEnergy.annihilationMap g + ⟪g, f⟫_ℂ • numberEmbedding) := by
  apply ContinuousLinearMap.ext_on (weightedExponential_span_dense (1 / 2) (by norm_num) ⊤ (by simp))
  rintro x ⟨h, rfl⟩
  let u := numberInput (weightedExponential (1 / 2) (by norm_num) h)
  have hu : (u : Space) = exponential h := numberEmbedding_weightedExponential h
  have hv : (weylRootInput f u : Space) = weyl f (exponential h) := congrArg (weyl f) hu
  change annihilationOnRoot g (numberInput (weylRootCoordinates f
    (weightedExponential (1 / 2) (by norm_num) h))) = weyl f
      (annihilationOnRoot g u + ⟪g, f⟫_ℂ • numberEmbedding (weightedExponential (1 / 2) (by norm_num) h))
  rw [numberInput_weylRootCoordinates, numberEmbedding_weightedExponential,
    annihilationOnRoot_exponential g h u hu, ← add_smul]
  exact weyl_annihilation_exponential f g h (weylRootInput f u) hv

theorem weyl_creation (f g : OneParticleSpace) (u : NumberRoot) :
    creationOnRoot g (weylRootInput f u) =
      weyl f (creationOnRoot g u + ⟪f, g⟫_ℂ • (u : Space)) := by
  have h := congrArg (fun T : Space →L[ℂ] Space => T (numberRootCoordinates u)) (weyl_creation_map f g)
  change creationOnRoot g (numberInput (weylRootCoordinates f (numberRootCoordinates u))) =
    weyl f (creationOnRoot g (numberInput (numberRootCoordinates u)) +
      ⟪f, g⟫_ℂ • numberEmbedding (numberRootCoordinates u)) at h
  rwa [numberInput_weylRootCoordinates, numberInput_coordinates, numberEmbedding_coordinates] at h

theorem weyl_annihilation (f g : OneParticleSpace) (u : NumberRoot) :
    annihilationOnRoot g (weylRootInput f u) =
      weyl f (annihilationOnRoot g u + ⟪g, f⟫_ℂ • (u : Space)) := by
  have h := congrArg (fun T : Space →L[ℂ] Space => T (numberRootCoordinates u)) (weyl_annihilation_map f g)
  change annihilationOnRoot g (numberInput (weylRootCoordinates f (numberRootCoordinates u))) =
    weyl f (annihilationOnRoot g (numberInput (numberRootCoordinates u)) +
      ⟪g, f⟫_ℂ • numberEmbedding (numberRootCoordinates u)) at h
  rwa [numberInput_weylRootCoordinates, numberInput_coordinates, numberEmbedding_coordinates] at h

/-- The literal ordinary field transforms on the whole maximal number-root domain. -/
theorem weyl_field (f g : OneParticleSpace) (u : NumberRoot) :
    field g (weylRootInput f u) =
      weyl f (field g u + ((2 * (⟪g, f⟫_ℂ).re : ℝ) : ℂ) • (u : Space)) := by
  rw [field_apply, weyl_creation, weyl_annihilation, ← map_add, field_apply]
  congr 1
  have hc : ⟪f, g⟫_ℂ + ⟪g, f⟫_ℂ = ((2 * (⟪g, f⟫_ℂ).re : ℝ) : ℂ) := by
    have hg : starRingEnd ℂ ⟪g, f⟫_ℂ = ⟪f, g⟫_ℂ := inner_conj_symm f g
    rw [← hg]
    change (starRingEnd ℂ ⟪g, f⟫_ℂ) + ⟪g, f⟫_ℂ = _
    apply Complex.ext
    · simp only [Complex.add_re, Complex.conj_re, Complex.ofReal_re]
      ring
    · simp only [Complex.add_im, Complex.conj_im, Complex.ofReal_im, neg_add_cancel]
  calc
    _ = (creationOnRoot g u + annihilationOnRoot g u) +
        (⟪f, g⟫_ℂ + ⟪g, f⟫_ℂ) • (u : Space) := by rw [add_smul]; abel
    _ = _ := by rw [hc]

end Fock
