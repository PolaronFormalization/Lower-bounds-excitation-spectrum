module

public import StrongCoupling.Analysis.Oscillator.Dilation

/-!
# Squeezing on the full one-mode number domain
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory
open scoped Topology ENNReal
noncomputable section

namespace StrongCoupling.Oscillator

/-- Square-summable occupation coefficients of a single mode. -/
abbrev OneModeCoordinates := lp (fun _ : ℕ => ℂ) 2

/-- The unitary U₀ synthesizing a state from its Hermite coefficients. -/
abbrev oneModeCoordinateUnitary : OneModeCoordinates ≃ₗᵢ[ℂ] State :=
  hermiteHilbertBasis.repr.symm

/-- The number form domain in occupation coordinates. -/
def oneModeNumberDomain : Submodule ℂ OneModeCoordinates :=
  domain.comap oneModeCoordinateUnitary.toLinearMap

theorem mem_oneModeNumberDomain_iff (c : OneModeCoordinates) :
    c ∈ oneModeNumberDomain ↔ Summable (fun n : ℕ => (n : ℝ) * ‖c n‖ ^ 2) := by
  change oneModeCoordinateUnitary c ∈ domain ↔ _
  rw [mem_domain_iff_weighted_summable]
  simp only [oneModeCoordinateUnitary, LinearIsometryEquiv.apply_symm_apply]
  have hc : Summable (fun n : ℕ => ‖c n‖ ^ 2) := by
    have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) c
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h.summable
  constructor
  · intro h
    apply Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h
    gcongr
    linarith
  · intro h
    convert (h.mul_left 2).add hc using 1
    funext n
    ring

/-- The canonical field a + a† on the oscillator graph. -/
def fieldState (u : graph) : State := loweringState u + raisingState u

theorem fieldState_eq_position (u : graph) :
    fieldState u = ((Real.sqrt 2 : ℝ) : ℂ) • u.val 2 := by
  unfold fieldState loweringState raisingState
  rw [← smul_add]
  have hv : (u.val 2 + u.val 1) + (u.val 2 - u.val 1) = u.val 2 + u.val 2 := by abel
  rw [hv, ← two_smul ℂ (u.val 2), smul_smul]
  congr 1
  norm_cast
  field_simp
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

theorem fieldState_norm_sq (u : graph) : ‖fieldState u‖ ^ 2 = 2 * ‖u.val 2‖ ^ 2 := by
  rw [fieldState_eq_position, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by norm_num)]

/-- The quadratic form of N − κΦ²/4 on the oscillator graph. -/
def oneModeQuadraticEnergy (κ : ℝ) (u : graph) : ℝ :=
  ‖loweringState u‖ ^ 2 - κ / 4 * ‖fieldState u‖ ^ 2

/-- Kinetic and potential terms of the one-mode quadratic form. -/
theorem oneModeQuadraticEnergy_eq (κ : ℝ) (u : graph) :
    oneModeQuadraticEnergy κ u =
      (‖u.val 1‖ ^ 2 + (1 - κ) * ‖u.val 2‖ ^ 2 - ‖u.val 0‖ ^ 2) / 2 := by
  rw [oneModeQuadraticEnergy, loweringState_norm_energy, fieldState_norm_sq]
  ring

/-- Squeezing in occupation coordinates, with spatial factor (1 − κ)^(1/4). -/
def oneModeDilationUnitary (κ : ℝ) (hκ : κ < 1) :
    OneModeCoordinates ≃ₗᵢ[ℂ] OneModeCoordinates :=
  oneModeCoordinateUnitary.trans
    ((spatialDilation (Real.sqrt (Real.sqrt (1 - κ)))
      (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hκ)))).trans
      oneModeCoordinateUnitary.symm)

/-- The squeezing unitary preserves the full number form domain in both directions. -/
theorem oneModeDilationUnitary_mem_domain_iff (κ : ℝ) (hκ : κ < 1) (c : OneModeCoordinates) :
    oneModeDilationUnitary κ hκ c ∈ oneModeNumberDomain ↔ c ∈ oneModeNumberDomain := by
  change oneModeCoordinateUnitary (oneModeDilationUnitary κ hκ c) ∈ domain ↔
    oneModeCoordinateUnitary c ∈ domain
  simp only [oneModeDilationUnitary, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply]
  exact spatialDilation_mem_domain_iff _ _ _

@[simp] theorem oneModeCoordinateUnitary_single (n : ℕ) :
    oneModeCoordinateUnitary (lp.single 2 n (1 : ℂ)) = hermiteL2 n := by
  exact hermiteHilbertBasis.repr_symm_single n |>.trans
    (hermiteHilbertBasis_apply n)

/-- The dilated energy is the number form times √(1 − κ), plus the vacuum shift. -/
theorem oneModeQuadraticEnergy_dilated (κ : ℝ) (hκ : κ < 1) (u : graph) :
    oneModeQuadraticEnergy κ
      (spatialGraphDilation (Real.sqrt (Real.sqrt (1 - κ)))
        (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hκ))) u) =
      Real.sqrt (1 - κ) * ‖loweringState u‖ ^ 2 +
        (Real.sqrt (1 - κ) - 1) / 2 * ‖u.val 0‖ ^ 2 := by
  let ν := Real.sqrt (1 - κ)
  let t := Real.sqrt ν
  have hνpos : 0 < ν := Real.sqrt_pos.mpr (sub_pos.mpr hκ)
  have htpos : 0 < t := Real.sqrt_pos.mpr hνpos
  have hν : ν ^ 2 = 1 - κ := Real.sq_sqrt (sub_pos.mpr hκ).le
  have ht : t ^ 2 = ν := Real.sq_sqrt hνpos.le
  have hi : (t⁻¹) ^ 2 = ν⁻¹ := by rw [inv_pow, ht]
  change oneModeQuadraticEnergy κ (spatialGraphDilation t htpos u) =
    ν * ‖loweringState u‖ ^ 2 + (ν - 1) / 2 * ‖u.val 0‖ ^ 2
  rw [oneModeQuadraticEnergy_eq, spatialGraphDilation_derivative_norm_sq,
    spatialGraphDilation_position_norm_sq, spatialGraphDilation_state,
    LinearIsometryEquiv.norm_map, ht, hi, loweringState_norm_energy]
  have hk : κ = 1 - ν ^ 2 := by linarith
  rw [hk]
  field_simp [ne_of_gt hνpos]
  ring

/-- Hermite expansion of the squeezed energy on the full graph. -/
theorem oneMode_dilation_energy_hasSum (κ : ℝ) (hκ : κ < 1) (u : graph) :
    HasSum (fun n : ℕ => (Real.sqrt (1 - κ) * n + (Real.sqrt (1 - κ) - 1) / 2) *
      ‖hermiteHilbertBasis.repr (u.val 0) n‖ ^ 2)
      (oneModeQuadraticEnergy κ
        (spatialGraphDilation (Real.sqrt (Real.sqrt (1 - κ)))
          (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hκ))) u)) := by
  have hs := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    (hermiteHilbertBasis.repr (u.val 0))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at hs
  rw [oneModeQuadraticEnergy_dilated κ hκ u]
  convert ((loweringState_number_hasSum u).mul_left (Real.sqrt (1 - κ))).add
    (hs.mul_left ((Real.sqrt (1 - κ) - 1) / 2)) using 1
  funext n
  ring

/-- Recover the unique graph vector of a state in the maximal domain. -/
def domainGraph (f : domain) : graph :=
  Classical.choose ((mem_domain (f : State)).mp f.property)

@[simp] theorem domainGraph_state (f : domain) : (domainGraph f).val 0 = (f : State) :=
  Classical.choose_spec ((mem_domain (f : State)).mp f.property)

/-- The graph vector associated to a sequence in the number form domain. -/
def oneModeCoordinateGraph (c : oneModeNumberDomain) : graph :=
  domainGraph ⟨oneModeCoordinateUnitary c.val, c.property⟩

@[simp] theorem oneModeCoordinateGraph_state (c : oneModeNumberDomain) :
    (oneModeCoordinateGraph c).val 0 = oneModeCoordinateUnitary c.val := domainGraph_state _

/-- The one-mode quadratic form in occupation coordinates. -/
def oneModeForm (κ : ℝ) (c : oneModeNumberDomain) : ℝ :=
  oneModeQuadraticEnergy κ (oneModeCoordinateGraph c)

def oneModeDilationInput (κ : ℝ) (hκ : κ < 1) (c : oneModeNumberDomain) : oneModeNumberDomain :=
  ⟨oneModeDilationUnitary κ hκ c.val, (oneModeDilationUnitary_mem_domain_iff κ hκ c.val).mpr c.property⟩

theorem oneModeCoordinateGraph_dilation (κ : ℝ) (hκ : κ < 1) (c : oneModeNumberDomain) :
    oneModeCoordinateGraph (oneModeDilationInput κ hκ c) =
      spatialGraphDilation (Real.sqrt (Real.sqrt (1 - κ)))
        (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hκ))) (oneModeCoordinateGraph c) := by
  apply graph_state_injective
  dsimp only
  rw [oneModeCoordinateGraph_state, spatialGraphDilation_state, oneModeCoordinateGraph_state]
  simp only [oneModeDilationInput, oneModeDilationUnitary,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]

/-- On the entire number form domain the squeezed quadratic form has diagonal entries νn + (ν −
1)/2, where ν = √(1 − κ). -/
theorem oneModeForm_dilation (κ : ℝ) (hκ : κ < 1) (c : oneModeNumberDomain) :
    oneModeForm κ (oneModeDilationInput κ hκ c) =
      ∑' n : ℕ, (Real.sqrt (1 - κ) * n + (Real.sqrt (1 - κ) - 1) / 2) * ‖c.val n‖ ^ 2 := by
  rw [oneModeForm, oneModeCoordinateGraph_dilation]
  have h := oneMode_dilation_energy_hasSum κ hκ (oneModeCoordinateGraph c)
  rw [oneModeCoordinateGraph_state] at h
  simpa only [oneModeCoordinateUnitary, LinearIsometryEquiv.apply_symm_apply] using h.tsum_eq.symm

/-- Annihilation in occupation coordinates acts by a weighted backward shift. -/
theorem oneMode_annihilation_coefficient (c : oneModeNumberDomain) (n : ℕ) :
    hermiteHilbertBasis.repr (loweringState (oneModeCoordinateGraph c)) n =
      ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) * c.val (n + 1) := by
  rw [loweringState_coefficient, oneModeCoordinateGraph_state]
  change _ * (hermiteHilbertBasis.repr
    (hermiteHilbertBasis.repr.symm c.val)) (n + 1) = _
  rw [LinearIsometryEquiv.apply_symm_apply]

theorem oneMode_creation_coefficient_zero (c : oneModeNumberDomain) :
    hermiteHilbertBasis.repr (raisingState (oneModeCoordinateGraph c)) 0 = 0 :=
  raisingState_coefficient_zero _

theorem oneMode_creation_coefficient_succ (c : oneModeNumberDomain) (n : ℕ) :
    hermiteHilbertBasis.repr (raisingState (oneModeCoordinateGraph c)) (n + 1) =
      ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) * c.val n := by
  rw [raisingState_coefficient_succ, oneModeCoordinateGraph_state]
  change _ * (hermiteHilbertBasis.repr
    (hermiteHilbertBasis.repr.symm c.val)) n = _
  rw [LinearIsometryEquiv.apply_symm_apply]

/-- The canonical field and number form recover the one-mode energy. -/
theorem oneModeForm_eq_number_field (κ : ℝ) (c : oneModeNumberDomain) :
    oneModeForm κ c = (∑' n : ℕ, (n : ℝ) * ‖c.val n‖ ^ 2) - κ / 4 *
      ‖hermiteHilbertBasis.repr (loweringState (oneModeCoordinateGraph c)) +
        hermiteHilbertBasis.repr (raisingState (oneModeCoordinateGraph c))‖ ^ 2 := by
  rw [oneModeForm, oneModeQuadraticEnergy, loweringState_norm_sq,
    oneModeCoordinateGraph_state]
  change (∑' n : ℕ, (n : ℝ) *
      ‖(hermiteHilbertBasis.repr
        (hermiteHilbertBasis.repr.symm c.val)) n‖ ^ 2) - _ = _
  rw [LinearIsometryEquiv.apply_symm_apply, ← map_add, LinearIsometryEquiv.norm_map]
  rfl

/-- Squared graph norm of the square root of the number operator. -/
def oneModeNumberGraphNormSq (c : oneModeNumberDomain) : ℝ :=
  ‖c.val‖ ^ 2 + ∑' n : ℕ, (n : ℝ) * ‖c.val n‖ ^ 2

theorem oneModeCoordinateGraph_norm_sq (c : oneModeNumberDomain) :
    ‖oneModeCoordinateGraph c‖ ^ 2 = 2 * oneModeNumberGraphNormSq c := by
  have he := loweringState_norm_energy (oneModeCoordinateGraph c)
  have hn := loweringState_norm_sq (oneModeCoordinateGraph c)
  rw [oneModeCoordinateGraph_state] at hn he
  simp only [oneModeCoordinateUnitary, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.norm_map] at hn he
  rw [graph_norm_sq, oneModeCoordinateGraph_state, LinearIsometryEquiv.norm_map]
  unfold oneModeNumberGraphNormSq
  linarith

private theorem oneMode_dilation_bound_constant (κ : ℝ) (_hκ : κ < 1) :
    dilationGraphBound (Real.sqrt (Real.sqrt (1 - κ))) =
      max 1 (max (Real.sqrt (1 - κ)) (Real.sqrt (1 - κ))⁻¹) := by
  rw [dilationGraphBound, inv_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]

/-- A graph norm bound uniform over all vectors in one mode. -/
theorem oneModeDilation_number_graph_bound (κ : ℝ) (hκ : κ < 1) (c : oneModeNumberDomain) :
    oneModeNumberGraphNormSq (oneModeDilationInput κ hκ c) ≤
      max 1 (max (Real.sqrt (1 - κ)) (Real.sqrt (1 - κ))⁻¹) * oneModeNumberGraphNormSq c := by
  have h := spatialGraphDilation_norm_sq_le (Real.sqrt (Real.sqrt (1 - κ)))
    (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hκ))) (oneModeCoordinateGraph c)
  rw [← oneModeCoordinateGraph_dilation κ hκ c, oneModeCoordinateGraph_norm_sq,
    oneModeCoordinateGraph_norm_sq, oneMode_dilation_bound_constant κ hκ] at h
  linarith

/-- Inverse squeezing as a map on the number form domain. -/
def oneModeInverseDilationInput (κ : ℝ) (hκ : κ < 1) (c : oneModeNumberDomain) : oneModeNumberDomain :=
  ⟨(oneModeDilationUnitary κ hκ).symm c.val, by
    apply (oneModeDilationUnitary_mem_domain_iff κ hκ _).mp
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact c.property⟩

theorem oneModeCoordinateUnitary_dilation (κ : ℝ) (hκ : κ < 1) (c : OneModeCoordinates) :
    oneModeCoordinateUnitary (oneModeDilationUnitary κ hκ c) =
      spatialDilation (Real.sqrt (Real.sqrt (1 - κ)))
        (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hκ))) (oneModeCoordinateUnitary c) := by
  simp only [oneModeDilationUnitary, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply]

theorem oneModeCoordinateGraph_inverse_dilation (κ : ℝ) (hκ : κ < 1) (c : oneModeNumberDomain) :
    oneModeCoordinateGraph (oneModeInverseDilationInput κ hκ c) =
      spatialGraphDilation (Real.sqrt (Real.sqrt (1 - κ)))⁻¹
        (inv_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hκ))))
          (oneModeCoordinateGraph c) := by
  apply graph_state_injective
  dsimp only
  rw [oneModeCoordinateGraph_state, spatialGraphDilation_state, oneModeCoordinateGraph_state]
  apply (spatialDilation (Real.sqrt (Real.sqrt (1 - κ)))
    (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hκ)))).injective
  have h := congrArg oneModeCoordinateUnitary
    ((oneModeDilationUnitary κ hκ).apply_symm_apply c.val)
  rw [oneModeCoordinateUnitary_dilation] at h
  rw [show ∀ f : State, spatialDilation (Real.sqrt (Real.sqrt (1 - κ)))
      (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hκ)))
      (spatialDilation (Real.sqrt (Real.sqrt (1 - κ)))⁻¹
        (inv_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hκ)))) f) = f by
    intro f
    simpa only [inv_inv] using spatialDilation_inv_apply (Real.sqrt (Real.sqrt (1 - κ)))⁻¹
      (inv_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hκ)))) f]
  exact h

/-- The inverse satisfies the same graph norm bound. -/
theorem oneModeInverseDilation_number_graph_bound (κ : ℝ) (hκ : κ < 1) (c : oneModeNumberDomain) :
    oneModeNumberGraphNormSq (oneModeInverseDilationInput κ hκ c) ≤
      max 1 (max (Real.sqrt (1 - κ)) (Real.sqrt (1 - κ))⁻¹) * oneModeNumberGraphNormSq c := by
  have h := spatialGraphDilation_inverse_norm_sq_le (Real.sqrt (Real.sqrt (1 - κ)))
    (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hκ))) (oneModeCoordinateGraph c)
  rw [← oneModeCoordinateGraph_inverse_dilation κ hκ c, oneModeCoordinateGraph_norm_sq,
    oneModeCoordinateGraph_norm_sq, oneMode_dilation_bound_constant κ hκ] at h
  linarith

end StrongCoupling.Oscillator
