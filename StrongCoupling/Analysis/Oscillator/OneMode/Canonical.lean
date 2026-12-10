module

public import StrongCoupling.Analysis.Oscillator.OneMode.Pairing

/-!
# Creation, annihilation and the field in one-mode coordinates
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open scoped InnerProductSpace
namespace StrongCoupling.Oscillator

/-- Every occupation basis vector belongs to the number form domain. -/
theorem oneModeNumberDomain_single (n : ℕ) :
    (lp.single 2 n (1 : ℂ) : OneModeCoordinates) ∈ oneModeNumberDomain := by
  rw [mem_oneModeNumberDomain_iff]
  have h : (fun k : ℕ => (k : ℝ) * ‖(lp.single 2 n (1 : ℂ) : OneModeCoordinates) k‖ ^ 2) =
      (fun k => if k = n then (n : ℝ) else 0) := by
    funext k
    by_cases hk : k = n
    · subst k
      simp
    · simp [lp.single_apply, hk]
  rw [h]
  exact (hasSum_ite_eq n (n : ℝ)).summable

/-- The graph of an occupation basis vector is the corresponding Hermite graph vector. -/
theorem oneModeCoordinateGraph_single (n : ℕ) :
    oneModeCoordinateGraph ⟨lp.single 2 n (1 : ℂ), oneModeNumberDomain_single n⟩ =
      schwartzGraph (complexHermiteFunction n) := by
  apply graph_state_injective
  dsimp only
  rw [oneModeCoordinateGraph_state, schwartzGraph_state, oneModeCoordinateUnitary_single]
  rfl

/-- Annihilation in occupation coordinates. -/
def oneModeAnnihilationCoordinates (c : oneModeNumberDomain) : OneModeCoordinates :=
  hermiteHilbertBasis.repr (loweringState (oneModeCoordinateGraph c))

/-- Creation in occupation coordinates. -/
def oneModeCreationCoordinates (c : oneModeNumberDomain) : OneModeCoordinates :=
  hermiteHilbertBasis.repr (raisingState (oneModeCoordinateGraph c))

/-- The canonical field in occupation coordinates. -/
def oneModeFieldCoordinates (c : oneModeNumberDomain) : OneModeCoordinates :=
  hermiteHilbertBasis.repr (fieldState (oneModeCoordinateGraph c))

theorem oneModeAnnihilationCoordinates_apply (c : oneModeNumberDomain) (n : ℕ) :
    oneModeAnnihilationCoordinates c n = (Real.sqrt (n + 1 : ℝ) : ℂ) * c.val (n + 1) :=
  oneMode_annihilation_coefficient c n

theorem oneModeCreationCoordinates_apply (c : oneModeNumberDomain) (n : ℕ) :
    oneModeCreationCoordinates c n =
      if n = 0 then 0 else (Real.sqrt (n : ℝ) : ℂ) * c.val (n - 1) := by
  cases n with
  | zero => exact oneMode_creation_coefficient_zero c
  | succ n => simpa only [oneModeCreationCoordinates, Nat.add_sub_cancel,
      Nat.succ_ne_zero, ite_false, Nat.cast_add, Nat.cast_one] using oneMode_creation_coefficient_succ c n

theorem oneModeFieldCoordinates_eq_add (c : oneModeNumberDomain) :
    oneModeFieldCoordinates c = oneModeAnnihilationCoordinates c + oneModeCreationCoordinates c := by
  exact map_add hermiteHilbertBasis.repr _ _

theorem oneModeFieldCoordinates_apply (c : oneModeNumberDomain) (n : ℕ) :
    oneModeFieldCoordinates c n = (Real.sqrt (n + 1 : ℝ) : ℂ) * c.val (n + 1) +
      (if n = 0 then 0 else (Real.sqrt (n : ℝ) : ℂ) * c.val (n - 1)) := by
  rw [oneModeFieldCoordinates_eq_add]
  change oneModeAnnihilationCoordinates c n + oneModeCreationCoordinates c n = _
  rw [oneModeAnnihilationCoordinates_apply, oneModeCreationCoordinates_apply]

private def loweringGraphMap : graph →ₗ[ℂ] State :=
  ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
    (((PiLp.projₗ 2 _ 2).comp graph.subtype) + ((PiLp.projₗ 2 _ 1).comp graph.subtype))

private def fieldGraphMap : graph →ₗ[ℂ] State :=
  (((Real.sqrt 2 : ℝ) : ℂ)) • ((PiLp.projₗ 2 _ 2).comp graph.subtype)

private theorem loweringGraphMap_apply (u : graph) : loweringGraphMap u = loweringState u := rfl
private theorem fieldGraphMap_apply (u : graph) : fieldGraphMap u = fieldState u :=
  (fieldState_eq_position u).symm

private def canonicalGraphPairing (κ : ℝ) : MathPhys.Form graph :=
  ((innerₛₗ ℂ).comp loweringGraphMap).compl₂ loweringGraphMap -
    (((κ / 4 : ℝ) : ℂ)) • ((innerₛₗ ℂ).comp fieldGraphMap).compl₂ fieldGraphMap

private theorem canonicalGraphPairing_apply (κ : ℝ) (u v : graph) :
    canonicalGraphPairing κ u v = inner ℂ (loweringState u) (loweringState v) -
      (((κ / 4 : ℝ) : ℂ)) * inner ℂ (fieldState u) (fieldState v) := by
  simp [canonicalGraphPairing, loweringGraphMap_apply, fieldGraphMap_apply]

private theorem graphForm_polarization (B : MathPhys.Form graph) (u v : graph) :
    B u v = (B (u+v) (u+v) - B (u-v) (u-v) +
      Complex.I * B (u-Complex.I • v) (u-Complex.I • v) -
      Complex.I * B (u+Complex.I • v) (u+Complex.I • v)) / 4 := by
  simp only [map_add, map_sub, map_smulₛₗ, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq]
  ring

private theorem canonicalGraphPairing_eq (κ : ℝ) :
    canonicalGraphPairing κ = oneModeGraphPairing κ := by
  have hs (u : graph) : canonicalGraphPairing κ u u = oneModeGraphPairing κ u u := by
    rw [canonicalGraphPairing_apply, oneModeGraphPairing_self, oneModeQuadraticEnergy]
    have hi (x : State) : inner ℂ x x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
      rfl
    rw [hi, hi]
    push_cast
    ring
  ext u v
  rw [graphForm_polarization (canonicalGraphPairing κ),
    graphForm_polarization (oneModeGraphPairing κ)]
  simp only [hs]

/-- Polarization identifies the canonical pairings with the mixed differential form on the full
oscillator graph. -/
theorem oneModeCanonical_pairing (κ : ℝ) (c d : oneModeNumberDomain) :
    inner ℂ (oneModeAnnihilationCoordinates c) (oneModeAnnihilationCoordinates d) -
      (((κ / 4 : ℝ) : ℂ)) * inner ℂ (oneModeFieldCoordinates c) (oneModeFieldCoordinates d) =
    oneModeGraphPairing κ (oneModeCoordinateGraph c) (oneModeCoordinateGraph d) := by
  simp only [oneModeAnnihilationCoordinates, oneModeFieldCoordinates,
    LinearIsometryEquiv.inner_map_map]
  rw [← canonicalGraphPairing_apply, canonicalGraphPairing_eq]

/-- Matrix elements of the canonical form between squeezed occupation vectors. -/
theorem oneModeCanonical_dilated_single_pairing (κ : ℝ) (hκ : κ < 1) (n m : ℕ) :
    let c := oneModeDilationInput κ hκ ⟨lp.single 2 n (1 : ℂ), oneModeNumberDomain_single n⟩
    let d := oneModeDilationInput κ hκ ⟨lp.single 2 m (1 : ℂ), oneModeNumberDomain_single m⟩
    inner ℂ (oneModeAnnihilationCoordinates c) (oneModeAnnihilationCoordinates d) -
      (((κ / 4 : ℝ) : ℂ)) * inner ℂ (oneModeFieldCoordinates c) (oneModeFieldCoordinates d) =
    (((Real.sqrt (1 - κ) * n + (Real.sqrt (1 - κ) - 1) / 2 : ℝ) : ℂ)) *
      inner ℂ (lp.single 2 n (1 : ℂ) : OneModeCoordinates) (lp.single 2 m (1 : ℂ)) := by
  dsimp only
  rw [oneModeCanonical_pairing, oneModeCoordinateGraph_dilation κ hκ,
    oneModeCoordinateGraph_dilation κ hκ, oneModeCoordinateGraph_single,
    oneModeCoordinateGraph_single, oneModeGraphPairing_dilated_hermite κ hκ]
  congr 1
  rw [← oneModeCoordinateUnitary.inner_map_map
    (lp.single 2 n (1 : ℂ)) (lp.single 2 m (1 : ℂ)),
    oneModeCoordinateUnitary_single, oneModeCoordinateUnitary_single]

end StrongCoupling.Oscillator
