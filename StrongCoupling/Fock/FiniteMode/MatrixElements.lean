module

public import StrongCoupling.Fock.FiniteMode.Pairing
public import StrongCoupling.Fock.FiniteMode.Profiles

/-!
# Matrix elements on squeezed occupations
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys
open scoped InnerProductSpace Classical
open StrongCoupling.Oscillator
namespace Fock
variable {K : Type*} {M : ℕ}

/-- All other modes supply their exact orthonormal factors and the remaining
pairing is the full-domain one-mode mixed oscillator form. -/
theorem finiteMode_selected_pairing
    (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace) (κ : Fin M → ℝ) (hκ : ∀ l, κ l < 1)
    (i : Fin M) (m m' : Fin M → ℕ) (j j' : K →₀ ℕ)
    (u v : NumberRoot) (c d : oneModeNumberDomain)
    (hc : c.val = oneModeDilationUnitary (κ i) (hκ i) (lp.single 2 (m i) (1 : ℂ)))
    (hd : d.val = oneModeDilationUnitary (κ i) (hκ i) (lp.single 2 (m' i) (1 : ℂ)))
    (hu : HasModeProductCoefficients
      (fun l => oneModeDilationUnitary (κ l) (hκ l) (lp.single 2 (m l) (1 : ℂ))) j
      (finiteModeCoordinateUnitary b u.val))
    (hv : HasModeProductCoefficients
      (fun l => oneModeDilationUnitary (κ l) (hκ l) (lp.single 2 (m' l) (1 : ℂ))) j'
      (finiteModeCoordinateUnitary b v.val)) :
    inner ℂ
      (annihilationOnRoot (b (Sum.inl i)) u)
      (annihilationOnRoot (b (Sum.inl i)) v) -
    (((κ i / 4 : ℝ) : ℂ)) * inner ℂ (field (b (Sum.inl i)) u) (field (b (Sum.inl i)) v) =
      if ((fun l : {l : Fin M // l ≠ i} => m l),j) =
          ((fun l : {l : Fin M // l ≠ i} => m' l),j') then
        oneModeGraphPairing (κ i) (oneModeCoordinateGraph c) (oneModeCoordinateGraph d) else 0 := by
  have ha : inner ℂ
      (annihilationOnRoot (b (Sum.inl i)) u)
      (annihilationOnRoot (b (Sum.inl i)) v) =
      if ((fun l : {l : Fin M // l ≠ i} => m l),j) =
          ((fun l : {l : Fin M // l ≠ i} => m' l),j') then
        inner ℂ (oneModeAnnihilationCoordinates c) (oneModeAnnihilationCoordinates d) else 0 := by
    rw [← (finiteModeCoordinateUnitary b).inner_map_map
      (annihilationOnRoot (b (Sum.inl i)) u)
      (annihilationOnRoot (b (Sum.inl i)) v),
      finiteMode_annihilation_transformed_block b κ hκ i m j u c hc hu,
      finiteMode_annihilation_transformed_block b κ hκ i m' j' v d hd hv,
      finiteModeDilation_modeBlock_inner κ hκ]
    simp only [LinearIsometryEquiv.inner_map_map]
  have hf : inner ℂ (field (b (Sum.inl i)) u) (field (b (Sum.inl i)) v) =
      if ((fun l : {l : Fin M // l ≠ i} => m l),j) =
          ((fun l : {l : Fin M // l ≠ i} => m' l),j') then
        inner ℂ (oneModeFieldCoordinates c) (oneModeFieldCoordinates d) else 0 := by
    rw [← (finiteModeCoordinateUnitary b).inner_map_map
      (field (b (Sum.inl i)) u) (field (b (Sum.inl i)) v),
      finiteMode_field_transformed_block b κ hκ i m j u c hc hu,
      finiteMode_field_transformed_block b κ hκ i m' j' v d hd hv,
      finiteModeDilation_modeBlock_inner κ hκ]
    simp only [LinearIsometryEquiv.inner_map_map]
  rw [ha, hf]
  split_ifs
  · exact oneModeCanonical_pairing (κ i) c d
  · ring

/-- Exact residual-number decomposition obtained from the N and
selected annihilator pairings, with no substituted number operator. -/
theorem finiteMode_residual_pairing_hasSum
    (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace) (u v : NumberRoot) :
    HasSum (fun p : (Fin M → ℕ) × (K →₀ ℕ) => ((p.2.sum (fun _ n => n) : ℕ) : ℂ) *
      inner ℂ (finiteModeCoordinateUnitary b u.val p) (finiteModeCoordinateUnitary b v.val p))
      (inner ℂ (numberPower (1/2) u) (numberPower (1/2) v) -
        ∑ i : Fin M, inner ℂ
          (annihilationOnRoot (b (Sum.inl i)) u)
          (annihilationOnRoot (b (Sum.inl i)) v)) := by
  have hf := hasSum_sum (s := Finset.univ)
    (fun i _ => finiteMode_annihilation_pairing_hasSum b i u v)
  have h := (finiteMode_numberRoot_pairing_hasSum b u v).sub hf
  convert h using 1
  funext p
  dsimp only [finiteModeNumber]
  push_cast
  rw [← Finset.sum_mul]
  ring

/-- The joint occupation vector has its unit coordinate. -/
theorem finiteModeCoordinateUnitary_occupation
    (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace) (m : Fin M → ℕ) (j : K →₀ ℕ) :
    finiteModeCoordinateUnitary b
      (occupationFockVector b ((finiteModeOccupationEquiv M K).symm (m,j))) =
        lp.single 2 (m,j) (1 : ℂ) := by
  have hr := (occupationFockHilbertBasis b).repr_self ((finiteModeOccupationEquiv M K).symm (m,j))
  rw [occupationFockHilbertBasis_apply] at hr
  apply lp.ext
  funext p
  rw [finiteModeCoordinateUnitary_apply, hr]
  by_cases hp : p = (m,j)
  · subst p
    simp
  · have he : (finiteModeOccupationEquiv M K).symm p ≠
        (finiteModeOccupationEquiv M K).symm (m,j) :=
      fun h => hp ((finiteModeOccupationEquiv M K).symm.injective h)
    simp [lp.single_apply, hp, he]

/-- The physical squeezed occupation vector has the exact product profile. -/
theorem finiteModePhysicalDilation_occupation_profile
    (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace) (κ : Fin M → ℝ) (hκ : ∀ l, κ l < 1)
    (m : Fin M → ℕ) (j : K →₀ ℕ) :
    HasModeProductCoefficients
      (fun l => oneModeDilationUnitary (κ l) (hκ l) (lp.single 2 (m l) (1 : ℂ))) j
      (finiteModeCoordinateUnitary b (finiteModePhysicalDilation b κ hκ
        (occupationFockVector b ((finiteModeOccupationEquiv M K).symm (m,j))))) := by
  rw [finiteModePhysicalDilation_coordinates, finiteModeCoordinateUnitary_occupation]
  convert finiteModeDilation_single_profile κ hκ m j using 1; congr 1
  apply lp.ext
  funext p
  by_cases hp : p = (m,j) <;> simp [lp.single_apply, hp]

/-- Explicit selected-mode diagonal weight, with all other orthogonal factors,
on the entire physical operator domains used in the finite core calculation. -/
theorem finiteMode_selected_dilated_single_pairing
    (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace) (κ : Fin M → ℝ) (hκ : ∀ l, κ l < 1)
    (i : Fin M) (m m' : Fin M → ℕ) (j j' : K →₀ ℕ)
    (u v : NumberRoot)
    (hu : HasModeProductCoefficients
      (fun l => oneModeDilationUnitary (κ l) (hκ l) (lp.single 2 (m l) (1 : ℂ))) j
      (finiteModeCoordinateUnitary b u.val))
    (hv : HasModeProductCoefficients
      (fun l => oneModeDilationUnitary (κ l) (hκ l) (lp.single 2 (m' l) (1 : ℂ))) j'
      (finiteModeCoordinateUnitary b v.val)) :
    inner ℂ
      (annihilationOnRoot (b (Sum.inl i)) u)
      (annihilationOnRoot (b (Sum.inl i)) v) -
    (((κ i / 4 : ℝ) : ℂ)) * inner ℂ (field (b (Sum.inl i)) u) (field (b (Sum.inl i)) v) =
      if ((fun l : {l : Fin M // l ≠ i} => m l),j) =
          ((fun l : {l : Fin M // l ≠ i} => m' l),j') then
        (((Real.sqrt (1 - κ i) * m i + (Real.sqrt (1 - κ i) - 1) / 2 : ℝ) : ℂ)) *
          inner ℂ (lp.single 2 (m i) (1 : ℂ) : OneModeCoordinates) (lp.single 2 (m' i) (1 : ℂ))
      else 0 := by
  let c := oneModeDilationInput (κ i) (hκ i)
    ⟨lp.single 2 (m i) (1 : ℂ), oneModeNumberDomain_single (m i)⟩
  let d := oneModeDilationInput (κ i) (hκ i)
    ⟨lp.single 2 (m' i) (1 : ℂ), oneModeNumberDomain_single (m' i)⟩
  rw [finiteMode_selected_pairing b κ hκ i m m' j j' u v c d rfl rfl hu hv]
  split_ifs
  · rw [← oneModeCanonical_pairing]
    exact oneModeCanonical_dilated_single_pairing (κ i) (hκ i) (m i) (m' i)
  · rfl

/-- The residual number is fixed on the product block, as required
by the matrix calculation. -/
theorem finiteMode_residual_pairing_of_profile
    (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace) (u v : NumberRoot)
    (f : Fin M → OneModeCoordinates) (j : K →₀ ℕ)
    (hu : HasModeProductCoefficients f j (finiteModeCoordinateUnitary b u.val)) :
    inner ℂ (numberPower (1/2) u) (numberPower (1/2) v) -
      ∑ i : Fin M, inner ℂ
        (annihilationOnRoot (b (Sum.inl i)) u)
        (annihilationOnRoot (b (Sum.inl i)) v) =
      ((j.sum (fun _ n => n) : ℕ) : ℂ) * inner ℂ u.val v.val := by
  have hi : HasSum (fun p : (Fin M → ℕ) × (K →₀ ℕ) =>
      inner ℂ (finiteModeCoordinateUnitary b u.val p) (finiteModeCoordinateUnitary b v.val p))
      (inner ℂ u.val v.val) := by
    rw [← (finiteModeCoordinateUnitary b).inner_map_map u.val v.val, lp.inner_eq_tsum]
    exact (lp.summable_inner (𝕜 := ℂ) (finiteModeCoordinateUnitary b u.val)
      (finiteModeCoordinateUnitary b v.val)).hasSum
  have hc : HasSum (fun p : (Fin M → ℕ) × (K →₀ ℕ) => ((p.2.sum (fun _ n => n) : ℕ) : ℂ) *
      inner ℂ (finiteModeCoordinateUnitary b u.val p) (finiteModeCoordinateUnitary b v.val p))
      (((j.sum (fun _ n => n) : ℕ) : ℂ) * inner ℂ u.val v.val) := by
    convert hi.mul_left (((j.sum (fun _ n => n) : ℕ) : ℂ)) using 1
    funext p
    rcases p with ⟨m,k⟩
    by_cases hk : k = j
    · subst k
      rfl
    · have hz : finiteModeCoordinateUnitary b u.val (m,k) = 0 := by
        rw [hu]
        simp [hk]
      rw [hz, inner_zero_left, mul_zero, mul_zero]
  exact (finiteMode_residual_pairing_hasSum b u v).unique hc

/-- Product profiles of squeezed occupation vectors have their original
orthonormal inner products, by the finite product unitary. -/
theorem finiteMode_inner_of_dilated_profiles
    (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace) (κ : Fin M → ℝ) (hκ : ∀ l, κ l < 1)
    (m m' : Fin M → ℕ) (j j' : K →₀ ℕ) (u v : Space)
    (hu : HasModeProductCoefficients
      (fun l => oneModeDilationUnitary (κ l) (hκ l) (lp.single 2 (m l) (1 : ℂ))) j
      (finiteModeCoordinateUnitary b u))
    (hv : HasModeProductCoefficients
      (fun l => oneModeDilationUnitary (κ l) (hκ l) (lp.single 2 (m' l) (1 : ℂ))) j'
      (finiteModeCoordinateUnitary b v)) :
    inner ℂ u v = inner ℂ
      (finiteModeCoordinateUnitary b
        (occupationFockVector b ((finiteModeOccupationEquiv M K).symm (m,j))))
      (finiteModeCoordinateUnitary b
        (occupationFockVector b ((finiteModeOccupationEquiv M K).symm (m',j')))) := by
  have hu' := product_profile_unique hu (finiteModePhysicalDilation_occupation_profile b κ hκ m j)
  have hv' := product_profile_unique hv (finiteModePhysicalDilation_occupation_profile b κ hκ m' j')
  rw [← (finiteModeCoordinateUnitary b).inner_map_map u v, hu', hv',
    LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map,
    LinearIsometryEquiv.inner_map_map]

private theorem coordinateSingle_inner {I : Type*} [DecidableEq I] (x y : I) :
    inner ℂ (lp.single 2 x (1 : ℂ) : lp (fun _ : I => ℂ) 2) (lp.single 2 y (1 : ℂ)) = if x = y then 1 else 0 := by
  rw [lp.inner_single_left]
  by_cases h : x = y
  · subst y
    simp
  · simp [lp.single_apply, h]

/-- Each selected mixed pairing factors by the full occupation inner product. -/
theorem finiteMode_selected_pairing_factor
    (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace) (κ : Fin M → ℝ) (hκ : ∀ l, κ l < 1)
    (i : Fin M) (m m' : Fin M → ℕ) (j j' : K →₀ ℕ)
    (u v : NumberRoot)
    (hu : HasModeProductCoefficients
      (fun l => oneModeDilationUnitary (κ l) (hκ l) (lp.single 2 (m l) (1 : ℂ))) j
      (finiteModeCoordinateUnitary b u.val))
    (hv : HasModeProductCoefficients
      (fun l => oneModeDilationUnitary (κ l) (hκ l) (lp.single 2 (m' l) (1 : ℂ))) j'
      (finiteModeCoordinateUnitary b v.val)) :
    inner ℂ
      (annihilationOnRoot (b (Sum.inl i)) u)
      (annihilationOnRoot (b (Sum.inl i)) v) -
    (((κ i / 4 : ℝ) : ℂ)) * inner ℂ (field (b (Sum.inl i)) u) (field (b (Sum.inl i)) v) =
      (((Real.sqrt (1 - κ i) * m i + (Real.sqrt (1 - κ i) - 1) / 2 : ℝ) : ℂ)) * inner ℂ u.val v.val := by
  rw [finiteMode_selected_dilated_single_pairing b κ hκ i m m' j j' u v hu hv,
    finiteMode_inner_of_dilated_profiles b κ hκ m m' j j' u.val v.val hu hv,
    finiteModeCoordinateUnitary_occupation, finiteModeCoordinateUnitary_occupation,
    coordinateSingle_inner, coordinateSingle_inner]
  have heq : (m,j) = (m',j') ↔
      ((fun l : {l : Fin M // l ≠ i} => m l),j) =
        ((fun l : {l : Fin M // l ≠ i} => m' l),j') ∧ m i = m' i := by
    constructor
    · intro h
      rcases Prod.mk.inj h with ⟨rfl,rfl⟩
      exact ⟨rfl,rfl⟩
    · rintro ⟨hq,hi⟩
      apply Prod.ext
      · funext l
        by_cases hl : l = i
        · subst l
          exact hi
        · exact congrArg (fun q : ({l : Fin M // l ≠ i} → ℕ) × (K →₀ ℕ) => q.1 ⟨l,hl⟩) hq
      · exact congrArg (fun q : ({l : Fin M // l ≠ i} → ℕ) × (K →₀ ℕ) => q.2) hq
  by_cases hr : ((fun l : {l : Fin M // l ≠ i} => m l),j) =
      ((fun l : {l : Fin M // l ≠ i} => m' l),j')
  · by_cases hi : m i = m' i <;> simp [hr, hi, heq]
  · simp [hr, heq]

/-- The complete physical finite-mode mixed matrix, including residual number.
No finite-support assumption is made on the squeezed vectors. -/
theorem finiteMode_dilated_profile_pairing
    (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace) (κ : Fin M → ℝ) (hκ : ∀ l, κ l < 1)
    (m m' : Fin M → ℕ) (j j' : K →₀ ℕ)
    (u v : NumberRoot)
    (hu : HasModeProductCoefficients
      (fun l => oneModeDilationUnitary (κ l) (hκ l) (lp.single 2 (m l) (1 : ℂ))) j
      (finiteModeCoordinateUnitary b u.val))
    (hv : HasModeProductCoefficients
      (fun l => oneModeDilationUnitary (κ l) (hκ l) (lp.single 2 (m' l) (1 : ℂ))) j'
      (finiteModeCoordinateUnitary b v.val)) :
    inner ℂ (numberPower (1/2) u) (numberPower (1/2) v) -
      (1/4 : ℂ) * ∑ i : Fin M, (κ i : ℂ) *
        inner ℂ (field (b (Sum.inl i)) u) (field (b (Sum.inl i)) v) =
      (((1/2 : ℝ) * (∑ i : Fin M, (Real.sqrt (1 - κ i) - 1)) +
        (∑ i : Fin M, Real.sqrt (1 - κ i) * m i) + ((j.sum (fun _ n => n) : ℕ) : ℝ) : ℝ) : ℂ) *
          inner ℂ u.val v.val := by
  have hr := finiteMode_residual_pairing_of_profile b u v _ j hu
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => finiteMode_selected_pairing_factor b κ hκ i m m' j j' u v hu hv)
  have hsplit : (∑ i : Fin M, (((κ i / 4 : ℝ) : ℂ)) *
      inner ℂ (field (b (Sum.inl i)) u) (field (b (Sum.inl i)) v)) =
      (1/4 : ℂ) * ∑ i : Fin M, (κ i : ℂ) *
        inner ℂ (field (b (Sum.inl i)) u) (field (b (Sum.inl i)) v) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  rw [Finset.sum_sub_distrib, hsplit] at hs
  have hreal : (∑ i : Fin M,
      (Real.sqrt (1 - κ i) * m i + (Real.sqrt (1 - κ i) - 1) / 2)) =
      (∑ i : Fin M, Real.sqrt (1 - κ i) * m i) +
        (1/2 : ℝ) * (∑ i : Fin M, (Real.sqrt (1 - κ i) - 1)) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_div]
    ring
  have hcoeff : (∑ i : Fin M,
      (((Real.sqrt (1 - κ i) * m i + (Real.sqrt (1 - κ i) - 1) / 2 : ℝ) : ℂ)) * inner ℂ u.val v.val) =
      ((((∑ i : Fin M, Real.sqrt (1 - κ i) * m i) +
        (1/2 : ℝ) * (∑ i : Fin M, (Real.sqrt (1 - κ i) - 1)) : ℝ) : ℂ)) * inner ℂ u.val v.val := by
    rw [← Finset.sum_mul]
    congr 1
    exact_mod_cast hreal
  rw [hcoeff] at hs
  calc
    _ = (inner ℂ (numberPower (1/2) u) (numberPower (1/2) v) -
        ∑ i : Fin M, inner ℂ
          (annihilationOnRoot (b (Sum.inl i)) u)
          (annihilationOnRoot (b (Sum.inl i)) v)) +
      ((∑ i : Fin M, inner ℂ
          (annihilationOnRoot (b (Sum.inl i)) u)
          (annihilationOnRoot (b (Sum.inl i)) v)) -
        (1/4 : ℂ) * ∑ i : Fin M, (κ i : ℂ) *
          inner ℂ (field (b (Sum.inl i)) u) (field (b (Sum.inl i)) v)) := by ring
    _ = _ := by
      rw [hr, hs]
      simp only [Complex.ofReal_add, Complex.ofReal_natCast]
      ring

end Fock

end
