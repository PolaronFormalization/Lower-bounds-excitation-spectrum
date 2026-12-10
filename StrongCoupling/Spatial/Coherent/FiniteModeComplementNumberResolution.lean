import StrongCoupling.Analysis.Oscillator.FiniteMode.Dilation
import StrongCoupling.Spatial.Coherent.FiniteModeHardSupport
import StrongCoupling.Spatial.Occupation.FiniteModeDiagonalForm
import StrongCoupling.Spatial.Occupation.FiniteModeQuadraticForm

/-!
# Finite Mode Complement Number Resolution
-/

section

/-! Actual residual coefficients on the original complete number-half graph.
Their domains follow from the total occupation number, without a new operator. -/
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace Topology ENNReal
namespace Spatial.Bosons
variable {J : Type*} {d : ℕ}

private theorem summable_number_section {A B : Type*} (w : A → ℕ) (r : B → ℕ)
    (c : A → ℂ) (i : B → A) (hi : Function.Injective i) (hr : ∀ q, r q ≤ w (i q))
    (hs : Summable (fun m => (w m:ℝ)*‖c m‖^2)) :
    Summable (fun q => (r q:ℝ)*‖c (i q)‖^2) := by
  have ht := hs.comp_injective hi
  exact ht.of_nonneg_of_le (fun q => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    (fun q => mul_le_mul_of_nonneg_right (by exact_mod_cast hr q) (sq_nonneg _))

/-- Every actual finite-mode coefficient is in the original complementary
number-half domain whenever the original Fock input is in its number domain. -/
theorem finiteModeFockFactorization_numberHalf_domain
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (u : BosonicFockSpace)
    (hu : u ∈ (numberPower Sector (1/2)).domain) (p : Fin d → ℕ) :
    (finiteModeFockFactorization b u p).val ∈ (numberPower Sector (1/2)).domain := by
  let i : (J →₀ ℕ) → (Fin d ⊕ J →₀ ℕ) := fun q => (finiteModeOccupationEquiv d J).symm (p,q)
  have hi : Function.Injective i := by
    intro q q' h
    exact congrArg Prod.snd ((finiteModeOccupationEquiv d J).symm.injective h)
  have hr (q : J →₀ ℕ) : q.sum (fun _ k => k) ≤ (i q).sum (fun _ k => k) := by
    dsimp only [i]
    rw [finiteModeOccupation_particle_number]
    exact Nat.le_add_left _ _
  have hs := summable_number_section (fun m : Fin d ⊕ J →₀ ℕ => m.sum (fun _ k => k))
    (fun q : J →₀ ℕ => q.sum (fun _ k => k))
    (fun m => (occupationFockHilbertBasis b).repr u m) i hi hr
    ((phononNumberHalf_domain_occupation_iff b u).mp hu)
  apply (complementNumberHalf_domain_iff b (finiteModeFockFactorization b u p)).mpr
  convert hs using 1
  funext q
  change ((q.sum (fun _ k => k):ℕ):ℝ)*‖complementOccupationCoordinates b (finiteModeFockFactorization b u p) q‖^2 =
    ((q.sum (fun _ k => k):ℕ):ℝ)*‖(occupationFockHilbertBasis b).repr u ((finiteModeOccupationEquiv d J).symm (p,q))‖^2
  rw [finiteModeFockFactorization_coefficient]

/-- Canonical use of the existing weighted-domain isometry to admit an
original number-domain vector, avoiding a new graph or norm convention. -/
def numberHalfGraphOfDomain (v : BosonicFockSpace)
    (hv : v ∈ (numberPower Sector (1/2)).domain) : PhononNumberFormGraph :=
  (numberDomainIsometry Sector (1/2) (by norm_num)).symm
    ((numberWeightedGraph Sector (1/2) (by norm_num)).product
      ⟨v,by rw [phononNumberFormGraph_domain]; exact hv⟩)

theorem numberHalfGraphOfDomain_embedding (v : BosonicFockSpace)
    (hv : v ∈ (numberPower Sector (1/2)).domain) :
    numberDomainEmbedding (1/2) (by norm_num) (numberHalfGraphOfDomain v hv) = v := by
  unfold numberDomainEmbedding numberHalfGraphOfDomain
  change (numberWeightedGraph Sector (1/2) (by norm_num)).embedding
    ((numberDomainIsometry Sector (1/2) (by norm_num))
      ((numberDomainIsometry Sector (1/2) (by norm_num)).symm
        ((numberWeightedGraph Sector (1/2) (by norm_num)).product _))) = v
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (numberWeightedGraph Sector (1/2) (by norm_num)).embedding_product _

/-- The genuine residual number graph coefficient of a full number-graph input. -/
def finiteModeNumberGraphCoefficient (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (p : Fin d → ℕ) (u : PhononNumberFormGraph) : PhononNumberFormGraph :=
  numberHalfGraphOfDomain (finiteModeFockFactorization b (numberDomainEmbedding (1/2) (by norm_num) u) p).val
    (finiteModeFockFactorization_numberHalf_domain b _ (numberHalfWeightedInput u).property p)

theorem finiteModeNumberGraphCoefficient_embedding (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (p : Fin d → ℕ) (u : PhononNumberFormGraph) :
    numberDomainEmbedding (1/2) (by norm_num) (finiteModeNumberGraphCoefficient b p u) =
      (finiteModeFockFactorization b (numberDomainEmbedding (1/2) (by norm_num) u) p).val :=
  numberHalfGraphOfDomain_embedding _ _

private theorem numberGraph_occupation_hasSum {K : Type*} (b : HilbertBasis K ℂ OneBoson)
    (u : PhononNumberFormGraph) :
    HasSum (fun m : K →₀ ℕ => (((m.sum (fun _ k => k):ℕ):ℝ)+1)*
      ‖(occupationFockHilbertBasis b).repr (numberDomainEmbedding (1/2) (by norm_num) u) m‖^2) (‖u‖^2) := by
  have hN := occupationNumberHalf_hasSum b (numberHalfWeightedInput u)
  change HasSum (fun m : K →₀ ℕ => ((m.sum (fun _ k => k):ℕ):ℝ)*
    ‖(occupationFockHilbertBasis b).repr (numberDomainEmbedding (1/2) (by norm_num) u) m‖^2)
      (‖numberHalfMap u‖^2) at hN
  have h0 : HasSum (fun m : K →₀ ℕ =>
      ‖(occupationFockHilbertBasis b).repr (numberDomainEmbedding (1/2) (by norm_num) u) m‖^2)
      (‖numberDomainEmbedding (1/2) (by norm_num) u‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,LinearIsometryEquiv.norm_map,Submodule.norm_coe] using
      lp.hasSum_norm (show 0 < (2:ℝ≥0∞).toReal by norm_num)
        ((occupationFockHilbertBasis b).repr (numberDomainEmbedding (1/2) (by norm_num) u))
  rw [phononNumberFormGraph_norm_energy]
  convert h0.add hN using 1
  funext m
  ring

private theorem finiteModeNumberGraphCoefficient_hasSum
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (p : Fin d → ℕ) (u : PhononNumberFormGraph) :
    HasSum (fun q : J →₀ ℕ => (((q.sum (fun _ k => k):ℕ):ℝ)+1)*
      ‖complementOccupationCoordinates b
        (finiteModeFockFactorization b (numberDomainEmbedding (1/2) (by norm_num) u) p) q‖^2)
      (‖finiteModeNumberGraphCoefficient b p u‖^2) := by
  let v := finiteModeFockFactorization b (numberDomainEmbedding (1/2) (by norm_num) u) p
  let V := finiteModeNumberGraphCoefficient b p u
  have hv : v.val ∈ (numberPower Sector (1/2)).domain :=
    finiteModeFockFactorization_numberHalf_domain b _ (numberHalfWeightedInput u).property p
  have he : numberDomainEmbedding (1/2) (by norm_num) V = v.val :=
    finiteModeNumberGraphCoefficient_embedding b p u
  have hi : numberHalfWeightedInput V = ⟨v.val,hv⟩ := by
    apply Subtype.ext
    exact he
  have hmap : numberHalfMap V = numberPower Sector (1/2) ⟨v.val,hv⟩ := by
    change numberPower Sector (1/2) (numberHalfWeightedInput V) = _
    rw [hi]
  have hN := complementNumberHalf_hasSum b v hv
  rw [← hmap] at hN
  have h0 : HasSum (fun q : J →₀ ℕ => ‖complementOccupationCoordinates b v q‖^2) (‖v.val‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,LinearIsometryEquiv.norm_map,Submodule.norm_coe] using
      lp.hasSum_norm (show 0 < (2:ℝ≥0∞).toReal by norm_num) (complementOccupationCoordinates b v)
  change HasSum _ (‖V‖^2)
  rw [phononNumberFormGraph_norm_energy,he]
  convert h0.add hN using 1
  funext q
  ring

/-- Taking a fixed residual coefficient is a contraction in the original
number-half graph norm: q+1 ≤ |p|+q+1 in the actual occupation coordinates. -/
theorem finiteModeNumberGraphCoefficient_norm_le
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (p : Fin d → ℕ) (u : PhononNumberFormGraph) :
    ‖finiteModeNumberGraphCoefficient b p u‖ ≤ ‖u‖ := by
  let i : (J →₀ ℕ) → (Fin d ⊕ J →₀ ℕ) := fun q => (finiteModeOccupationEquiv d J).symm (p,q)
  have hi : Function.Injective i := by
    intro q q' h
    exact congrArg Prod.snd ((finiteModeOccupationEquiv d J).symm.injective h)
  have hb := finiteModeNumberGraphCoefficient_hasSum b p u
  have hf := numberGraph_occupation_hasSum b u
  have hh := hb.summable.tsum_le_tsum_of_inj i hi
    (fun m _ => mul_nonneg (by positivity) (sq_nonneg _))
    (fun q => by
      dsimp only [i]
      rw [finiteModeOccupation_particle_number,Nat.cast_add,finiteModeFockFactorization_coefficient]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have hp : (0:ℝ) ≤ ((∑ k, p k : ℕ):ℝ) := Nat.cast_nonneg _
      linarith) hf.summable
  rw [hb.tsum_eq,hf.tsum_eq] at hh
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh

private theorem numberHalfGraphEmbedding_injective :
    Function.Injective (numberDomainEmbedding (1/2) (by norm_num)) := by
  intro u v h
  apply (numberDomainIsometry Sector (1/2) (by norm_num)).injective
  change (numberWeightedGraph Sector (1/2) (by norm_num)).embedding
    (numberDomainIsometry Sector (1/2) (by norm_num) u) =
    (numberWeightedGraph Sector (1/2) (by norm_num)).embedding
      (numberDomainIsometry Sector (1/2) (by norm_num) v) at h
  exact (numberWeightedGraph Sector (1/2) (by norm_num)).embedding_injective h

private def finiteModeNumberCoefficientAmbient (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (p : Fin d → ℕ) : BosonicFockSpace →L[ℂ] BosonicFockSpace :=
  (complementOccupationFock b).toSubmodule.subtypeL.comp
    ((lp.evalCLM ℂ (fun _ : Fin d → ℕ => complementOccupationFock b) 2 p).comp
      (finiteModeFockFactorization b).toContinuousLinearEquiv.toContinuousLinearMap)

private theorem finiteModeNumberGraphCoefficient_embedding_clm
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (p : Fin d → ℕ) (u : PhononNumberFormGraph) :
    numberDomainEmbedding (1/2) (by norm_num) (finiteModeNumberGraphCoefficient b p u) =
      finiteModeNumberCoefficientAmbient b p (numberDomainEmbedding (1/2) (by norm_num) u) :=
  finiteModeNumberGraphCoefficient_embedding b p u

/-- The proved bounded residual number-graph coefficient; no new number operator. -/
def finiteModeNumberGraphCoefficientCLM (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (p : Fin d → ℕ) : PhononNumberFormGraph →L[ℂ] PhononNumberFormGraph :=
  LinearMap.mkContinuous
    { toFun := finiteModeNumberGraphCoefficient b p
      map_add' := fun u v => by
        apply numberHalfGraphEmbedding_injective
        simp only [finiteModeNumberGraphCoefficient_embedding_clm,map_add]
      map_smul' := fun c u => by
        apply numberHalfGraphEmbedding_injective
        simp only [finiteModeNumberGraphCoefficient_embedding_clm,map_smul,RingHom.id_apply] }
    1 (fun u => by
      change ‖finiteModeNumberGraphCoefficient b p u‖ ≤ 1*‖u‖
      simpa only [one_mul] using finiteModeNumberGraphCoefficient_norm_le b p u)

end Spatial.Bosons

end
end

section

/-! Residual number resolution on the original number form domain. The
quadratic form is the original total number minus selected modal annihilators. -/
noncomputable section
open scoped BigOperators InnerProductSpace ENNReal
namespace Spatial.Bosons
variable {J : Type*} {d : ℕ}

/-- The original complementary number form N minus the selected modal numbers. -/
def finiteModeComplementNumberEnergy (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (u : PhononNumberFormGraph) : ℝ :=
  ‖numberHalfMap u‖^2 - ∑ j : Fin d, ‖ordinaryAnnihilationHalfMap (b (Sum.inl j)) u‖^2

/-- The κ=1 diagonal identity, with its constant mass term restored, is
exactly the complementary occupation-number identity. -/
theorem finiteModeComplementNumberEnergy_hasSum
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (u : PhononNumberFormGraph) :
    HasSum (fun p : (Fin d → ℕ) × (J →₀ ℕ) => ((p.2.sum (fun _ n => n):ℕ):ℝ) *
      ‖finiteModeCoordinateUnitary b (numberDomainEmbedding (1/2) (by norm_num) u) p‖^2)
      (finiteModeComplementNumberEnergy b u) := by
  have hD := finiteModeDiagonalEnergy_hasSum b (fun _ => 1) u
  have hM : HasSum (fun p : (Fin d → ℕ) × (J →₀ ℕ) =>
      ‖finiteModeCoordinateUnitary b (numberDomainEmbedding (1/2) (by norm_num) u) p‖^2)
      (‖numberDomainEmbedding (1/2) (by norm_num) u‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,LinearIsometryEquiv.norm_map] using
      lp.hasSum_norm (show 0 < (2:ℝ≥0∞).toReal by norm_num)
        (finiteModeCoordinateUnitary b (numberDomainEmbedding (1/2) (by norm_num) u))
  have hw (p : (Fin d → ℕ) × (J →₀ ℕ)) :
      finiteModeDiagonalWeight (fun _ : Fin d => (1:ℝ)) p =
        -((d:ℝ)/2) + ((p.2.sum (fun _ n => n):ℕ):ℝ) := by
    simp [finiteModeDiagonalWeight]
    ring
  have he : finiteModeDiagonalEnergy b (fun _ => 1) u + (d:ℝ)/2 *
      ‖numberDomainEmbedding (1/2) (by norm_num) u‖^2 = finiteModeComplementNumberEnergy b u := by
    simp [finiteModeDiagonalEnergy,finiteModeComplementNumberEnergy,Finset.sum_neg_distrib]
    ring
  rw [← he]
  convert hD.add (hM.mul_left ((d:ℝ)/2)) using 1
  funext p
  rw [hw]
  ring

/-- Each fiber in the exact complementary number identity is the original
number-half norm of the actual complementary Fock coefficient. -/
theorem finiteModeNumberGraphCoefficient_number_hasSum
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (p : Fin d → ℕ) (u : PhononNumberFormGraph) :
    HasSum (fun q : J →₀ ℕ => ((q.sum (fun _ n => n):ℕ):ℝ) *
      ‖finiteModeCoordinateUnitary b (numberDomainEmbedding (1/2) (by norm_num) u) (p,q)‖^2)
      (‖numberHalfMap (finiteModeNumberGraphCoefficient b p u)‖^2) := by
  let v := finiteModeFockFactorization b (numberDomainEmbedding (1/2) (by norm_num) u) p
  have hv : v.val ∈ (numberPower Sector (1/2)).domain :=
    finiteModeFockFactorization_numberHalf_domain b _ (numberHalfWeightedInput u).property p
  have hi : numberHalfWeightedInput (finiteModeNumberGraphCoefficient b p u) = ⟨v.val,hv⟩ := by
    apply Subtype.ext
    exact finiteModeNumberGraphCoefficient_embedding b p u
  have hn := complementNumberHalf_hasSum b v hv
  change HasSum _ (‖numberPower Sector (1/2)
    (numberHalfWeightedInput (finiteModeNumberGraphCoefficient b p u))‖^2)
  rw [hi]
  convert hn using 1
  funext q
  rw [finiteModeCoordinateUnitary_apply,finiteModeFockFactorization_coefficient]

/-- Sum over all selected occupations: exact physical complementary number. -/
theorem finiteModeComplementNumberEnergy_coefficient_hasSum
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (u : PhononNumberFormGraph) :
    HasSum (fun p : Fin d → ℕ => ‖numberHalfMap (finiteModeNumberGraphCoefficient b p u)‖^2)
      (finiteModeComplementNumberEnergy b u) :=
  (finiteModeComplementNumberEnergy_hasSum b u).prod_fiberwise
    (fun p => finiteModeNumberGraphCoefficient_number_hasSum b p u)

/-- On the actual hard cutoff the complementary-number resolution is finite. -/
theorem finiteModeComplementNumberEnergy_eq_finite
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (N : ℕ) (u : PhononNumberFormGraph)
    (hu : cutoff Sector N (numberDomainEmbedding (1/2) (by norm_num) u) =
      numberDomainEmbedding (1/2) (by norm_num) u) :
    finiteModeComplementNumberEnergy b u =
      ∑ p ∈ finiteModeHardOccupations d N, ‖numberHalfMap (finiteModeNumberGraphCoefficient b p u)‖^2 := by
  rw [← (finiteModeComplementNumberEnergy_coefficient_hasSum b u).tsum_eq]
  apply tsum_eq_sum
  intro p hp
  have hv := finiteModeFockFactorization_eq_zero_of_cutoff b N _ hu p hp
  have he (q : J →₀ ℕ) : finiteModeCoordinateUnitary b
      (numberDomainEmbedding (1/2) (by norm_num) u) (p,q) = 0 := by
    rw [finiteModeCoordinateUnitary_apply,finiteModeFockFactorization_coefficient,hv]
    simp
  have hz : HasSum (fun _ : J →₀ ℕ => (0:ℝ))
      (‖numberHalfMap (finiteModeNumberGraphCoefficient b p u)‖^2) := by
    simpa only [he,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using
      finiteModeNumberGraphCoefficient_number_hasSum b p u
  exact hz.unique hasSum_zero

theorem finiteModeComplementNumberEnergy_nonneg
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (u : PhononNumberFormGraph) :
    0 ≤ finiteModeComplementNumberEnergy b u := by
  rw [← (finiteModeComplementNumberEnergy_coefficient_hasSum b u).tsum_eq]
  exact tsum_nonneg (fun _ => sq_nonneg _)

theorem finiteModeComplementNumberEnergy_le
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (u : PhononNumberFormGraph) :
    finiteModeComplementNumberEnergy b u ≤ ‖numberHalfMap u‖^2 := by
  unfold finiteModeComplementNumberEnergy
  exact sub_le_self _ (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

/-- The retained modal number series is obtained by subtracting the proved
complementary number from the original total occupation number. -/
theorem finiteModeSelectedNumberEnergy_hasSum
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (u : PhononNumberFormGraph) :
    HasSum (fun p : (Fin d → ℕ) × (J →₀ ℕ) => ((∑ j, p.1 j : ℕ):ℝ) *
      ‖finiteModeCoordinateUnitary b (numberDomainEmbedding (1/2) (by norm_num) u) p‖^2)
      (∑ j : Fin d, ‖ordinaryAnnihilationHalfMap (b (Sum.inl j)) u‖^2) := by
  have hN := finiteModeCoordinateUnitary_number_hasSum b (numberHalfWeightedInput u)
  change HasSum (fun p : (Fin d → ℕ) × (J →₀ ℕ) =>
      ((StrongCoupling.Oscillator.finiteModeNumber (fun q : J →₀ ℕ => q.sum (fun _ n => n)) p):ℝ) *
        ‖finiteModeCoordinateUnitary b (numberDomainEmbedding (1/2) (by norm_num) u) p‖^2)
      (‖numberHalfMap u‖^2) at hN
  have hQ := finiteModeComplementNumberEnergy_hasSum b u
  have he : ‖numberHalfMap u‖^2-finiteModeComplementNumberEnergy b u =
      ∑ j : Fin d, ‖ordinaryAnnihilationHalfMap (b (Sum.inl j)) u‖^2 := by
    unfold finiteModeComplementNumberEnergy
    ring
  rw [← he]
  convert hN.sub hQ using 1
  funext p
  unfold StrongCoupling.Oscillator.finiteModeNumber
  push_cast
  ring

theorem finiteModeSelectedNumberEnergy_coefficient_hasSum
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (u : PhononNumberFormGraph) :
    HasSum (fun p : Fin d → ℕ => ((∑ j, p j : ℕ):ℝ) *
      ‖finiteModeFockFactorization b (numberDomainEmbedding (1/2) (by norm_num) u) p‖^2)
      (∑ j : Fin d, ‖ordinaryAnnihilationHalfMap (b (Sum.inl j)) u‖^2) := by
  apply (finiteModeSelectedNumberEnergy_hasSum b u).prod_fiberwise
  intro p
  have h0 := lp.hasSum_norm (show 0 < (2:ℝ≥0∞).toReal by norm_num)
    (complementOccupationCoordinates b
      (finiteModeFockFactorization b (numberDomainEmbedding (1/2) (by norm_num) u) p))
  simp only [ENNReal.toReal_ofNat,Real.rpow_two,LinearIsometryEquiv.norm_map] at h0
  convert h0.mul_left (((∑ j, p j : ℕ):ℝ)) using 1
  funext q
  rw [finiteModeCoordinateUnitary_apply,finiteModeFockFactorization_coefficient]

/-- Literal finite selected-number identity on the actual hard cutoff. -/
theorem finiteModeSelectedNumberEnergy_eq_finite
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (N : ℕ) (u : PhononNumberFormGraph)
    (hu : cutoff Sector N (numberDomainEmbedding (1/2) (by norm_num) u) =
      numberDomainEmbedding (1/2) (by norm_num) u) :
    (∑ j : Fin d, ‖ordinaryAnnihilationHalfMap (b (Sum.inl j)) u‖^2) =
      ∑ p ∈ finiteModeHardOccupations d N, ((∑ j, p j : ℕ):ℝ) *
        ‖finiteModeFockFactorization b (numberDomainEmbedding (1/2) (by norm_num) u) p‖^2 := by
  rw [← (finiteModeSelectedNumberEnergy_coefficient_hasSum b u).tsum_eq]
  apply tsum_eq_sum
  intro p hp
  rw [finiteModeFockFactorization_eq_zero_of_cutoff b N _ hu p hp,norm_zero,
    zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]

end Spatial.Bosons

end
end
