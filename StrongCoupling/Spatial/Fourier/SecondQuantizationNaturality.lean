import StrongCoupling.Spatial.Fock.FieldSelfAdjointness
import StrongCoupling.Spatial.Occupation.FiniteModeCoordinates
import StrongCoupling.Spatial.Occupation.OccupationActions

/-!
# Second Quantization Naturality
-/

section

/-! Occupation construction of induced unitaries on the original Fock space.
The exact number graph covariance is needed for physical Fourier transforms,
translations and the dilation normalization. -/
noncomputable section
open scoped InnerProductSpace Classical
namespace Spatial.Bosons
variable {J : Type*}

/-- Image of the original mode basis under a one-particle unitary. -/
def unitaryImageBasis (b : HilbertBasis J ℂ OneBoson) (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) :
    HilbertBasis J ℂ OneBoson := HilbertBasis.ofRepr (U.symm.trans b.repr)

@[simp] theorem unitaryImageBasis_apply (b : HilbertBasis J ℂ OneBoson)
    (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (j : J) : unitaryImageBasis b U j = U (b j) := rfl

/-- The induced Fock unitary, constructed from the original normalized
occupation bases. Its domain and codomain are the existing BosonicFockSpace. -/
def secondQuantization (b : HilbertBasis J ℂ OneBoson) (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) :
    BosonicFockSpace ≃ₗᵢ[ℂ] BosonicFockSpace :=
  (occupationFockHilbertBasis b).repr.trans (occupationFockHilbertBasis (unitaryImageBasis b U)).repr.symm

/-- The occupation labels and their particle counts are unchanged. -/
theorem secondQuantization_coordinates (b : HilbertBasis J ℂ OneBoson)
    (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (u : BosonicFockSpace) :
    (occupationFockHilbertBasis (unitaryImageBasis b U)).repr (secondQuantization b U u) =
      (occupationFockHilbertBasis b).repr u :=
  (occupationFockHilbertBasis (unitaryImageBasis b U)).repr.apply_symm_apply _

@[simp] theorem secondQuantization_occupation (b : HilbertBasis J ℂ OneBoson)
    (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (m : J →₀ ℕ) :
    secondQuantization b U (occupationFockVector b m) = occupationFockVector (unitaryImageBasis b U) m := by
  apply (occupationFockHilbertBasis (unitaryImageBasis b U)).repr.injective
  rw [secondQuantization_coordinates, ← occupationFockHilbertBasis_apply,
    ← occupationFockHilbertBasis_apply, HilbertBasis.repr_self, HilbertBasis.repr_self]

/-- Exact maximal number-form domain covariance, not just a finite-vector assertion. -/
theorem secondQuantization_number_domain (b : HilbertBasis J ℂ OneBoson)
    (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (u : BosonicFockSpace) :
    secondQuantization b U u ∈ (numberPower Sector (1/2)).domain ↔
      u ∈ (numberPower Sector (1/2)).domain := by
  rw [phononNumberHalf_domain_occupation_iff (unitaryImageBasis b U),
    phononNumberHalf_domain_occupation_iff b, secondQuantization_coordinates]

/-- The original number-domain input after application of the induced unitary. -/
def secondQuantizationNumberInput (b : HilbertBasis J ℂ OneBoson)
    (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (u : (numberPower Sector (1/2)).domain) :
    (numberPower Sector (1/2)).domain :=
  ⟨secondQuantization b U u.val, (secondQuantization_number_domain b U u.val).mpr u.property⟩

@[simp] theorem secondQuantizationNumberInput_val (b : HilbertBasis J ℂ OneBoson)
    (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (u : (numberPower Sector (1/2)).domain) :
    (secondQuantizationNumberInput b U u).val = secondQuantization b U u.val := rfl

/-- Exact intertwining of the unscaled N^(1/2) on its whole original domain. -/
theorem secondQuantization_numberHalf (b : HilbertBasis J ℂ OneBoson)
    (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (u : (numberPower Sector (1/2)).domain) :
    numberPower Sector (1/2) (secondQuantizationNumberInput b U u) =
      secondQuantization b U (numberPower Sector (1/2) u) := by
  apply (occupationFockHilbertBasis (unitaryImageBasis b U)).repr.injective
  rw [secondQuantization_coordinates]
  apply lp.ext
  funext m
  rw [numberHalf_occupation_coordinate, numberHalf_occupation_coordinate,
    secondQuantizationNumberInput_val, secondQuantization_coordinates]

/-- The number energy is preserved with the original ambient Fock norm. -/
theorem secondQuantization_numberHalf_norm (b : HilbertBasis J ℂ OneBoson)
    (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (u : (numberPower Sector (1/2)).domain) :
    ‖numberPower Sector (1/2) (secondQuantizationNumberInput b U u)‖ =
      ‖numberPower Sector (1/2) u‖ := by
  rw [secondQuantization_numberHalf, LinearIsometryEquiv.norm_map]

/-- The induced unitary on the original complete number graph. The construction
uses the existing reciprocal-number isometry, with no new graph completion. -/
def secondQuantizationNumberGraph (b : HilbertBasis J ℂ OneBoson)
    (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) : PhononNumberFormGraph ≃ₗᵢ[ℂ] PhononNumberFormGraph :=
  (phononNumberFormGraphCoordinates.trans (secondQuantization b U)).trans
    phononNumberFormGraphCoordinates.symm

theorem secondQuantizationNumberGraph_coordinates (b : HilbertBasis J ℂ OneBoson)
    (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (u : PhononNumberFormGraph) :
    phononNumberFormGraphCoordinates (secondQuantizationNumberGraph b U u) =
      secondQuantization b U (phononNumberFormGraphCoordinates u) :=
  phononNumberFormGraphCoordinates.apply_symm_apply _

theorem secondQuantizationNumberGraph_occupation (b : HilbertBasis J ℂ OneBoson)
    (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (m : J →₀ ℕ) :
    secondQuantizationNumberGraph b U (occupationNumberGraphVector b m) =
      occupationNumberGraphVector (unitaryImageBasis b U) m := by
  apply phononNumberFormGraphCoordinates.injective
  rw [secondQuantizationNumberGraph_coordinates, occupationNumberGraphVector_coordinates,
    occupationNumberGraphVector_coordinates, map_smul, secondQuantization_occupation]

/-- The complete graph unitary acts on precisely the same physical Fock vector. -/
theorem secondQuantizationNumberGraph_embedding (b : HilbertBasis J ℂ OneBoson)
    (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (u : PhononNumberFormGraph) :
    numberDomainEmbedding (1/2) (by norm_num) (secondQuantizationNumberGraph b U u) =
      secondQuantization b U (numberDomainEmbedding (1/2) (by norm_num) u) := by
  let I := numberDomainEmbedding (1/2) (by norm_num)
  have hemb (c : HilbertBasis J ℂ OneBoson) (m : J →₀ ℕ) :
      I (occupationNumberGraphVector c m) = occupationFockVector c m := by
    rw [numberDomainEmbedding_apply]
    rfl
  have heq : I.comp (secondQuantizationNumberGraph b U).toContinuousLinearEquiv.toContinuousLinearMap =
      (secondQuantization b U).toContinuousLinearEquiv.toContinuousLinearMap.comp I := by
    apply ContinuousLinearMap.ext_on (occupationNumberGraph_span_dense b)
    rintro v ⟨m,rfl⟩
    change I (secondQuantizationNumberGraph b U (occupationNumberGraphVector b m)) =
      secondQuantization b U (I (occupationNumberGraphVector b m))
    rw [secondQuantizationNumberGraph_occupation, hemb, hemb, secondQuantization_occupation]
  exact congrArg (fun T : PhononNumberFormGraph →L[ℂ] BosonicFockSpace => T u) heq

/-- Covariance of the original creator in every basis mode, on the full
original number-form domain, follows from its accepted matrix coefficients. -/
theorem secondQuantization_creation_mode (b : HilbertBasis J ℂ OneBoson)
    (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (j : J) (u : (numberPower Sector (1/2)).domain) :
    secondQuantization b U (ordinaryCreation (b j) (ordinaryCreationRootInput (b j) u)) =
      ordinaryCreation (U (b j)) (ordinaryCreationRootInput (U (b j)) (secondQuantizationNumberInput b U u)) := by
  apply (occupationFockHilbertBasis (unitaryImageBasis b U)).repr.injective
  rw [secondQuantization_coordinates, ← unitaryImageBasis_apply b U j]
  apply lp.ext
  funext m
  rw [occupation_creation_number_coefficient, occupation_creation_number_coefficient,
    secondQuantizationNumberInput_val, secondQuantization_coordinates]

/-- Exact annihilator covariance in a basis mode, on the full number domain. -/
theorem secondQuantization_annihilation_mode (b : HilbertBasis J ℂ OneBoson)
    (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (j : J) (u : (numberPower Sector (1/2)).domain) :
    secondQuantization b U (ordinaryAnnihilation (b j) (ordinaryAnnihilationRootInput (b j) u)) =
      ordinaryAnnihilation (U (b j)) (ordinaryAnnihilationRootInput (U (b j)) (secondQuantizationNumberInput b U u)) := by
  apply (occupationFockHilbertBasis (unitaryImageBasis b U)).repr.injective
  rw [secondQuantization_coordinates, ← unitaryImageBasis_apply b U j]
  apply lp.ext
  funext m
  rw [occupation_annihilation_number_coefficient, occupation_annihilation_number_coefficient,
    secondQuantizationNumberInput_val, secondQuantization_coordinates]

/-- Field covariance uses exactly a+a† and the original conventions, without
a finite-vector restriction. -/
theorem secondQuantization_field_mode (b : HilbertBasis J ℂ OneBoson)
    (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (j : J) (u : (numberPower Sector (1/2)).domain) :
    secondQuantization b U (ordinaryField (b j) u) =
      ordinaryField (U (b j)) (secondQuantizationNumberInput b U u) := by
  change secondQuantization b U
    (ordinaryAnnihilation (b j) (ordinaryAnnihilationRootInput (b j) u) +
      ordinaryCreation (b j) (ordinaryCreationRootInput (b j) u)) =
    ordinaryAnnihilation (U (b j)) (ordinaryAnnihilationRootInput (U (b j)) (secondQuantizationNumberInput b U u)) +
      ordinaryCreation (U (b j)) (ordinaryCreationRootInput (U (b j)) (secondQuantizationNumberInput b U u))
  rw [map_add, secondQuantization_annihilation_mode, secondQuantization_creation_mode]

end Spatial.Bosons

end
end

section

/-! Full field-parameter covariance for the induced Fock unitary. -/
noncomputable section
open scoped InnerProductSpace
namespace Spatial.Bosons
variable {J : Type*}

private def creationHalfInputLinear (f : OneBoson) : PhononNumberFormGraph →ₗ[ℂ] (ordinaryCreation f).domain where
  toFun u := ordinaryCreationRootInput f (numberHalfWeightedInput u)
  map_add' u v := Subtype.ext ((numberDomainEmbedding (1/2) (by norm_num)).map_add u v)
  map_smul' c u := Subtype.ext ((numberDomainEmbedding (1/2) (by norm_num)).map_smul c u)

private def creationHalfLinear (f : OneBoson) : PhononNumberFormGraph →ₗ[ℂ] BosonicFockSpace :=
  (ordinaryCreation f).toFun.comp (creationHalfInputLinear f)

private theorem creationHalfLinear_norm (f : OneBoson) (u : PhononNumberFormGraph) :
    ‖creationHalfLinear f u‖ ≤ ‖f‖ * ‖u‖ := by
  let v : (shiftedNumberPower Sector (1/2)).domain := u
  have he : ordinaryCreationRootInput f (numberHalfWeightedInput u) =
      (⟨v.val, creation_mem_shiftedRoot ordinarySectorKernel (ordinaryKernel f) v⟩ : (ordinaryCreation f).domain) := by
    apply Subtype.ext
    exact numberDomainEmbedding_apply (1/2) (by norm_num) u
  have hn : ‖shiftedNumberPower Sector (1/2) v‖ = ‖u‖ := by
    rw [Spatial.HilbertSpace.weightedDomain_norm]
    rfl
  have h := creation_root_norm ordinarySectorKernel (ordinaryKernel f) v
  rw [ordinaryKernel_opNorm] at h
  change ‖ordinaryCreation f ⟨v.val, creation_mem_shiftedRoot ordinarySectorKernel (ordinaryKernel f) v⟩‖ ≤ _ at h
  rw [← he, hn] at h
  exact h

/-- The original creator restricted continuously to the original complete number graph. -/
def ordinaryCreationHalfMap (f : OneBoson) : PhononNumberFormGraph →L[ℂ] BosonicFockSpace :=
  (creationHalfLinear f).mkContinuous ‖f‖ (creationHalfLinear_norm f)

@[simp] theorem ordinaryCreationHalfMap_apply (f : OneBoson) (u : PhononNumberFormGraph) :
    ordinaryCreationHalfMap f u = ordinaryCreation f (ordinaryCreationRootInput f (numberHalfWeightedInput u)) := rfl

private theorem creationHalf_coherent (f g : OneBoson) :
    ordinaryCreationHalfMap f (coherentExponentialWeighted (1/2) (by norm_num) g) = coherentCreatorOne g f := by
  change ordinaryCreation f (ordinaryCreationRootInput f (numberHalfWeightedInput
    (coherentExponentialWeighted (1/2) (by norm_num) g))) =
      ordinaryCreation f (ordinaryCreationAllInput f (coherentExponentialAll g))
  congr 1
  apply Subtype.ext
  change numberDomainEmbedding (1/2) (by norm_num) (coherentExponentialWeighted (1/2) (by norm_num) g) = exponentialVector g
  rw [numberDomainEmbedding_apply, coherentExponentialWeighted_ambient]

private theorem creationHalf_add (f g : OneBoson) :
    ordinaryCreationHalfMap (f+g) = ordinaryCreationHalfMap f + ordinaryCreationHalfMap g := by
  apply ContinuousLinearMap.ext_on numberHalfCore_dense
  rintro u ⟨h,rfl⟩
  simp only [add_apply, creationHalf_coherent, coherentCreatorOne_add]

private theorem creationHalf_smul (c : ℂ) (f : OneBoson) :
    ordinaryCreationHalfMap (c • f) = c • ordinaryCreationHalfMap f := by
  apply ContinuousLinearMap.ext_on numberHalfCore_dense
  rintro u ⟨h,rfl⟩
  simp only [smul_apply, creationHalf_coherent, coherentCreatorOne_smul]

private def creationParameterLinear (u : PhononNumberFormGraph) : OneBoson →ₗ[ℂ] BosonicFockSpace where
  toFun f := ordinaryCreationHalfMap f u
  map_add' f g := by rw [creationHalf_add]; rfl
  map_smul' c f := by rw [creationHalf_smul]; rfl

private theorem creationParameterLinear_norm (u : PhononNumberFormGraph) (f : OneBoson) :
    ‖creationParameterLinear u f‖ ≤ ‖u‖ * ‖f‖ := by
  have h := creationHalfLinear_norm f u
  change ‖creationHalfLinear f u‖ ≤ _
  nlinarith

/-- Bounded complex-linear creation in the field parameter, on the whole number graph. -/
def ordinaryCreationParameterMap (u : PhononNumberFormGraph) : OneBoson →L[ℂ] BosonicFockSpace :=
  (creationParameterLinear u).mkContinuous ‖u‖ (creationParameterLinear_norm u)

@[simp] theorem ordinaryCreationParameterMap_apply (u : PhononNumberFormGraph) (f : OneBoson) :
    ordinaryCreationParameterMap u f = ordinaryCreationHalfMap f u := rfl

/-- Full creator covariance, extending the verified mode formula by the
original mode-basis density and bounded complex-linear parameter maps. -/
theorem secondQuantization_creation (b : HilbertBasis J ℂ OneBoson)
    (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (f : OneBoson) (u : PhononNumberFormGraph) :
    secondQuantization b U (ordinaryCreationHalfMap f u) =
      ordinaryCreationHalfMap (U f) (secondQuantizationNumberGraph b U u) := by
  have hi : secondQuantizationNumberInput b U (numberHalfWeightedInput u) =
      numberHalfWeightedInput (secondQuantizationNumberGraph b U u) := by
    apply Subtype.ext
    exact (secondQuantizationNumberGraph_embedding b U u).symm
  have hd : Dense (Submodule.span ℂ (Set.range b) : Set OneBoson) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top]
    exact b.dense_span
  have heq : (secondQuantization b U).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ordinaryCreationParameterMap u) =
      (ordinaryCreationParameterMap (secondQuantizationNumberGraph b U u)).comp U.toContinuousLinearEquiv.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext_on hd
    rintro v ⟨j,rfl⟩
    change secondQuantization b U (ordinaryCreationHalfMap (b j) u) =
      ordinaryCreationHalfMap (U (b j)) (secondQuantizationNumberGraph b U u)
    rw [ordinaryCreationHalfMap_apply, ordinaryCreationHalfMap_apply, ← hi]
    exact secondQuantization_creation_mode b U j (numberHalfWeightedInput u)
  exact congrArg (fun T : OneBoson →L[ℂ] BosonicFockSpace => T f) heq

private theorem occupationGraph_embedding (b : HilbertBasis J ℂ OneBoson) (m : J →₀ ℕ) :
    numberDomainEmbedding (1/2) (by norm_num) (occupationNumberGraphVector b m) = occupationFockVector b m := by
  rw [numberDomainEmbedding_apply]
  rfl

private theorem creationHalf_annihilation_pairing (f : OneBoson) (v u : PhononNumberFormGraph) :
    inner ℂ (ordinaryCreationHalfMap f v) (numberDomainEmbedding (1/2) (by norm_num) u) =
      inner ℂ (numberDomainEmbedding (1/2) (by norm_num) v)
        (ordinaryAnnihilation f (ordinaryAnnihilationRootInput f (numberHalfWeightedInput u))) :=
  creation_annihilation_pairing
    (sectorCreation ordinarySectorKernel (ordinaryKernel f))
    (sectorAnnihilation ordinarySectorKernel (ordinaryKernel f))
    (sectorCreation_pairing ordinarySectorKernel (ordinaryKernel f))
    (ordinaryCreationRootInput f (numberHalfWeightedInput v))
    (ordinaryAnnihilationRootInput f (numberHalfWeightedInput u))

/-- Full annihilator covariance follows from the actual creator pairing and
unitarity, without adding a domain hypothesis or another parameter map. -/
theorem secondQuantization_annihilation (b : HilbertBasis J ℂ OneBoson)
    (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (f : OneBoson) (u : PhononNumberFormGraph) :
    secondQuantization b U (ordinaryAnnihilation f (ordinaryAnnihilationRootInput f (numberHalfWeightedInput u))) =
      ordinaryAnnihilation (U f) (ordinaryAnnihilationRootInput (U f)
        (numberHalfWeightedInput (secondQuantizationNumberGraph b U u))) := by
  apply (occupationFockHilbertBasis (unitaryImageBasis b U)).repr.injective
  apply lp.ext
  funext m
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
    occupationFockHilbertBasis_apply]
  let v := occupationNumberGraphVector b m
  have hv : numberDomainEmbedding (1/2) (by norm_num) v = occupationFockVector b m :=
    occupationGraph_embedding b m
  have hw : secondQuantization b U (numberDomainEmbedding (1/2) (by norm_num) v) =
      occupationFockVector (unitaryImageBasis b U) m := by rw [hv, secondQuantization_occupation]
  rw [← hw]
  calc
    _ = inner ℂ (numberDomainEmbedding (1/2) (by norm_num) v)
        (ordinaryAnnihilation f (ordinaryAnnihilationRootInput f (numberHalfWeightedInput u))) :=
      (secondQuantization b U).inner_map_map _ _
    _ = inner ℂ (ordinaryCreationHalfMap f v) (numberDomainEmbedding (1/2) (by norm_num) u) :=
      (creationHalf_annihilation_pairing f v u).symm
    _ = inner ℂ (secondQuantization b U (ordinaryCreationHalfMap f v))
        (secondQuantization b U (numberDomainEmbedding (1/2) (by norm_num) u)) :=
      ((secondQuantization b U).inner_map_map _ _).symm
    _ = inner ℂ (ordinaryCreationHalfMap (U f) (secondQuantizationNumberGraph b U v))
        (numberDomainEmbedding (1/2) (by norm_num) (secondQuantizationNumberGraph b U u)) := by
      rw [secondQuantization_creation, secondQuantizationNumberGraph_embedding]
    _ = inner ℂ (numberDomainEmbedding (1/2) (by norm_num) (secondQuantizationNumberGraph b U v))
        (ordinaryAnnihilation (U f) (ordinaryAnnihilationRootInput (U f)
          (numberHalfWeightedInput (secondQuantizationNumberGraph b U u)))) :=
      creationHalf_annihilation_pairing (U f) _ _
    _ = _ := by rw [secondQuantizationNumberGraph_embedding]

/-- Full covariance of the actual original field on the entire number graph. -/
theorem secondQuantization_field (b : HilbertBasis J ℂ OneBoson)
    (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (f : OneBoson) (u : PhononNumberFormGraph) :
    secondQuantization b U (ordinaryFieldHalfMap f u) =
      ordinaryFieldHalfMap (U f) (secondQuantizationNumberGraph b U u) := by
  change secondQuantization b U
    (ordinaryAnnihilation f (ordinaryAnnihilationRootInput f (numberHalfWeightedInput u)) + ordinaryCreationHalfMap f u) =
      ordinaryAnnihilation (U f) (ordinaryAnnihilationRootInput (U f)
        (numberHalfWeightedInput (secondQuantizationNumberGraph b U u))) +
      ordinaryCreationHalfMap (U f) (secondQuantizationNumberGraph b U u)
  rw [map_add, secondQuantization_annihilation, secondQuantization_creation]

end Spatial.Bosons

end
end
