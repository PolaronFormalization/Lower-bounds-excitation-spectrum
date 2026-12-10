module

public import StrongCoupling.Fock.Occupation.Multiplicity
public import MathPhys.QFT.Fock.SectorRealization

/-!
# The occupation basis of bosonic Fock space

Each finite occupation gives a normalized vector in the sector of its
total particle count. The sector realizations handle the scalar vacuum
and all positive particle numbers uniformly.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped InnerProductSpace BigOperators Classical
namespace Fock
variable {J : Type*}

abbrev OccupationSectorIndex (J : Type*) (r : ℕ) :=
  {m : J →₀ ℕ // m.sum (fun _ k => k) = r}

lemma exists_sector_labels (r : ℕ) (m : OccupationSectorIndex J r) :
    ∃ s : Fin r → J, labelOccupation s = m.val := by
  obtain ⟨m,hm⟩ := m
  subst r
  exact exists_labels_for_occupation m

def occupationSectorLabels (r : ℕ) (m : OccupationSectorIndex J r) : Fin r → J :=
  Classical.choose (exists_sector_labels r m)

lemma occupationSectorLabels_spec (r : ℕ) (m : OccupationSectorIndex J r) :
    labelOccupation (occupationSectorLabels r m) = m.val :=
  Classical.choose_spec (exists_sector_labels r m)

/-- The normalization constant √(r!/∏mⱼ!) for r particles. -/
def occupationSectorNormalization (r : ℕ) (m : OccupationSectorIndex J r) : ℝ :=
  Real.sqrt ((r.factorial : ℝ)/(∏ j ∈ m.val.support, (m.val j).factorial : ℕ))

lemma occupationSectorNormalization_pos (r : ℕ) (m : OccupationSectorIndex J r) :
    0 < occupationSectorNormalization r m := by
  apply Real.sqrt_pos.2
  exact div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
    (Nat.cast_pos.mpr (occupationFactorialProduct_pos _))

lemma occupationSectorNormalization_sq (r : ℕ) (m : OccupationSectorIndex J r) :
    occupationSectorNormalization r m ^ 2 =
      (r.factorial : ℝ)/(∏ j ∈ m.val.support, (m.val j).factorial : ℕ) :=
  Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

def occupationKernelVector (b : HilbertBasis J ℂ OneParticleSpace) (r : ℕ)
    (m : OccupationSectorIndex J r) : AmbientSector r :=
  (occupationSectorNormalization r m : ℂ) •
    symmetrizer r (tensor r (fun i => b (occupationSectorLabels r m i)))

lemma occupationKernelVector_symmetric (b : HilbertBasis J ℂ OneParticleSpace) (r : ℕ)
    (m : OccupationSectorIndex J r) : occupationKernelVector b r m ∈ symmetricSector r :=
  (symmetricSector r).toSubmodule.smul_mem _ (symmetrizer_mem r _)

def occupationSectorVector (b : HilbertBasis J ℂ OneParticleSpace) (r : ℕ)
    (m : OccupationSectorIndex J r) : Sector r :=
  (sectorRealization r).symm
    ⟨occupationKernelVector b r m,occupationKernelVector_symmetric b r m⟩

lemma occupationSectorVector_kernel (b : HilbertBasis J ℂ OneParticleSpace) (r : ℕ)
    (m : OccupationSectorIndex J r) :
    (sectorRealization r (occupationSectorVector b r m) : AmbientSector r) = occupationKernelVector b r m := by
  exact congrArg Subtype.val ((sectorRealization r).apply_symm_apply _)

lemma occupationKernelVector_norm (b : HilbertBasis J ℂ OneParticleSpace) (r : ℕ)
    (m : OccupationSectorIndex J r) : ‖occupationKernelVector b r m‖ = 1 := by
  have hr : (r.factorial : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have hm : ((∏ j ∈ m.val.support, (m.val j).factorial : ℕ) : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (occupationFactorialProduct_pos _))
  have hs : ‖occupationKernelVector b r m‖^2 = 1 := by
    rw [occupationKernelVector,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (occupationSectorNormalization_pos r m),mul_pow,
      occupationSectorNormalization_sq,tensor_symmetrizer_norm_sq,occupationSectorLabels_spec]
    field_simp
  nlinarith [norm_nonneg (occupationKernelVector b r m)]

lemma occupationSectorVector_norm (b : HilbertBasis J ℂ OneParticleSpace) (r : ℕ)
    (m : OccupationSectorIndex J r) : ‖occupationSectorVector b r m‖ = 1 := by
  rw [← (sectorRealization r).norm_map]
  change ‖(sectorRealization r (occupationSectorVector b r m) : AmbientSector r)‖ = 1
  rw [occupationSectorVector_kernel]
  exact occupationKernelVector_norm b r m

lemma symmetrizedTensor_eq_of_labelOccupation_eq (b : HilbertBasis J ℂ OneParticleSpace)
    {r : ℕ} (s t : Fin r → J) (h : labelOccupation s = labelOccupation t) :
    symmetrizer r (tensor r (fun i => b (s i))) =
      symmetrizer r (tensor r (fun i => b (t i))) := by
  obtain ⟨τ,hτ⟩ := exists_permutation_of_labelOccupation_eq s t h
  have ht : (fun i => b (s (τ i))) = (fun i => b (t i)) := by
    funext i
    rw [show s (τ i) = t i from congrFun hτ i]
  have hh := symmetrizer_permutation r τ.symm (tensor r (fun i => b (s i)))
  rw [tensor_permutation] at hh
  simpa only [Equiv.symm_symm,ht] using hh.symm

lemma tensor_symmetrizer_cross_inner_zero (b : HilbertBasis J ℂ OneParticleSpace)
    {r : ℕ} (s t : Fin r → J) (h : labelOccupation s ≠ labelOccupation t) :
    ⟪tensor r (fun i => b (s i)),symmetrizer r (tensor r (fun i => b (t i)))⟫_ℂ = 0 := by
  have hi (τ : Equiv.Perm (Fin r)) :
      ⟪tensor r (fun i => b (s i)),permutation r τ (tensor r (fun i => b (t i)))⟫_ℂ = 0 := by
    rw [tensor_permutation]
    have hne : s ≠ (fun i => t (τ.symm i)) := by
      intro he
      apply h
      rw [he]
      exact labelOccupation_perm t τ.symm
    have hh := (orthonormal_iff_ite.mp (tensor_basis_orthonormal b r)) s (fun i => t (τ.symm i))
    simpa only [ite_eq_right hne] using hh
  rw [symmetrizer_apply,inner_smul_right,inner_sum]
  simp_rw [hi]
  simp

lemma occupationKernelVector_orthogonal (b : HilbertBasis J ℂ OneParticleSpace) (r : ℕ)
    (m p : OccupationSectorIndex J r) (hmp : m ≠ p) :
    ⟪occupationKernelVector b r m,occupationKernelVector b r p⟫_ℂ = 0 := by
  rw [occupationKernelVector,occupationKernelVector,inner_smul_left,inner_smul_right,
    symmetrizer_pairing]
  have hi : symmetrizer r (symmetrizer r (tensor r (fun i => b (occupationSectorLabels r p i)))) =
      symmetrizer r (tensor r (fun i => b (occupationSectorLabels r p i))) :=
    congrArg (fun A : AmbientSector r →L[ℂ] AmbientSector r => A _) (symmetrizer_idempotent r)
  rw [hi,tensor_symmetrizer_cross_inner_zero b]
  · simp
  · rw [occupationSectorLabels_spec,occupationSectorLabels_spec]
    exact fun he => hmp (Subtype.ext he)

lemma occupationSectorVector_orthonormal (b : HilbertBasis J ℂ OneParticleSpace) (r : ℕ) :
    Orthonormal ℂ (occupationSectorVector b r) := by
  refine ⟨occupationSectorVector_norm b r,?_⟩
  intro m p hmp
  rw [← (sectorRealization r).inner_map_map]
  change ⟪(sectorRealization r (occupationSectorVector b r m) : AmbientSector r),
    (sectorRealization r (occupationSectorVector b r p) : AmbientSector r)⟫_ℂ = 0
  rw [occupationSectorVector_kernel,occupationSectorVector_kernel]
  exact occupationKernelVector_orthogonal b r m p hmp

/-- Totality follows by projecting the product basis onto the symmetric sector. -/
theorem occupationSectorVector_total (b : HilbertBasis J ℂ OneParticleSpace) (r : ℕ)
    (x : Sector r) (hx : ∀ m, ⟪occupationSectorVector b r m,x⟫_ℂ = 0) : x = 0 := by
  let y : AmbientSector r := (sectorRealization r x : symmetricSector r)
  have hy : y ∈ symmetricSector r := (sectorRealization r x).property
  have hpair (s : Fin r → J) : ⟪tensor r (fun i => b (s i)),y⟫_ℂ = 0 := by
    let m : OccupationSectorIndex J r := ⟨labelOccupation s,labelOccupation_particle_number s⟩
    have hh := hx m
    rw [← (sectorRealization r).inner_map_map] at hh
    change ⟪(sectorRealization r (occupationSectorVector b r m) : AmbientSector r),y⟫_ℂ = 0 at hh
    rw [occupationSectorVector_kernel,occupationKernelVector,inner_smul_left] at hh
    have hn : (starRingEnd ℂ) (occupationSectorNormalization r m : ℂ) ≠ 0 := by
      apply (map_ne_zero (starRingEnd ℂ)).2
      exact_mod_cast ne_of_gt (occupationSectorNormalization_pos r m)
    have hi := (mul_eq_zero.mp hh).resolve_left hn
    have he := symmetrizedTensor_eq_of_labelOccupation_eq b (occupationSectorLabels r m) s
      (occupationSectorLabels_spec r m)
    rw [he,symmetrizer_pairing,symmetrizer_of_fixed r y hy] at hi
    exact hi
  have hzero : (tensorHilbertBasis b r).repr y = 0 := by
    apply lp.ext
    funext s
    rw [(tensorHilbertBasis b r).repr_apply_apply,tensorHilbertBasis_apply]
    exact hpair s
  have hz : y = 0 := by
    have hh := congrArg (tensorHilbertBasis b r).repr.symm hzero
    simpa only [LinearIsometryEquiv.symm_apply_apply,map_zero] using hh
  apply (sectorRealization r).injective
  apply Subtype.ext
  simpa only [y,map_zero,ZeroMemClass.coe_zero] using hz

/-- The occupation basis in each sector, including Sector 0 = ℂ. -/
def occupationSectorHilbertBasis (b : HilbertBasis J ℂ OneParticleSpace) (r : ℕ) :
    HilbertBasis (OccupationSectorIndex J r) ℂ (Sector r) :=
  HilbertBasis.mkOfOrthogonalEqBot (occupationSectorVector_orthonormal b r) (by
    apply le_antisymm ?_ bot_le
    intro x hx
    change x = 0
    apply occupationSectorVector_total b r x
    intro m
    exact (Submodule.mem_orthogonal _ _).1 hx _ (Submodule.subset_span (Set.mem_range_self m)))

lemma occupationSectorHilbertBasis_apply (b : HilbertBasis J ℂ OneParticleSpace) (r : ℕ)
    (m : OccupationSectorIndex J r) :
    occupationSectorHilbertBasis b r m = occupationSectorVector b r m :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) m

/-- Splitting an occupation by its total particle number changes only its index. -/
def occupationSectorIndexEquiv : (Σ r : ℕ, OccupationSectorIndex J r) ≃ (J →₀ ℕ) where
  toFun p := p.2.val
  invFun m := ⟨m.sum (fun _ k => k),⟨m,rfl⟩⟩
  left_inv p := by
    obtain ⟨r,m,hm⟩ := p
    subst r
    rfl
  right_inv _ := rfl

def occupationFockSigmaVector (b : HilbertBasis J ℂ OneParticleSpace)
    (p : Σ r : ℕ, OccupationSectorIndex J r) : Space :=
  lp.single 2 p.1 (occupationSectorVector b p.1 p.2)

private lemma occupationFockSigmaVector_orthonormal (b : HilbertBasis J ℂ OneParticleSpace) :
    Orthonormal ℂ (occupationFockSigmaVector b) := by
  refine ⟨?_,?_⟩
  · intro p
    rw [occupationFockSigmaVector,lp.norm_single (by norm_num)]
    exact occupationSectorVector_norm b p.1 p.2
  · intro p q hpq
    obtain ⟨r,m⟩ := p
    obtain ⟨s,p⟩ := q
    by_cases hrs : r = s
    · subst s
      have hmp : m ≠ p := by
        intro h
        subst p
        exact hpq rfl
      rw [occupationFockSigmaVector,occupationFockSigmaVector,lp.inner_single_left,lp.single_apply_self]
      exact (occupationSectorVector_orthonormal b r).2 hmp
    · rw [occupationFockSigmaVector,occupationFockSigmaVector,lp.inner_single_left,
        lp.single_apply_ne _ _ _ hrs,inner_zero_right]

private theorem occupationFockSigmaVector_total (b : HilbertBasis J ℂ OneParticleSpace)
    (x : Space) (hx : ∀ p, ⟪occupationFockSigmaVector b p,x⟫_ℂ = 0) : x = 0 := by
  apply lp.ext
  funext r
  change x r = 0
  apply occupationSectorVector_total b r
  intro m
  have hh := hx ⟨r,m⟩
  rw [occupationFockSigmaVector,lp.inner_single_left] at hh
  exact hh

/-- The vector indexed by a finitely supported occupation. -/
def occupationFockVector (b : HilbertBasis J ℂ OneParticleSpace) (m : J →₀ ℕ) : Space :=
  occupationFockSigmaVector b (occupationSectorIndexEquiv.symm m)

lemma occupationFockVector_orthonormal (b : HilbertBasis J ℂ OneParticleSpace) :
    Orthonormal ℂ (occupationFockVector b) :=
  (occupationFockSigmaVector_orthonormal b).comp occupationSectorIndexEquiv.symm occupationSectorIndexEquiv.symm.injective

lemma occupationFockVector_total (b : HilbertBasis J ℂ OneParticleSpace) (x : Space)
    (hx : ∀ m, ⟪occupationFockVector b m,x⟫_ℂ = 0) : x = 0 := by
  apply occupationFockSigmaVector_total b x
  intro p
  have hh := hx (occupationSectorIndexEquiv p)
  simpa only [occupationFockVector,Equiv.symm_apply_apply] using hh

/-- The occupation basis of Fock space. -/
def occupationFockHilbertBasis (b : HilbertBasis J ℂ OneParticleSpace) :
    HilbertBasis (J →₀ ℕ) ℂ Space :=
  HilbertBasis.mkOfOrthogonalEqBot (occupationFockVector_orthonormal b) (by
    apply le_antisymm ?_ bot_le
    intro x hx
    change x = 0
    apply occupationFockVector_total b x
    intro m
    exact (Submodule.mem_orthogonal _ _).1 hx _ (Submodule.subset_span (Set.mem_range_self m)))

lemma occupationFockHilbertBasis_apply (b : HilbertBasis J ℂ OneParticleSpace) (m : J →₀ ℕ) :
    occupationFockHilbertBasis b m = occupationFockVector b m :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) m

end Fock

end
