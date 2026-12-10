import StrongCoupling.Spatial.Fock.Adjoints
import StrongCoupling.Spatial.Fock.NumberCore
import StrongCoupling.Spatial.Occupation.OccupationBasis

/-!
# Occupation Actions
-/

section

/-! The exact unscaled N^(1/2) graph and its occupation core. All graph
carriers and scalar operators are the existing NumberCore constructions. -/
noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace BigOperators ENNReal
namespace Spatial.Bosons
variable {J : Type*}

abbrev PhononNumberFormGraph := NumberWeightedDomain Sector (1/2) (by norm_num)

def phononNumberFormGraphCoordinates : PhononNumberFormGraph ≃ₗᵢ[ℂ] BosonicFockSpace :=
  (numberReciprocalIsometry Sector (1/2) (by norm_num)).symm

lemma phononNumberHalf_domain_iff (u : BosonicFockSpace) :
    u ∈ (numberPower Sector (1/2)).domain ↔ Summable (fun n : ℕ => (n : ℝ)*‖u n‖^2) := by
  simpa only [show (2 : ℝ)*(1/2) = 1 by norm_num,Real.rpow_one] using
    numberPower_domain Sector (1/2) (by norm_num) u

lemma phononNumberFormGraph_domain :
    (numberWeightedGraph Sector (1/2) (by norm_num)).domain = (numberPower Sector (1/2)).domain :=
  (numberPower_domain_eq Sector (1/2) (by norm_num)).symm

lemma phononNumberFormGraph_norm_sq (u : PhononNumberFormGraph) :
    ‖u‖^2 = ∑' n : ℕ, ((n : ℝ)+1)*
      ‖(show BosonicFockSpace from (show (numberWeightedGraph Sector (1/2) (by norm_num)).domain from u)) n‖^2 := by
  simpa only [show (2 : ℝ)*(1/2) = 1 by norm_num,Real.rpow_one] using
    numberWeighted_norm_sq Sector (1/2) (by norm_num) u

lemma phononNumberFormGraph_inner (u v : PhononNumberFormGraph) :
    ⟪u,v⟫_ℂ = ∑' n : ℕ, (((n : ℝ)+1 : ℝ) : ℂ)*
      ⟪(show BosonicFockSpace from (show (numberWeightedGraph Sector (1/2) (by norm_num)).domain from u)) n,
        (show BosonicFockSpace from (show (numberWeightedGraph Sector (1/2) (by norm_num)).domain from v)) n⟫_ℂ := by
  simpa only [show (2 : ℝ)*(1/2) = 1 by norm_num,Real.rpow_one] using
    numberWeighted_inner Sector (1/2) (by norm_num) u v

/-- Original occupation vectors, lifted to the existing complete number graph. -/
def occupationNumberGraphVector (b : HilbertBasis J ℂ OneBoson) (m : J →₀ ℕ) : PhononNumberFormGraph :=
  show (numberWeightedGraph Sector (1/2) (by norm_num)).domain from
    ⟨occupationFockVector b m,by
      change lp.single 2 (m.sum (fun _ k => k)) (occupationSectorVector b _ ⟨m,rfl⟩) ∈
        (scalarDiagonal Sector (fun n => ((n : ℝ)+1)^(1/2 : ℝ))).domain
      exact scalarDiagonal_single_mem Sector _ _ _⟩

def occupationNumberGraphWeight (m : J →₀ ℕ) : ℝ :=
  ((m.sum (fun _ k => k) : ℕ) + 1 : ℝ)^(1/2 : ℝ)

lemma occupationNumberGraphVector_coordinates (b : HilbertBasis J ℂ OneBoson) (m : J →₀ ℕ) :
    phononNumberFormGraphCoordinates (occupationNumberGraphVector b m) =
      (occupationNumberGraphWeight m : ℂ) • occupationFockVector b m := by
  change scalarDiagonal Sector (fun n => ((n : ℝ)+1)^(1/2 : ℝ))
    ⟨lp.single 2 (m.sum (fun _ k => k)) (occupationSectorVector b _ ⟨m,rfl⟩),_⟩ = _
  rw [scalarDiagonal_single_apply,lp.single_smul]
  rfl

private lemma occupationNumberWeight_ne_zero (m : J →₀ ℕ) :
    (occupationNumberGraphWeight m : ℂ) ≠ 0 := by
  have hp : 0 < occupationNumberGraphWeight m := by
    unfold occupationNumberGraphWeight
    positivity
  exact_mod_cast ne_of_gt hp

/-- The finite span of the actual occupation vectors is a number-graph core. -/
theorem occupationNumberGraph_hasSum (b : HilbertBasis J ℂ OneBoson) (u : PhononNumberFormGraph) :
    HasSum (fun m : J →₀ ℕ =>
      ((occupationFockHilbertBasis b).repr (phononNumberFormGraphCoordinates u) m /
        (occupationNumberGraphWeight m : ℂ)) • occupationNumberGraphVector b m) u := by
  have h := ((occupationFockHilbertBasis b).hasSum_repr (phononNumberFormGraphCoordinates u)).mapL
    phononNumberFormGraphCoordinates.symm.toLinearIsometry.toContinuousLinearMap
  change HasSum (fun m => phononNumberFormGraphCoordinates.symm
    ((occupationFockHilbertBasis b).repr (phononNumberFormGraphCoordinates u) m • occupationFockHilbertBasis b m))
    (phononNumberFormGraphCoordinates.symm (phononNumberFormGraphCoordinates u)) at h
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  have ht (m : J →₀ ℕ) :
      phononNumberFormGraphCoordinates.symm
        ((occupationFockHilbertBasis b).repr (phononNumberFormGraphCoordinates u) m • occupationFockHilbertBasis b m) =
      ((occupationFockHilbertBasis b).repr (phononNumberFormGraphCoordinates u) m /
        (occupationNumberGraphWeight m : ℂ)) • occupationNumberGraphVector b m := by
    apply phononNumberFormGraphCoordinates.injective
    rw [LinearIsometryEquiv.apply_symm_apply,map_smul,occupationNumberGraphVector_coordinates,
      smul_smul,div_mul_cancel₀ _ (occupationNumberWeight_ne_zero m),occupationFockHilbertBasis_apply]
  simp_rw [ht] at h
  exact h

/-- The actual unscaled square-root number operator has the claimed
occupation coordinates throughout its maximal domain. -/
theorem numberHalf_occupation_coordinate (b : HilbertBasis J ℂ OneBoson)
    (u : (numberPower Sector (1/2)).domain) (m : J →₀ ℕ) :
    (occupationFockHilbertBasis b).repr (numberPower Sector (1/2) u) m =
      (((m.sum (fun _ k => k) : ℕ) : ℝ)^(1/2 : ℝ) : ℝ) *
        (occupationFockHilbertBasis b).repr u.val m := by
  rw [(occupationFockHilbertBasis b).repr_apply_apply,
    (occupationFockHilbertBasis b).repr_apply_apply,occupationFockHilbertBasis_apply]
  change ⟪lp.single 2 (m.sum (fun _ k => k)) (occupationSectorVector b _ ⟨m,rfl⟩),numberPower Sector (1/2) u⟫_ℂ =
    _ * ⟪lp.single 2 (m.sum (fun _ k => k)) (occupationSectorVector b _ ⟨m,rfl⟩),u.val⟫_ℂ
  rw [lp.inner_single_left,lp.inner_single_left,numberPower_apply Sector (1/2) (by norm_num),inner_smul_right]

theorem occupationNumberGraph_span_dense (b : HilbertBasis J ℂ OneBoson) :
    Dense (Submodule.span ℂ (Set.range (occupationNumberGraphVector b)) : Set PhononNumberFormGraph) := by
  intro u
  apply mem_closure_of_tendsto (occupationNumberGraph_hasSum b u)
  apply Filter.Eventually.of_forall
  intro s
  exact Submodule.sum_mem _ (fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self m)))

lemma occupationFockVector_at_sector (b : HilbertBasis J ℂ OneBoson) (r : ℕ)
    (m : OccupationSectorIndex J r) :
    occupationFockVector b m.val = lp.single 2 r (occupationSectorVector b r m) := by
  obtain ⟨m,hm⟩ := m
  subst r
  rfl

lemma occupation_coordinate_sector (b : HilbertBasis J ℂ OneBoson) (r : ℕ)
    (m : OccupationSectorIndex J r) (u : BosonicFockSpace) :
    (occupationFockHilbertBasis b).repr u m.val = ⟪occupationSectorVector b r m,u r⟫_ℂ := by
  rw [(occupationFockHilbertBasis b).repr_apply_apply,occupationFockHilbertBasis_apply,
    occupationFockVector_at_sector b r m,lp.inner_single_left]

private lemma halfNumber_norm_sq (k : ℕ) (z : ℂ) :
    ‖(((k : ℝ)^(1/2 : ℝ) : ℝ) : ℂ)*z‖^2 = (k : ℝ)*‖z‖^2 := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),mul_pow,
    rpow_square _ _ (Nat.cast_nonneg _)]
  norm_num

private lemma occupation_memℓp_two_iff (z : (J →₀ ℕ) → ℂ) :
    Memℓp z 2 ↔ Summable (fun m => ‖z m‖^2) := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
    memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (f := z)

/-- Sector and occupation descriptions agree on the entire square-root number
domain, not just on finite vectors. -/
theorem phononNumberHalf_domain_occupation_iff (b : HilbertBasis J ℂ OneBoson)
    (u : BosonicFockSpace) :
    u ∈ (numberPower Sector (1/2)).domain ↔
      Summable (fun m : J →₀ ℕ => ((m.sum (fun _ k => k) : ℕ) : ℝ)*‖(occupationFockHilbertBasis b).repr u m‖^2) := by
  constructor
  · intro hu
    have hs := (occupation_memℓp_two_iff _).1
      (lp.memℓp ((occupationFockHilbertBasis b).repr (numberPower Sector (1/2) ⟨u,hu⟩)))
    simpa only [numberHalf_occupation_coordinate,halfNumber_norm_sq] using hs
  · intro hu
    let a : lp (fun _ : J →₀ ℕ => ℂ) 2 :=
      ⟨fun m => ((((m.sum (fun _ k => k) : ℕ) : ℝ)^(1/2 : ℝ) : ℝ) : ℂ) *
        (occupationFockHilbertBasis b).repr u m,
        (occupation_memℓp_two_iff _).2 (by simpa only [halfNumber_norm_sq] using hu)⟩
    let v := (occupationFockHilbertBasis b).repr.symm a
    have hv (r : ℕ) : v r = (((r : ℝ)^(1/2 : ℝ) : ℝ) : ℂ) • u r := by
      have hz : v r - (((r : ℝ)^(1/2 : ℝ) : ℝ) : ℂ) • u r = 0 := by
        apply occupationSectorVector_total b r
        intro m
        rw [inner_sub_right,inner_smul_right]
        have he : (occupationFockHilbertBasis b).repr v m.val =
            ((((m.val.sum (fun _ k => k) : ℕ) : ℝ)^(1/2 : ℝ) : ℝ) : ℂ) *
              (occupationFockHilbertBasis b).repr u m.val := by
          change (occupationFockHilbertBasis b).repr ((occupationFockHilbertBasis b).repr.symm a) m.val = _
          rw [LinearIsometryEquiv.apply_symm_apply]
        rw [occupation_coordinate_sector b r m,occupation_coordinate_sector b r m,m.property] at he
        exact sub_eq_zero.2 he
      exact sub_eq_zero.1 hz
    rw [phononNumberHalf_domain_iff]
    have hs := (Spatial.Analysis.memℓp_two_iff_sq _).1 (lp.memℓp v)
    apply hs.congr
    intro r
    rw [hv,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),mul_pow,
      rpow_square _ _ (Nat.cast_nonneg _)]
    norm_num

end Spatial.Bosons

end
end

section

/-! Exact occupation increments and source normalization for the original
creation/annihilation maps. -/
noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace BigOperators Classical
namespace Spatial.Bosons
variable {J : Type*}

lemma labelOccupation_cons {r : ℕ} (s : Fin r → J) (j : J) :
    labelOccupation (Fin.cons j s) = labelOccupation s + Finsupp.single j 1 := by
  simp only [labelOccupation_eq_list_counts,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ]
  change (({j} : Multiset J)+(List.ofFn s : Multiset J)).toFinsupp =
    (List.ofFn s : Multiset J).toFinsupp+Finsupp.single j 1
  rw [Multiset.toFinsupp_add,Multiset.toFinsupp_singleton]
  exact add_comm _ _

def occupationSectorIncrement (r : ℕ) (m : OccupationSectorIndex J r) (j : J) :
    OccupationSectorIndex J (r+1) :=
  ⟨m.val+Finsupp.single j 1,by
    rw [← occupationSectorLabels_spec r m,← labelOccupation_cons]
    exact labelOccupation_particle_number _⟩

lemma occupationFactorialProduct_increment (m : J →₀ ℕ) (j : J) :
    (∏ i ∈ (m+Finsupp.single j 1).support, ((m+Finsupp.single j 1 : J →₀ ℕ) i).factorial) =
      (m j+1) * ∏ i ∈ m.support, (m i).factorial := by
  have hs : (m+Finsupp.single j 1).support = insert j m.support := by
    ext i
    by_cases hij : i = j
    · subst i
      simp [Finsupp.mem_support_iff]
    · simp [Finsupp.mem_support_iff,Finsupp.add_apply,hij]
  have hold : (m j).factorial * (∏ i ∈ m.support.erase j, (m i).factorial) =
      ∏ i ∈ m.support, (m i).factorial := by
    by_cases hj : j ∈ m.support
    · exact Finset.mul_prod_erase m.support (fun i : J => (m i).factorial) hj
    · simp [hj,Finsupp.notMem_support_iff.mp hj]
  have he : (∏ i ∈ (insert j m.support).erase j, ((m+Finsupp.single j 1 : J →₀ ℕ) i).factorial) =
      ∏ i ∈ m.support.erase j, (m i).factorial := by
    rw [Finset.erase_insert_eq_erase]
    apply Finset.prod_congr rfl
    intro i hi
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    simp [Finsupp.add_apply,hij]
  rw [hs,← Finset.mul_prod_erase (insert j m.support)
    (fun i => ((m+Finsupp.single j 1 : J →₀ ℕ) i).factorial) (Finset.mem_insert_self _ _),he]
  simp only [Finsupp.add_apply,Finsupp.single_eq_same,Nat.factorial_succ]
  rw [mul_assoc,hold]

/-- The exact positive scalar identity needed for a*(e_j)|m>. -/
lemma occupationSectorNormalization_increment (r : ℕ) (m : OccupationSectorIndex J r) (j : J) :
    Real.sqrt (r+1 : ℕ) * occupationSectorNormalization r m =
      Real.sqrt (m.val j+1 : ℕ) * occupationSectorNormalization (r+1) (occupationSectorIncrement r m j) := by
  apply (sq_eq_sq₀
    (mul_nonneg (Real.sqrt_nonneg _) (occupationSectorNormalization_pos r m).le)
    (mul_nonneg (Real.sqrt_nonneg _) (occupationSectorNormalization_pos _ _).le)).1
  rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt (Nat.cast_nonneg _),
    occupationSectorNormalization_sq,occupationSectorNormalization_sq]
  change (r+1 : ℕ) * ((r.factorial : ℝ)/((∏ i ∈ m.val.support,(m.val i).factorial : ℕ) : ℝ)) = _
  rw [show (occupationSectorIncrement r m j).val = m.val+Finsupp.single j 1 from rfl,
    occupationFactorialProduct_increment,Nat.factorial_succ]
  norm_num only [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have hp : ((∏ i ∈ m.val.support,(m.val i).factorial : ℕ) : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (occupationFactorialProduct_pos _))
  have hj : ((m.val j : ℝ)+1) ≠ 0 := by positivity
  field_simp

/-- Creation on the original symmetric kernels has precisely sqrt(m_j+1). -/
theorem occupationKernel_creation (b : HilbertBasis J ℂ OneBoson) (r : ℕ)
    (m : OccupationSectorIndex J r) (j : J) :
    (kernelCreation (ordinaryKernel (b j)) r (ordinarySectorKernel r (occupationSectorVector b r m)) : AmbientSector (r+1)) =
      (Real.sqrt (m.val j+1 : ℕ) : ℂ) • occupationKernelVector b (r+1) (occupationSectorIncrement r m j) := by
  rw [kernelCreation_value,ordinaryKernelSymmetrizer,occupationSectorVector_kernel]
  conv_lhs => rw [occupationKernelVector,map_smul,map_smul,
    creationRaw_symmetrizer_absorb,ordinaryKernelCreationRaw,creationPrepend_tensor]
  have hf : Fin.cons (b j) (fun i => b (occupationSectorLabels r m i)) =
      (fun i : Fin (r+1) => b ((Fin.cons j (occupationSectorLabels r m) : Fin (r+1) → J) i)) := by
    funext i
    refine Fin.cases ?_ (fun k => ?_) i <;> rfl
  rw [hf]
  have hs : labelOccupation (Fin.cons j (occupationSectorLabels r m)) =
      labelOccupation (occupationSectorLabels (r+1) (occupationSectorIncrement r m j)) := by
    rw [labelOccupation_cons,occupationSectorLabels_spec,occupationSectorLabels_spec]
    rfl
  rw [symmetrizedTensor_eq_of_labelOccupation_eq b _ _ hs,occupationKernelVector,
    smul_smul,smul_smul]
  congr 1
  have hc := congrArg (fun a : ℝ => (a : ℂ)) (occupationSectorNormalization_increment r m j)
  simpa only [Complex.ofReal_mul] using hc

/-- The same source formula in the original Sector carrier, including n=0. -/
theorem occupationSector_creation (b : HilbertBasis J ℂ OneBoson) (r : ℕ)
    (m : OccupationSectorIndex J r) (j : J) :
    sectorCreation ordinarySectorKernel (ordinaryKernel (b j)) r (occupationSectorVector b r m) =
      (Real.sqrt (m.val j+1 : ℕ) : ℂ) •
        occupationSectorVector b (r+1) (occupationSectorIncrement r m j) := by
  apply (ordinarySectorKernel (r+1)).injective
  rw [map_smul]
  have ht : ordinarySectorKernel (r+1)
      (sectorCreation ordinarySectorKernel (ordinaryKernel (b j)) r (occupationSectorVector b r m)) =
      kernelCreation (ordinaryKernel (b j)) r (ordinarySectorKernel r (occupationSectorVector b r m)) := by
    change (ordinarySectorKernel (r+1)) ((ordinarySectorKernel (r+1)).symm _) = _
    exact (ordinarySectorKernel (r+1)).apply_symm_apply _
  rw [ht]
  apply Subtype.ext
  change (kernelCreation (ordinaryKernel (b j)) r (ordinarySectorKernel r (occupationSectorVector b r m)) : AmbientSector (r+1)) = _
  rw [SetLike.val_smul,occupationSectorVector_kernel]
  exact occupationKernel_creation b r m j

lemma occupationSectorIncrement_injective (r : ℕ) (j : J) :
    Function.Injective (fun m : OccupationSectorIndex J r => occupationSectorIncrement r m j) := by
  intro m p h
  apply Subtype.ext
  exact add_right_cancel (congrArg Subtype.val h)

/-- The adjoint annihilation coefficient on every occupied mode. -/
theorem occupationSector_annihilation_increment (b : HilbertBasis J ℂ OneBoson) (r : ℕ)
    (m : OccupationSectorIndex J r) (j : J) :
    sectorAnnihilation ordinarySectorKernel (ordinaryKernel (b j)) r
      (occupationSectorVector b (r+1) (occupationSectorIncrement r m j)) =
      (Real.sqrt (m.val j+1 : ℕ) : ℂ) • occupationSectorVector b r m := by
  apply sub_eq_zero.1
  apply occupationSectorVector_total b r
  intro q
  rw [inner_sub_right,← sectorCreation_pairing,occupationSector_creation,inner_smul_left,inner_smul_right]
  rw [(orthonormal_iff_ite.mp (occupationSectorVector_orthonormal b (r+1)))
      (occupationSectorIncrement r q j) (occupationSectorIncrement r m j),
    (orthonormal_iff_ite.mp (occupationSectorVector_orthonormal b r)) q m]
  have he : occupationSectorIncrement r q j = occupationSectorIncrement r m j ↔ q = m :=
    (occupationSectorIncrement_injective r j).eq_iff
  by_cases hq : q = m <;> simp [he,hq]

/-- A zero occupation gives exactly zero annihilation. -/
theorem occupationSector_annihilation_unoccupied (b : HilbertBasis J ℂ OneBoson) (r : ℕ)
    (m : OccupationSectorIndex J (r+1)) (j : J) (hj : m.val j = 0) :
    sectorAnnihilation ordinarySectorKernel (ordinaryKernel (b j)) r (occupationSectorVector b (r+1) m) = 0 := by
  apply occupationSectorVector_total b r
  intro q
  rw [← sectorCreation_pairing,occupationSector_creation,inner_smul_left]
  have hne : occupationSectorIncrement r q j ≠ m := by
    intro h
    have hc := congrArg (fun p : OccupationSectorIndex J (r+1) => p.val j) h
    simp only [occupationSectorIncrement,Finsupp.add_apply,Finsupp.single_eq_same] at hc
    rw [hj] at hc
    omega
  rw [(orthonormal_iff_ite.mp (occupationSectorVector_orthonormal b (r+1)))
    (occupationSectorIncrement r q j) m,ite_eq_right hne,mul_zero]

/-- Graph membership includes both domain membership and the exact physical
creation action on the original Fock vector. -/
theorem occupationFock_creation_graph (b : HilbertBasis J ℂ OneBoson) (m : J →₀ ℕ) (j : J) :
    (occupationFockVector b m,
      (Real.sqrt (m j+1 : ℕ) : ℂ) • occupationFockVector b (m+Finsupp.single j 1)) ∈
        (ordinaryCreation (b j)).graph := by
  let r := m.sum (fun _ k => k)
  let p : OccupationSectorIndex J r := ⟨m,rfl⟩
  have h := creation_single_graph (sectorCreation ordinarySectorKernel (ordinaryKernel (b j))) r
    (occupationSectorVector b r p)
  rw [occupationSector_creation,lp.single_smul,
    ← occupationFockVector_at_sector b r p,
    ← occupationFockVector_at_sector b (r+1) (occupationSectorIncrement r p j)] at h
  exact h

/-- The exact occupied-mode annihilation action in the original Fock graph. -/
theorem occupationFock_annihilation_increment_graph (b : HilbertBasis J ℂ OneBoson)
    (m : J →₀ ℕ) (j : J) :
    (occupationFockVector b (m+Finsupp.single j 1),
      (Real.sqrt (m j+1 : ℕ) : ℂ) • occupationFockVector b m) ∈
        (ordinaryAnnihilation (b j)).graph := by
  let r := m.sum (fun _ k => k)
  let p : OccupationSectorIndex J r := ⟨m,rfl⟩
  have h := annihilation_single_graph (sectorAnnihilation ordinarySectorKernel (ordinaryKernel (b j))) r
    (occupationSectorVector b (r+1) (occupationSectorIncrement r p j))
  rw [occupationSector_annihilation_increment,lp.single_smul,
    ← occupationFockVector_at_sector b r p,
    ← occupationFockVector_at_sector b (r+1) (occupationSectorIncrement r p j)] at h
  exact h

/-- The source finite occupation span lies in the actual creation domain. -/
lemma occupationSpan_le_creation_domain (b : HilbertBasis J ℂ OneBoson) (j : J) :
    Submodule.span ℂ (Set.range (occupationFockVector b)) ≤ (ordinaryCreation (b j)).domain := by
  apply Submodule.span_le.2
  rintro _ ⟨m,rfl⟩
  exact (ordinaryCreation (b j)).mem_domain_of_mem_graph (occupationFock_creation_graph b m j)

/-- Zero occupation, including the scalar vacuum, lies in the annihilation
kernel of the original maximal operator. -/
theorem occupationFock_annihilation_unoccupied_graph (b : HilbertBasis J ℂ OneBoson)
    (m : J →₀ ℕ) (j : J) (hj : m j = 0) :
    (occupationFockVector b m,0) ∈ (ordinaryAnnihilation (b j)).graph := by
  by_cases hr : m.sum (fun _ k => k) = 0
  · let p : OccupationSectorIndex J 0 := ⟨m,hr⟩
    have h := annihilation_vacuum_graph (sectorAnnihilation ordinarySectorKernel (ordinaryKernel (b j)))
      (occupationSectorVector b 0 p)
    rw [← occupationFockVector_at_sector b 0 p] at h
    exact h
  · obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero hr
    let p : OccupationSectorIndex J (r+1) := ⟨m,hr⟩
    have h := annihilation_single_graph (sectorAnnihilation ordinarySectorKernel (ordinaryKernel (b j))) r
      (occupationSectorVector b (r+1) p)
    rw [occupationSector_annihilation_unoccupied b r p j hj,lp.single_zero,
      ← occupationFockVector_at_sector b (r+1) p] at h
    exact h

/-- Exact source a(e_j)|m>, with its required zero-occupation convention. -/
theorem occupationFock_annihilation_graph (b : HilbertBasis J ℂ OneBoson)
    (m : J →₀ ℕ) (j : J) :
    (occupationFockVector b m,
      if m j = 0 then 0 else (Real.sqrt (m j : ℝ) : ℂ) • occupationFockVector b (m-Finsupp.single j 1)) ∈
        (ordinaryAnnihilation (b j)).graph := by
  by_cases hj : m j = 0
  · rw [ite_eq_left hj]
    exact occupationFock_annihilation_unoccupied_graph b m j hj
  · rw [ite_eq_right hj]
    have hle : (Finsupp.single j 1 : J →₀ ℕ) ≤ m := by
      change ∀ i, (Finsupp.single j 1 : J →₀ ℕ) i ≤ m i
      intro i
      by_cases hij : i = j
      · subst i
        simpa using Nat.one_le_iff_ne_zero.2 hj
      · simp [hij]
    have hadd : (m-Finsupp.single j 1)+Finsupp.single j 1 = m := tsub_add_cancel_of_le hle
    have h := occupationFock_annihilation_increment_graph b (m-Finsupp.single j 1) j
    have hc := congrArg (fun p : J →₀ ℕ => p j) hadd
    simp only [Finsupp.add_apply,Finsupp.single_eq_same] at hc
    rw [hadd,hc] at h
    exact h

lemma occupationSpan_le_annihilation_domain (b : HilbertBasis J ℂ OneBoson) (j : J) :
    Submodule.span ℂ (Set.range (occupationFockVector b)) ≤ (ordinaryAnnihilation (b j)).domain := by
  apply Submodule.span_le.2
  rintro _ ⟨m,rfl⟩
  exact (ordinaryAnnihilation (b j)).mem_domain_of_mem_graph (occupationFock_annihilation_graph b m j)

/-- The original unscaled number operator acts by the total occupation. -/
theorem occupationFock_number_graph (b : HilbertBasis J ℂ OneBoson) (m : J →₀ ℕ) :
    (occupationFockVector b m,((m.sum (fun _ k => k) : ℕ) : ℂ) • occupationFockVector b m) ∈
      numberOperator.graph := by
  let r := m.sum (fun _ k => k)
  let p : OccupationSectorIndex J r := ⟨m,rfl⟩
  have h := (scalarDiagonal Sector (fun n => (n : ℝ))).mem_graph
    ⟨lp.single 2 r (occupationSectorVector b r p),scalarDiagonal_single_mem Sector _ _ _⟩
  rw [scalarDiagonal_single_apply,lp.single_smul] at h
  change (lp.single 2 r (occupationSectorVector b r p),
    ((r : ℝ) : ℂ) • lp.single 2 r (occupationSectorVector b r p)) ∈
      (scalarDiagonal Sector (fun n => (n : ℝ))).graph at h
  rw [← occupationFockVector_at_sector b r p] at h
  simpa only [numberOperator,numberDiagonal,p,r,Complex.ofReal_natCast] using h

end Spatial.Bosons

end
end
