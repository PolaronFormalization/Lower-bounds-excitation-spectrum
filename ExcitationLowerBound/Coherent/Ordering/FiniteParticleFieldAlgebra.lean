import ExcitationLowerBound.Coherent.Measure.CoherentBudgetNumberEnergy
import StrongCoupling.Spatial.Fock.CanonicalCommutationRelations
import StrongCoupling.Spatial.Probability.FiniteCutoffCompression

/-!
# Finite Particle Field Algebra
-/

section

/-! Finite-dimensional ordering corrections in the manuscript normalization.
The scalar remainder estimate is recorded here with the exact contraction
multiplicities; it will be used after the finite normal-ordering identity. -/
noncomputable section
open scoped BigOperators
namespace Spatial.Analysis

/-- The exact number of ways to select and pair r creator/annihilator slots. -/
def coherentContractionMultiplicity (k r : ℕ) : ℝ :=
  (k.choose r:ℝ)^2 * (r.factorial:ℝ)

/-- Explicit finite constant in the source O(d alpha^{-2}) ordering error. -/
def coherentOrderingErrorConstant (k : ℕ) (C D : ℝ) : ℝ :=
  ∑ r ∈ Finset.Ico 1 (k+1), coherentContractionMultiplicity k r *
    max 1 (D^(r-1)) * C^(k-r)

theorem coherentContractionMultiplicity_nonneg (k r : ℕ) :
    0 ≤ coherentContractionMultiplicity k r :=
  mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

theorem coherentOrderingErrorConstant_nonneg (k : ℕ) (C D : ℝ) (hC : 0 ≤ C) :
    0 ≤ coherentOrderingErrorConstant k C D := by
  apply Finset.sum_nonneg
  intro r hr
  exact mul_nonneg (mul_nonneg (coherentContractionMultiplicity_nonneg _ _)
    ((by norm_num : (0:ℝ) ≤ 1).trans (le_max_left _ _))) (pow_nonneg hC _)

private theorem ordering_power_le (x D : ℝ) (r : ℕ)
    (hx : 0 ≤ x) (hxD : x ≤ D) (hr : 1 ≤ r) :
    x^r ≤ x*max 1 (D^(r-1)) := by
  have he : r = (r-1)+1 := by omega
  calc
    _ = x*x^(r-1) := by conv_lhs => rw [he,pow_succ]; ring
    _ ≤ x*D^(r-1) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxD _) hx
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hx

/-- The entire nonzero-contraction remainder has the exact source linear
bound in x=d alpha^{-2}; no individual correction is dropped. -/
theorem coherentOrderingCorrectionSum_le (k : ℕ) (C D x : ℝ)
    (hC : 0 ≤ C) (hx : 0 ≤ x) (hxD : x ≤ D) :
    (∑ r ∈ Finset.Ico 1 (k+1), coherentContractionMultiplicity k r * x^r * C^(k-r)) ≤
      coherentOrderingErrorConstant k C D * x := by
  calc
    _ ≤ ∑ r ∈ Finset.Ico 1 (k+1),
        coherentContractionMultiplicity k r * (x*max 1 (D^(r-1))) * C^(k-r) := by
      apply Finset.sum_le_sum
      intro r hr
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (ordering_power_le x D r hx hxD (Finset.mem_Ico.mp hr).1)
          (coherentContractionMultiplicity_nonneg _ _)) (pow_nonneg hC _)
    _ = _ := by
      unfold coherentOrderingErrorConstant
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r hr
      ring

open Spatial.Bosons
open scoped InnerProductSpace
variable {J : Type*} {d : ℕ}

/-- Insert the traced retained-mode tensor in the original configuration L²
space, using the established unnormalized raw creation maps. -/
def retainedTensorInsertion (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (k : ℕ) :
    (r : ℕ) → (Fin r → Fin d) → AmbientSector k →L[ℂ] AmbientSector (k+r)
  | 0, _ => ContinuousLinearMap.id ℂ _
  | r+1, i => (kernelCreationRaw (ordinaryKernel (b (Sum.inl (i 0)))) (k+r)).comp
      (retainedTensorInsertion b k r (fun j => i j.succ))

theorem retainedTensorInsertion_norm_le (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (k r : ℕ) (i : Fin r → Fin d) : ‖retainedTensorInsertion b k r i‖ ≤ 1 := by
  induction r with
  | zero => exact ContinuousLinearMap.norm_id_le
  | succ r ih =>
    have h1 : ‖kernelCreationRaw (ordinaryKernel (b (Sum.inl (i 0)))) (k+r)‖ ≤ 1 := by
      simpa only [ordinaryKernel_opNorm,b.orthonormal.norm_eq_one] using
        kernelCreationRaw_norm (ordinaryKernel (b (Sum.inl (i 0)))) (k+r)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by simpa only [one_mul] using mul_le_mul h1 (ih (fun j => i j.succ)) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1))

/-- Finite retained-mode partial trace, on the original remaining configuration
space. B acts on the full original tensor space; symmetric B is an application. -/
def retainedConfigurationPartialTrace (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (k r : ℕ) (B : AmbientSector (k+r) →L[ℂ] AmbientSector (k+r)) :
    AmbientSector k →L[ℂ] AmbientSector k :=
  ∑ i : Fin r → Fin d, (retainedTensorInsertion b k r i).adjoint.comp
    (B.comp (retainedTensorInsertion b k r i))

/-- The literal quadratic identity defining the finite partial trace. -/
theorem retainedConfigurationPartialTrace_quadratic
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (k r : ℕ)
    (B : AmbientSector (k+r) →L[ℂ] AmbientSector (k+r)) (u : AmbientSector k) :
    ⟪u,retainedConfigurationPartialTrace b k r B u⟫_ℂ =
      ∑ i : Fin r → Fin d, ⟪retainedTensorInsertion b k r i u,B (retainedTensorInsertion b k r i u)⟫_ℂ := by
  simp only [retainedConfigurationPartialTrace,sum_apply,inner_sum,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]

/-- The source d^r operator-norm bound, using exactly d^r basis insertions. -/
theorem retainedConfigurationPartialTrace_norm_le
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (k r : ℕ)
    (B : AmbientSector (k+r) →L[ℂ] AmbientSector (k+r)) :
    ‖retainedConfigurationPartialTrace b k r B‖ ≤ (d:ℝ)^r*‖B‖ := by
  have hterm (i : Fin r → Fin d) :
      ‖(retainedTensorInsertion b k r i).adjoint.comp (B.comp (retainedTensorInsertion b k r i))‖ ≤ ‖B‖ := by
    let R := retainedTensorInsertion b k r i
    have hR : ‖R‖ ≤ 1 := retainedTensorInsertion_norm_le b k r i
    have hadj : ‖R.adjoint‖ ≤ 1 := (ContinuousLinearMap.adjoint.norm_map R).trans_le hR
    calc
      _ ≤ ‖R.adjoint‖*(‖B‖*‖R‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 1*(‖B‖*1) := mul_le_mul hadj
        (mul_le_mul_of_nonneg_left hR (norm_nonneg B)) (mul_nonneg (norm_nonneg B) (norm_nonneg R)) (by norm_num)
      _ = ‖B‖ := by ring
  calc
    _ ≤ ∑ i : Fin r → Fin d,
        ‖(retainedTensorInsertion b k r i).adjoint.comp (B.comp (retainedTensorInsertion b k r i))‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin r → Fin d, ‖B‖ := Finset.sum_le_sum (fun i _ => hterm i)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]

/-- The insertions in the trace are literal products of the selected modes
and the original configuration vector, without a replacement tensor carrier. -/
theorem retainedTensorInsertion_succ_apply
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (k r : ℕ)
    (i : Fin (r+1) → Fin d) (u : AmbientSector k) :
    retainedTensorInsertion b k (r+1) i u =
      prependProduct (k+r) (b (Sum.inl (i 0)))
        (retainedTensorInsertion b k r (fun j => i j.succ) u) :=
  ordinaryKernelCreationRaw _ _ _

/-- No traced slots means the same original operator. -/
theorem retainedConfigurationPartialTrace_zero
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (k : ℕ)
    (B : AmbientSector k →L[ℂ] AmbientSector k) :
    retainedConfigurationPartialTrace b k 0 B = B := by
  have hid : (ContinuousLinearMap.id ℂ (AmbientSector k)).adjoint =
      ContinuousLinearMap.id ℂ (AmbientSector k) := by
    apply ContinuousLinearMap.ext
    intro u
    apply ext_inner_left ℂ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_right]
    rfl
  simp [retainedConfigurationPartialTrace,retainedTensorInsertion,hid]

/-- The finite partial trace preserves the source self-adjointness condition. -/
theorem retainedConfigurationPartialTrace_adjoint
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (k r : ℕ)
    (B : AmbientSector (k+r) →L[ℂ] AmbientSector (k+r)) :
    (retainedConfigurationPartialTrace b k r B).adjoint =
      retainedConfigurationPartialTrace b k r B.adjoint := by
  have hs (f : (Fin r → Fin d) → AmbientSector k →L[ℂ] AmbientSector k) :
      (∑ i, f i).adjoint = ∑ i, (f i).adjoint := map_sum ContinuousLinearMap.adjoint f Finset.univ
  rw [retainedConfigurationPartialTrace,hs,retainedConfigurationPartialTrace]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_assoc]

open MeasureTheory

/-- All finite complex Gaussian matrix elements, with the source pi-volume
normalization; no off-diagonal or mixed-exponent term is discarded. -/
theorem integral_finiteGaussianMonomial {d : ℕ} (r s : Fin d → ℕ) :
    (∫ w : Fin d → ℂ, finiteGaussianMonomial r s w) =
      if r=s then (Real.pi:ℂ)^d * ∏ j, ((r j).factorial:ℂ) else 0 := by
  classical
  by_cases hrs : r=s
  · subst s
    unfold finiteGaussianMonomial
    rw [integral_fintype_prod_volume_eq_prod]
    simp only [integral_complexGaussianMonomial,ite_true]
    rw [Finset.prod_mul_distrib]
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  · simpa only [radialGaussianMonomial,pow_zero,one_mul,ite_eq_right hrs] using
      integral_radialGaussianMonomial_of_ne 0 r s hrs

/-- Multiplying by a kernel monomial shifts precisely the two Gaussian
occupation indices in the source antinormal-ordering calculation. -/
theorem finiteGaussianMonomial_multiply_monomial {d : ℕ}
    (p q r s : Fin d → ℕ) (w : Fin d → ℂ) :
    (∏ j, (w j)^(p j)*(starRingEnd ℂ (w j))^(q j))*finiteGaussianMonomial r s w =
      finiteGaussianMonomial (fun j => r j+p j) (fun j => s j+q j) w := by
  unfold finiteGaussianMonomial
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  unfold complexGaussianMonomial
  rw [pow_add,pow_add]
  ring

/-- Absolute integrability and the exact antinormal matrix element for an
arbitrary finite kernel monomial, before finite matrix summation. -/
theorem finiteGaussianMonomial_kernel_moment {d : ℕ} (p q r s : Fin d → ℕ) :
    Integrable (fun w : Fin d → ℂ =>
      (∏ j, (w j)^(p j)*(starRingEnd ℂ (w j))^(q j))*finiteGaussianMonomial r s w) ∧
    (∫ w : Fin d → ℂ,
      (∏ j, (w j)^(p j)*(starRingEnd ℂ (w j))^(q j))*finiteGaussianMonomial r s w) =
      if (fun j => r j+p j) = (fun j => s j+q j) then
        (Real.pi:ℂ)^d * ∏ j, ((r j+p j).factorial:ℂ) else 0 := by
  simp_rw [finiteGaussianMonomial_multiply_monomial]
  refine ⟨?_,integral_finiteGaussianMonomial _ _⟩
  have he : radialGaussianMonomial 0 (fun j => r j+p j) (fun j => s j+q j) =
      (fun w => finiteGaussianMonomial (fun j => r j+p j) (fun j => s j+q j) w) := by
    funext w
    simp only [radialGaussianMonomial,pow_zero,one_mul]
  exact he ▸ radialGaussianMonomial_integrable 0 (fun j => r j+p j) (fun j => s j+q j)

/-- A contraction selects r creator slots, r annihilator slots and a
bijection of their increasing enumerations, encoded as a permutation of Fin r. -/
abbrev FiniteContractionChoice (k r : ℕ) :=
  {s : Finset (Fin k) // s.card = r} ×
    {s : Finset (Fin k) // s.card = r} × Equiv.Perm (Fin r)

/-- The exact source multiplicity counts all partial contractions. -/
theorem card_finiteContractionChoice (k r : ℕ) :
    Fintype.card (FiniteContractionChoice k r) = (k.choose r)^2*r.factorial := by
  simp only [FiniteContractionChoice,Fintype.card_prod,Fintype.card_finset_len,
    Fintype.card_perm,Fintype.card_fin]
  ring

theorem coherentContractionMultiplicity_eq_card (k r : ℕ) :
    coherentContractionMultiplicity k r = (Fintype.card (FiniteContractionChoice k r):ℝ) := by
  rw [card_finiteContractionChoice]
  simp only [coherentContractionMultiplicity,Nat.cast_mul,Nat.cast_pow]

end Spatial.Analysis

end
end

section

/-! The existing original field operators preserve the original finite-sector
subspace. Their restrictions support the finite CCR expansion. -/
noncomputable section
open scoped InnerProductSpace
namespace Spatial.Bosons

theorem ccrFiniteCreationOutput_mem (f : OneBoson) (u : finiteSectorDomain Sector) :
    ccrFiniteCreationOutput f u ∈ finiteSectorDomain Sector := by
  obtain ⟨m,hm⟩ := (finiteSectorDomain_iff Sector u.val).mp u.property
  apply (finiteSectorDomain_iff Sector _).mpr
  refine ⟨m+1,fun n hn => ?_⟩
  change maximalSectorCreation (sectorCreation ordinarySectorKernel (ordinaryKernel f))
    (ccrFiniteCreationInput f u) n = 0
  cases n with
  | zero => exact maximalSectorCreation_zero _ _
  | succ n =>
    calc
      _ = sectorCreation ordinarySectorKernel (ordinaryKernel f) n (u.val n) :=
        maximalSectorCreation_succ _ (ccrFiniteCreationInput f u) n
      _ = 0 := by rw [hm n (by omega),map_zero]

theorem ccrFiniteAnnihilationOutput_mem (f : OneBoson) (u : finiteSectorDomain Sector) :
    ccrFiniteAnnihilationOutput f u ∈ finiteSectorDomain Sector := by
  obtain ⟨m,hm⟩ := (finiteSectorDomain_iff Sector u.val).mp u.property
  apply (finiteSectorDomain_iff Sector _).mpr
  refine ⟨m,fun n hn => ?_⟩
  change maximalSectorAnnihilation (sectorAnnihilation ordinarySectorKernel (ordinaryKernel f))
    (ccrFiniteAnnihilationInput f u) n = 0
  calc
    _ = sectorAnnihilation ordinarySectorKernel (ordinaryKernel f) n (u.val (n+1)) :=
      maximalSectorAnnihilation_apply _ (ccrFiniteAnnihilationInput f u) n
    _ = 0 := by rw [hm (n+1) (by omega),map_zero]

/-- Restriction of the original maximal creation operator to finite particles. -/
def finiteParticleCreation (f : OneBoson) : Module.End ℂ (finiteSectorDomain Sector) :=
  (ccrFiniteCreationOutput f).codRestrict _ (ccrFiniteCreationOutput_mem f)

/-- Restriction of the original maximal annihilator to finite particles. -/
def finiteParticleAnnihilation (f : OneBoson) : Module.End ℂ (finiteSectorDomain Sector) :=
  (ccrFiniteAnnihilationOutput f).codRestrict _ (ccrFiniteAnnihilationOutput_mem f)

theorem finiteParticleCreation_graph (f : OneBoson) (u : finiteSectorDomain Sector) :
    (u.val,(finiteParticleCreation f u).val) ∈ (ordinaryCreation f).graph :=
  (ordinaryCreation f).mem_graph_iff.mpr ⟨ccrFiniteCreationInput f u,rfl,rfl⟩

theorem finiteParticleAnnihilation_graph (f : OneBoson) (u : finiteSectorDomain Sector) :
    (u.val,(finiteParticleAnnihilation f u).val) ∈ (ordinaryAnnihilation f).graph :=
  (ordinaryAnnihilation f).mem_graph_iff.mpr ⟨ccrFiniteAnnihilationInput f u,rfl,rfl⟩

/-- The mixed CCR on the invariant original finite-particle subspace. -/
theorem finiteParticle_mixed_commutation (f g : OneBoson) :
    (finiteParticleAnnihilation f).comp (finiteParticleCreation g) =
      (finiteParticleCreation g).comp (finiteParticleAnnihilation f) +
        ⟪f,g⟫_ℂ • LinearMap.id := by
  apply LinearMap.ext
  intro u
  apply Subtype.ext
  let v := ccrFiniteNumberInput u
  have hc : (finiteParticleCreation g u).val = ccrOneOutput true g v :=
    (ordinaryCreation g).mem_graph_snd_inj (finiteParticleCreation_graph g u)
      (ccrOneOutput_graph true g v) rfl
  have ha : (finiteParticleAnnihilation f u).val = ccrOneOutput false f v :=
    (ordinaryAnnihilation f).mem_graph_snd_inj (finiteParticleAnnihilation_graph f u)
      (ccrOneOutput_graph false f v) rfl
  have hac : (finiteParticleAnnihilation f (finiteParticleCreation g u)).val =
      ccrTwoOutput false true f g v :=
    (ordinaryAnnihilation f).mem_graph_snd_inj
      (finiteParticleAnnihilation_graph f (finiteParticleCreation g u))
      (ccrTwoOutput_outer_graph false true f g v) hc
  have hca : (finiteParticleCreation g (finiteParticleAnnihilation f u)).val =
      ccrTwoOutput true false g f v :=
    (ordinaryCreation g).mem_graph_snd_inj
      (finiteParticleCreation_graph g (finiteParticleAnnihilation f u))
      (ccrTwoOutput_outer_graph true false g f v) ha
  change (finiteParticleAnnihilation f (finiteParticleCreation g u)).val =
    (finiteParticleCreation g (finiteParticleAnnihilation f u)).val + ⟪f,g⟫_ℂ • u.val
  rw [hac,hca]
  simpa only [v,ccrFiniteNumberInput,add_comm] using ccrTwoOutput_mixed f g v

/-- The existing same-type CCR on the invariant original finite-particle subspace. -/
theorem finiteParticle_annihilation_commutation (f g : OneBoson) :
    (finiteParticleAnnihilation f).comp (finiteParticleAnnihilation g) =
      (finiteParticleAnnihilation g).comp (finiteParticleAnnihilation f) := by
  apply LinearMap.ext
  intro u
  apply Subtype.ext
  let v := ccrFiniteNumberInput u
  have hone (h : OneBoson) : (finiteParticleAnnihilation h u).val = ccrOneOutput false h v :=
    (ordinaryAnnihilation h).mem_graph_snd_inj (finiteParticleAnnihilation_graph h u)
      (ccrOneOutput_graph false h v) rfl
  have htwo (h l : OneBoson) : (finiteParticleAnnihilation h (finiteParticleAnnihilation l u)).val =
      ccrTwoOutput false false h l v :=
    (ordinaryAnnihilation h).mem_graph_snd_inj
      (finiteParticleAnnihilation_graph h (finiteParticleAnnihilation l u))
      (ccrTwoOutput_outer_graph false false h l v) (hone l)
  change (finiteParticleAnnihilation f (finiteParticleAnnihilation g u)).val =
    (finiteParticleAnnihilation g (finiteParticleAnnihilation f u)).val
  rw [htwo,htwo]
  exact ccrTwoOutput_annihilation_commute f g v

/-- The existing same-type CCR on the invariant original finite-particle subspace. -/
theorem finiteParticle_creation_commutation (f g : OneBoson) :
    (finiteParticleCreation f).comp (finiteParticleCreation g) =
      (finiteParticleCreation g).comp (finiteParticleCreation f) := by
  apply LinearMap.ext
  intro u
  apply Subtype.ext
  let v := ccrFiniteNumberInput u
  have hone (h : OneBoson) : (finiteParticleCreation h u).val = ccrOneOutput true h v :=
    (ordinaryCreation h).mem_graph_snd_inj (finiteParticleCreation_graph h u)
      (ccrOneOutput_graph true h v) rfl
  have htwo (h l : OneBoson) : (finiteParticleCreation h (finiteParticleCreation l u)).val =
      ccrTwoOutput true true h l v :=
    (ordinaryCreation h).mem_graph_snd_inj
      (finiteParticleCreation_graph h (finiteParticleCreation l u))
      (ccrTwoOutput_outer_graph true true h l v) (hone l)
  change (finiteParticleCreation f (finiteParticleCreation g u)).val =
    (finiteParticleCreation g (finiteParticleCreation f u)).val
  rw [htwo,htwo]
  exact ccrTwoOutput_creation_commute f g v

/-- A creator word acting on the invariant original finite-particle space. -/
def finiteParticleCreationWord : List OneBoson → Module.End ℂ (finiteSectorDomain Sector)
  | [] => 1
  | g::gs => finiteParticleCreation g * finiteParticleCreationWord gs

/-- All ways of contracting one annihilator with a creator word. The
uncontracted creator order is retained exactly as in the source CCR proof. -/
def finiteParticleSingleContractions (f : OneBoson) :
    List OneBoson → Module.End ℂ (finiteSectorDomain Sector)
  | [] => 0
  | g::gs => ⟪f,g⟫_ℂ • finiteParticleCreationWord gs +
      finiteParticleCreation g * finiteParticleSingleContractions f gs

/-- Moving one annihilator past an arbitrary finite creator word, with
every single contraction retained, on the original finite-particle domain. -/
theorem finiteParticle_annihilation_creationWord (f : OneBoson) (gs : List OneBoson) :
    finiteParticleAnnihilation f * finiteParticleCreationWord gs =
      finiteParticleCreationWord gs * finiteParticleAnnihilation f + finiteParticleSingleContractions f gs := by
  induction gs with
  | nil => simp [finiteParticleCreationWord,finiteParticleSingleContractions]
  | cons g gs ih =>
    change finiteParticleAnnihilation f * (finiteParticleCreation g * finiteParticleCreationWord gs) =
      (finiteParticleCreation g * finiteParticleCreationWord gs) * finiteParticleAnnihilation f +
        (⟪f,g⟫_ℂ • finiteParticleCreationWord gs + finiteParticleCreation g * finiteParticleSingleContractions f gs)
    have hm : finiteParticleAnnihilation f * finiteParticleCreation g =
        finiteParticleCreation g * finiteParticleAnnihilation f + ⟪f,g⟫_ℂ • 1 :=
      finiteParticle_mixed_commutation f g
    calc
      _ = (finiteParticleAnnihilation f * finiteParticleCreation g) * finiteParticleCreationWord gs := (mul_assoc _ _ _).symm
      _ = (finiteParticleCreation g * finiteParticleAnnihilation f + ⟪f,g⟫_ℂ • 1) * finiteParticleCreationWord gs := by rw [hm]
      _ = finiteParticleCreation g * (finiteParticleAnnihilation f * finiteParticleCreationWord gs) +
          ⟪f,g⟫_ℂ • finiteParticleCreationWord gs := by rw [add_mul,smul_mul_assoc,one_mul,mul_assoc]
      _ = _ := by rw [ih,mul_add]; noncomm_ring

open scoped BigOperators

/-- Each creator POSITION contributes once, even when mode labels repeat. -/
theorem finiteParticleSingleContractions_eq_sum (f : OneBoson) (gs : List OneBoson) :
    finiteParticleSingleContractions f gs =
      ∑ i : Fin gs.length, ⟪f,gs.get i⟫_ℂ • finiteParticleCreationWord (gs.eraseIdx i.val) := by
  induction gs with
  | nil => simp [finiteParticleSingleContractions]
  | cons g gs ih =>
    simp [finiteParticleSingleContractions,finiteParticleCreationWord,
      Fin.sum_univ_succ,ih,Finset.mul_sum]

/-- The annihilator order is reversed, exactly as in the source Wick word. -/
def finiteParticleAnnihilationWord : List OneBoson → Module.End ℂ (finiteSectorDomain Sector)
  | [] => 1
  | f::fs => finiteParticleAnnihilationWord fs * finiteParticleAnnihilation f

/-- The finite CCR contraction expansion in normal order. The recursion
retains every positional contraction; its terms consist solely of creators
followed by annihilators. Grouping them is a separate symmetric-tensor step. -/
def finiteParticleNormalOrdering :
    List OneBoson → List OneBoson → Module.End ℂ (finiteSectorDomain Sector)
  | [],gs => finiteParticleCreationWord gs
  | f::fs,gs => finiteParticleNormalOrdering fs gs * finiteParticleAnnihilation f +
      ∑ i : Fin gs.length, ⟪f,gs.get i⟫_ℂ • finiteParticleNormalOrdering fs (gs.eraseIdx i.val)

/-- The full finite-word normal-ordering identity on the original invariant
finite-particle domain, before equal contractions are grouped into partial traces. -/
theorem finiteParticle_normal_ordering (fs gs : List OneBoson) :
    finiteParticleAnnihilationWord fs * finiteParticleCreationWord gs =
      finiteParticleNormalOrdering fs gs := by
  induction fs generalizing gs with
  | nil => simp [finiteParticleAnnihilationWord,finiteParticleNormalOrdering]
  | cons f fs ih =>
    change (finiteParticleAnnihilationWord fs * finiteParticleAnnihilation f) * finiteParticleCreationWord gs =
      finiteParticleNormalOrdering fs gs * finiteParticleAnnihilation f +
        ∑ i : Fin gs.length, ⟪f,gs.get i⟫_ℂ • finiteParticleNormalOrdering fs (gs.eraseIdx i.val)
    calc
      _ = finiteParticleAnnihilationWord fs * (finiteParticleAnnihilation f * finiteParticleCreationWord gs) := mul_assoc _ _ _
      _ = finiteParticleAnnihilationWord fs *
          (finiteParticleCreationWord gs * finiteParticleAnnihilation f + finiteParticleSingleContractions f gs) := by
        rw [finiteParticle_annihilation_creationWord]
      _ = (finiteParticleAnnihilationWord fs * finiteParticleCreationWord gs) * finiteParticleAnnihilation f +
          ∑ i : Fin gs.length, ⟪f,gs.get i⟫_ℂ •
            (finiteParticleAnnihilationWord fs * finiteParticleCreationWord (gs.eraseIdx i.val)) := by
        rw [finiteParticleSingleContractions_eq_sum]
        simp only [mul_add,Finset.mul_sum,mul_smul_comm,mul_assoc]
      _ = _ := by simp_rw [ih]

end Spatial.Bosons

end
end
