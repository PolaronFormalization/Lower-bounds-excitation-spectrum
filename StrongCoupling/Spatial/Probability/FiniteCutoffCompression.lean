import StrongCoupling.Spatial.Probability.ExtractionComplementEnergy

/-!
# Finite Cutoff Compression
-/

section

/-! Compression of the original finite-cutoff extraction in its actual
extracted particle slots. No abstract replacement tensor or Fock space. -/
noncomputable section
open scoped BigOperators InnerProductSpace ENNReal Classical
namespace Spatial.Bosons
variable {J : Type*} {d : ℕ}

/-- The last k coordinates in the original (m+k)-particle configuration. -/
def extractedParticleSlots (m k : ℕ) : Finset (Fin (m+k)) :=
  Finset.univ.image (Fin.natAdd m : Fin k → Fin (m+k))

theorem extractedParticleSlots_card (m k : ℕ) : (extractedParticleSlots m k).card = k := by
  have hi : Function.Injective (Fin.natAdd m : Fin k → Fin (m+k)) := by
    intro i j hij
    apply Fin.ext
    have h := congrArg Fin.val hij
    change m+i.val = m+j.val at h
    omega
  rw [extractedParticleSlots,Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin]

/-- The actual retained tensor projection applied to the original extraction. -/
def finiteCutoffRetainedExtraction (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (α : ℝ) (k N : ℕ) :
    BosonicFockSpace →L[ℂ] PiLp 2 (fun m : Fin (N+1) => AmbientSector (m.val+k)) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun m : Fin (N+1) => AmbientSector (m.val+k))).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun m : Fin (N+1) =>
      (configurationRetainedSlots b (extractedParticleSlots m.val k)).comp
        (((finiteExtractionCoefficient α k m.val : ℝ) : ℂ) • SpatialInteraction.physicalSectorMap (m.val+k))))

theorem finiteCutoffRetainedExtraction_apply (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (α : ℝ) (k N : ℕ) (u : BosonicFockSpace) (m : Fin (N+1)) :
    finiteCutoffRetainedExtraction b α k N u m =
      configurationRetainedSlots b (extractedParticleSlots m.val k) (finiteCutoffExtraction α k N u m) := rfl

theorem finiteCutoffRetainedExtraction_norm_le (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (α : ℝ) (k N : ℕ) (u : BosonicFockSpace) :
    ‖finiteCutoffRetainedExtraction b α k N u‖ ≤ ‖finiteCutoffExtraction α k N u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_le_sum
  intro m hm
  rw [finiteCutoffRetainedExtraction_apply]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (configurationRetainedSlots_norm_le b _ _) 2

/-- Exact complementary extraction norm in the original configuration sectors. -/
theorem finiteCutoffExtraction_complement_norm_sq
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (k N : ℕ) (u : BosonicFockSpace) :
    ‖finiteCutoffExtraction α k N u-finiteCutoffRetainedExtraction b α k N u‖^2 =
      ∑ m : Fin (N+1), (finiteExtractionCoefficient α k m.val)^2 *
        ‖SpatialInteraction.physicalSector (m.val+k) (u (m.val+k)) -
          configurationRetainedSlots b (extractedParticleSlots m.val k)
            (SpatialInteraction.physicalSector (m.val+k) (u (m.val+k)))‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro m hm
  change ‖finiteCutoffExtraction α k N u m-finiteCutoffRetainedExtraction b α k N u m‖^2 = _
  rw [finiteCutoffRetainedExtraction_apply,finiteCutoffExtraction_apply,map_smul,
    ←smul_sub,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

/-- Symmetry turns the slot union bound into exactly its number of slots. -/
theorem symmetric_configuration_complement_le_card
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (n : ℕ) (s : Finset (Fin (n+1)))
    (u : AmbientSector (n+1)) (hu : ∀ τ : Equiv.Perm (Fin (n+1)), permutationL2 (n+1) τ u = u) :
    ‖u-configurationRetainedSlots b s u‖^2 ≤
      (s.card:ℝ)*‖u-configurationRetainedSlots b {0} u‖^2 := by
  calc
    _ ≤ ∑ j ∈ s, ‖u-configurationRetainedSlots b {j} u‖^2 :=
      configurationRetainedSlots_complement_norm_sq_le b s u
    _ = _ := by
      have he (j : Fin (n+1)) : ‖u-configurationRetainedSlots b {j} u‖^2 =
          ‖u-configurationRetainedSlots b {0} u‖^2 :=
        congrArg (fun r : ℝ => r^2) (configurationRetainedSlots_singleton_norm_eq b u hu j 0)
      simp_rw [he]
      simp only [Finset.sum_const,nsmul_eq_mul]

private theorem finiteExtractionCoefficient_succ_sq (α : ℝ) (k m : ℕ) :
    (finiteExtractionCoefficient α (k+1) m)^2 =
      α⁻¹^2*((m+k+1:ℕ):ℝ)*(finiteExtractionCoefficient α k m)^2 := by
  simp only [finiteExtractionCoefficient,mul_pow]
  rw [Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt (Nat.cast_nonneg _)]
  simp only [Nat.add_succ,Nat.succ_descFactorial_succ,Nat.cast_mul,pow_succ]
  ring

/-- The extraction-compression estimate, in the actual retained
slots and with the original complementary number form. Degree is k+1. -/
theorem finiteCutoffExtraction_compression_norm_sq_le
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α C : ℝ) (k N : ℕ)
    (hα : 0 < α) (hC : 0 ≤ C) (hN : (N:ℝ) ≤ C*α^2)
    (u : PhononNumberFormGraph)
    (hu : cutoff Sector N (numberDomainEmbedding (1/2) (by norm_num) u) =
      numberDomainEmbedding (1/2) (by norm_num) u) :
    ‖finiteCutoffExtraction α (k+1) N (numberDomainEmbedding (1/2) (by norm_num) u) -
      finiteCutoffRetainedExtraction b α (k+1) N (numberDomainEmbedding (1/2) (by norm_num) u)‖^2 ≤
      ((k+1:ℕ):ℝ)*C^k*(α^2)⁻¹*finiteModeComplementNumberEnergy b u := by
  classical
  let Φ := numberDomainEmbedding (1/2) (by norm_num) u
  let q (n : ℕ) : ℝ := ((n+1:ℕ):ℝ)*
    ‖SpatialInteraction.physicalSector (n+1) (Φ (n+1)) -
      configurationRetainedSlots b {0} (SpatialInteraction.physicalSector (n+1) (Φ (n+1)))‖^2
  let K : ℝ := ((k+1:ℕ):ℝ)*C^k*α⁻¹^2
  have hq0 (n : ℕ) : 0 ≤ q n := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hq : HasSum q (finiteModeComplementNumberEnergy b u) :=
    finiteModeComplementNumberEnergy_configuration_hasSum b u
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hpartial : (∑ m : Fin (N+1), q (m.val+k)) ≤ finiteModeComplementNumberEnergy b u := by
    apply hasSum_le_inj (fun m : Fin (N+1) => m.val+k) ?_
      (fun n _ => hq0 n) (fun _ => le_rfl) (hasSum_fintype _) hq
    intro i j hij
    apply Fin.ext
    exact Nat.add_right_cancel hij
  have hpoint (m : Fin (N+1)) : (finiteExtractionCoefficient α (k+1) m.val)^2 *
      ‖SpatialInteraction.physicalSector (m.val+(k+1)) (Φ (m.val+(k+1))) -
        configurationRetainedSlots b (extractedParticleSlots m.val (k+1))
          (SpatialInteraction.physicalSector (m.val+(k+1)) (Φ (m.val+(k+1))))‖^2 ≤ K*q (m.val+k) := by
    let v : AmbientSector (m.val+k+1) := SpatialInteraction.physicalSector (m.val+k+1) (Φ (m.val+k+1))
    let delta : ℝ := ‖v-configurationRetainedSlots b {0} v‖^2
    have hdelta : 0 ≤ delta := sq_nonneg _
    have hqv : q (m.val+k) = ((m.val+k+1:ℕ):ℝ)*delta := rfl
    change (finiteExtractionCoefficient α (k+1) m.val)^2 *
      ‖v-configurationRetainedSlots b (extractedParticleSlots m.val (k+1)) v‖^2 ≤ K*q (m.val+k)
    by_cases hn : m.val+k+1 ≤ N
    · have hv : ∀ τ : Equiv.Perm (Fin (m.val+k+1)), permutationL2 (m.val+k+1) τ v = v := by
        intro τ
        exact (Φ (m.val+k+1)).property τ
      have hs : ‖v-configurationRetainedSlots b (extractedParticleSlots m.val (k+1)) v‖^2 ≤
          ((k+1:ℕ):ℝ)*delta := by
        simpa only [extractedParticleSlots_card,delta] using
          symmetric_configuration_complement_le_card b (m.val+k)
            (extractedParticleSlots m.val (k+1)) v hv
      have hmN : m.val+k ≤ N := by omega
      have hc := finiteExtractionCoefficient_sq_le α C k m.val hα ((Nat.cast_le.mpr hmN).trans hN)
      calc
        _ ≤ (finiteExtractionCoefficient α (k+1) m.val)^2 * (((k+1:ℕ):ℝ)*delta) :=
          mul_le_mul_of_nonneg_left hs (sq_nonneg _)
        _ = (((k+1:ℕ):ℝ)*α⁻¹^2*q (m.val+k)) * (finiteExtractionCoefficient α k m.val)^2 := by
          rw [finiteExtractionCoefficient_succ_sq,hqv]
          ring
        _ ≤ (((k+1:ℕ):ℝ)*α⁻¹^2*q (m.val+k))*C^k :=
          mul_le_mul_of_nonneg_left hc (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (hq0 _))
        _ = K*q (m.val+k) := by dsimp only [K]; ring
    · have hz : Φ (m.val+k+1) = 0 := by
        have he := congrArg (fun w : BosonicFockSpace => w (m.val+k+1)) hu
        rw [cutoff_apply,ite_eq_right hn] at he
        exact he.symm
      simp only [q,v,hz,map_zero,sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,le_refl]
  calc
    _ = ∑ m : Fin (N+1), (finiteExtractionCoefficient α (k+1) m.val)^2 *
        ‖SpatialInteraction.physicalSector (m.val+(k+1)) (Φ (m.val+(k+1))) -
          configurationRetainedSlots b (extractedParticleSlots m.val (k+1))
            (SpatialInteraction.physicalSector (m.val+(k+1)) (Φ (m.val+(k+1))))‖^2 :=
      finiteCutoffExtraction_complement_norm_sq b α (k+1) N Φ
    _ ≤ ∑ m : Fin (N+1), K*q (m.val+k) := Finset.sum_le_sum (fun m _ => hpoint m)
    _ = K*(∑ m : Fin (N+1), q (m.val+k)) := (Finset.mul_sum _ _ _).symm
    _ ≤ K*finiteModeComplementNumberEnergy b u := mul_le_mul_of_nonneg_left hpartial hK
    _ = _ := by dsimp only [K]; rw [inv_pow]

private theorem quadratic_pairing_difference_norm_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (M : H →L[ℂ] H)
    (a p : H) (hp : ‖p‖ ≤ ‖a‖) :
    ‖⟪a,M a⟫_ℂ-⟪p,M p⟫_ℂ‖ ≤ 2*‖M‖*‖a‖*‖a-p‖ := by
  let w := a-p
  have he : ⟪a,M a⟫_ℂ-⟪p,M p⟫_ℂ = ⟪w,M a⟫_ℂ+⟪p,M w⟫_ℂ := by
    dsimp only [w]
    rw [inner_sub_left,map_sub,inner_sub_right]
    abel
  calc
    _ = ‖⟪w,M a⟫_ℂ+⟪p,M w⟫_ℂ‖ := congrArg norm he
    _ ≤ ‖⟪w,M a⟫_ℂ‖+‖⟪p,M w⟫_ℂ‖ := norm_add_le _ _
    _ ≤ ‖w‖*‖M a‖+‖p‖*‖M w‖ := add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ ≤ ‖w‖*(‖M‖*‖a‖)+‖p‖*(‖M‖*‖w‖) := add_le_add
      (mul_le_mul_of_nonneg_left (M.le_opNorm a) (norm_nonneg w))
      (mul_le_mul_of_nonneg_left (M.le_opNorm w) (norm_nonneg p))
    _ ≤ ‖w‖*(‖M‖*‖a‖)+‖a‖*(‖M‖*‖w‖) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hp (mul_nonneg (norm_nonneg M) (norm_nonneg w)))
    _ = _ := by change ‖w‖*(‖M‖*‖a‖)+‖a‖*(‖M‖*‖w‖) = 2*‖M‖*‖a‖*‖w‖; ring

private theorem compression_sqrt_constant (C : ℝ) (k : ℕ) (hC : 0 ≤ C) :
    Real.sqrt (C^(k+1))*Real.sqrt (((k+1:ℕ):ℝ)*C^k) =
      Real.sqrt ((k+1:ℕ):ℝ)*C^k*Real.sqrt C := by
  have h1 : Real.sqrt (C^(k+1)) = Real.sqrt (C^k)*Real.sqrt C := by
    rw [pow_succ,Real.sqrt_mul (pow_nonneg hC k)]
  have h2 : Real.sqrt (((k+1:ℕ):ℝ)*C^k) =
      Real.sqrt ((k+1:ℕ):ℝ)*Real.sqrt (C^k) := Real.sqrt_mul (Nat.cast_nonneg _) (C^k)
  have h3 : Real.sqrt (C^k)*Real.sqrt (C^k) = C^k := by
    simpa only [pow_two] using Real.sq_sqrt (pow_nonneg hC k)
  calc
    _ = Real.sqrt ((k+1:ℕ):ℝ)*(Real.sqrt (C^k)*Real.sqrt (C^k))*Real.sqrt C := by rw [h1,h2]; ring
    _ = _ := by rw [h3]

/-- The quadratic compression estimate on the original finite
extraction space; the literal kernel multiplier will instantiate M. -/
theorem finiteCutoffExtraction_quadratic_compression_error
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α C A : ℝ) (k N : ℕ)
    (hα : 0 < α) (hC : 0 ≤ C) (hN : (N:ℝ) ≤ C*α^2)
    (M : PiLp 2 (fun m : Fin (N+1) => AmbientSector (m.val+(k+1))) →L[ℂ]
      PiLp 2 (fun m : Fin (N+1) => AmbientSector (m.val+(k+1))))
    (hM : ‖M‖ ≤ A) (u : PhononNumberFormGraph)
    (hu : cutoff Sector N (numberDomainEmbedding (1/2) (by norm_num) u) =
      numberDomainEmbedding (1/2) (by norm_num) u) :
    let Φ := numberDomainEmbedding (1/2) (by norm_num) u
    let a := finiteCutoffExtraction α (k+1) N Φ
    let p := finiteCutoffRetainedExtraction b α (k+1) N Φ
    |(⟪a,M a⟫_ℂ-⟪p,M p⟫_ℂ).re| ≤
      2*Real.sqrt ((k+1:ℕ):ℝ)*C^k*Real.sqrt C*A*‖Φ‖*
        Real.sqrt ((α^2)⁻¹*finiteModeComplementNumberEnergy b u) := by
  let Φ := numberDomainEmbedding (1/2) (by norm_num) u
  let a := finiteCutoffExtraction α (k+1) N Φ
  let p := finiteCutoffRetainedExtraction b α (k+1) N Φ
  let t := (α^2)⁻¹*finiteModeComplementNumberEnergy b u
  have ht : 0 ≤ t := mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (finiteModeComplementNumberEnergy_nonneg b u)
  have hA : 0 ≤ A := (norm_nonneg M).trans hM
  have ha2 := finiteCutoffExtraction_norm_sq_le α C (k+1) N hα hC hN Φ hu
  have ha : ‖a‖ ≤ Real.sqrt (C^(k+1))*‖Φ‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    simpa only [a,mul_pow,Real.sq_sqrt (pow_nonneg hC _)] using ha2
  have hd2 := finiteCutoffExtraction_compression_norm_sq_le b α C k N hα hC hN u hu
  have hd : ‖a-p‖ ≤ Real.sqrt (((k+1:ℕ):ℝ)*C^k)*Real.sqrt t := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
    rw [mul_pow,Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hC _)),Real.sq_sqrt ht]
    simpa only [a,p,t,Φ,mul_assoc] using hd2
  have hp : ‖p‖ ≤ ‖a‖ := finiteCutoffRetainedExtraction_norm_le b α (k+1) N Φ
  have hma : ‖M‖*‖a‖ ≤ A*(Real.sqrt (C^(k+1))*‖Φ‖) :=
    mul_le_mul hM ha (norm_nonneg _) hA
  have hprod := mul_le_mul hma hd (norm_nonneg (a-p))
    (mul_nonneg hA (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
  have hscaled := mul_le_mul_of_nonneg_left hprod (by norm_num : (0:ℝ) ≤ 2)
  have hscalar : 2*(A*(Real.sqrt (C^(k+1))*‖Φ‖)*
      (Real.sqrt (((k+1:ℕ):ℝ)*C^k)*Real.sqrt t)) =
      2*Real.sqrt ((k+1:ℕ):ℝ)*C^k*Real.sqrt C*A*‖Φ‖*Real.sqrt t := by
    calc
      _ = 2*(Real.sqrt (C^(k+1))*Real.sqrt (((k+1:ℕ):ℝ)*C^k))*A*‖Φ‖*Real.sqrt t := by ring
      _ = _ := by rw [compression_sqrt_constant C k hC]; ring
  calc
    _ ≤ ‖⟪a,M a⟫_ℂ-⟪p,M p⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ 2*‖M‖*‖a‖*‖a-p‖ := quadratic_pairing_difference_norm_le M a p hp
    _ ≤ _ := by
      have hs : 2*‖M‖*‖a‖*‖a-p‖ ≤ 2*(A*(Real.sqrt (C^(k+1))*‖Φ‖)*
          (Real.sqrt (((k+1:ℕ):ℝ)*C^k)*Real.sqrt t)) := by simpa only [mul_assoc] using hscaled
      exact hs.trans_eq hscalar

variable {k : ℕ}

/-- The literal bounded Borel kernel acts on the extracted coordinates of
an original particle configuration, retaining its diagonal values. -/
def extractedKernelMultiplier (F : Coordinates k → ℝ) (hF : Measurable F)
    (A : ℝ) (hbound : ∀ z, |F z| ≤ A) (m : ℕ) :
    AmbientSector (m+k) →L[ℂ] AmbientSector (m+k) :=
  Spatial.Analysis.boundedMultiplier
    (fun Y : Coordinates (m+k) => (F (fun j => Y (Fin.natAdd m j)) : ℂ))
    (Complex.measurable_ofReal.comp (hF.comp
      (Measurable.of_eval (fun j => measurable_pi_apply (Fin.natAdd m j)))))
    (Filter.Eventually.of_forall (fun Y => by
      simpa only [Complex.norm_real,Real.norm_eq_abs] using hbound (fun j => Y (Fin.natAdd m j))))

theorem extractedKernelMultiplier_ae (F : Coordinates k → ℝ) (hF : Measurable F)
    (A : ℝ) (hbound : ∀ z, |F z| ≤ A) (m : ℕ) (u : AmbientSector (m+k)) :
    (fun Y => (F (fun j => Y (Fin.natAdd m j)) : ℂ) • u Y) =ᵐ[sectorMeasure (m+k)]
      extractedKernelMultiplier F hF A hbound m u :=
  Spatial.Analysis.boundedMultiplier_ae _ _ _ u

theorem extractedKernelMultiplier_opNorm_le (F : Coordinates k → ℝ) (hF : Measurable F)
    (A : ℝ) (hA : 0 ≤ A) (hbound : ∀ z, |F z| ≤ A) (m : ℕ) :
    ‖extractedKernelMultiplier F hF A hbound m‖ ≤ A :=
  Spatial.Analysis.boundedMultiplier_opNorm_le _ _ hA _

/-- Blockwise action of the same kernel on every finite extraction sector. -/
def finiteExtractionKernelMultiplier (F : Coordinates k → ℝ) (hF : Measurable F)
    (A : ℝ) (hbound : ∀ z, |F z| ≤ A) (N : ℕ) :
    PiLp 2 (fun m : Fin (N+1) => AmbientSector (m.val+k)) →L[ℂ]
      PiLp 2 (fun m : Fin (N+1) => AmbientSector (m.val+k)) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun m : Fin (N+1) => AmbientSector (m.val+k))).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun m : Fin (N+1) =>
      (extractedKernelMultiplier F hF A hbound m.val).comp
        (PiLp.proj 2 (fun m : Fin (N+1) => AmbientSector (m.val+k)) m)))

theorem finiteExtractionKernelMultiplier_apply (F : Coordinates k → ℝ) (hF : Measurable F)
    (A : ℝ) (hbound : ∀ z, |F z| ≤ A) (N : ℕ)
    (u : PiLp 2 (fun m : Fin (N+1) => AmbientSector (m.val+k))) (m : Fin (N+1)) :
    finiteExtractionKernelMultiplier F hF A hbound N u m =
      extractedKernelMultiplier F hF A hbound m.val (u m) := rfl

theorem finiteExtractionKernelMultiplier_opNorm_le (F : Coordinates k → ℝ) (hF : Measurable F)
    (A : ℝ) (hA : 0 ≤ A) (hbound : ∀ z, |F z| ≤ A) (N : ℕ) :
    ‖finiteExtractionKernelMultiplier F hF A hbound N‖ ≤ A := by
  apply ContinuousLinearMap.opNorm_le_bound _ hA
  intro u
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hA (norm_nonneg _))).mp
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m hm
  rw [finiteExtractionKernelMultiplier_apply,←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (extractedKernelMultiplier_opNorm_le F hF A hA hbound m.val)
      (norm_nonneg (u m)))) 2

private theorem compression_half_power (C : ℝ) (k : ℕ) (hC : 0 ≤ C) :
    C^k*Real.sqrt C = C^(((k+1:ℕ):ℝ)-1/2) := by
  have he : (((k+1:ℕ):ℝ)-1/2) = (k:ℝ)+1/2 := by push_cast; ring
  rw [he,Real.rpow_add_of_nonneg hC (Nat.cast_nonneg _) (by norm_num),
    Real.rpow_natCast,←Real.sqrt_eq_rpow]

/-- The source compression constant, for a literal bounded Borel kernel on
exactly the extracted coordinates. This uses the original number-form graph
and its original finite-mode complement number energy. -/
theorem finiteCutoffExtraction_kernel_compression_error
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α C A : ℝ) (k N : ℕ)
    (hα : 0 < α) (hC : 0 ≤ C) (hN : (N:ℝ) ≤ C*α^2)
    (F : Coordinates (k+1) → ℝ) (hF : Measurable F)
    (hA : 0 ≤ A) (hbound : ∀ z, |F z| ≤ A) (u : PhononNumberFormGraph)
    (hu : cutoff Sector N (numberDomainEmbedding (1/2) (by norm_num) u) =
      numberDomainEmbedding (1/2) (by norm_num) u) :
    let Φ := numberDomainEmbedding (1/2) (by norm_num) u
    let a := finiteCutoffExtraction α (k+1) N Φ
    let p := finiteCutoffRetainedExtraction b α (k+1) N Φ
    let M := finiteExtractionKernelMultiplier F hF A hbound N
    |(⟪a,M a⟫_ℂ-⟪p,M p⟫_ℂ).re| ≤
      2*Real.sqrt ((k+1:ℕ):ℝ)*C^(((k+1:ℕ):ℝ)-1/2)*A*‖Φ‖*
        Real.sqrt ((α^2)⁻¹*finiteModeComplementNumberEnergy b u) := by
  have h := finiteCutoffExtraction_quadratic_compression_error b α C A k N hα hC hN
    (finiteExtractionKernelMultiplier F hF A hbound N)
    (finiteExtractionKernelMultiplier_opNorm_le F hF A hA hbound N) u hu
  dsimp only at h ⊢
  have hc : 2*Real.sqrt ((k+1:ℕ):ℝ)*C^k*Real.sqrt C =
      2*Real.sqrt ((k+1:ℕ):ℝ)*C^(((k+1:ℕ):ℝ)-1/2) := by
    rw [mul_assoc,compression_half_power C k hC]
  simpa only [hc] using h

end Spatial.Bosons

end
end
