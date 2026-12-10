import StrongCoupling.Spatial.Fourier.MomentumChange
import StrongCoupling.Spatial.Fourier.PhononMomentum

/-!
# Configuration Weighted Fields
-/

section

/-! Bounded spatial configuration multipliers on the original Fock carrier.
The vacuum and all positive sectors retain their existing representations. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Bosons
variable {J : Type*}
variable (m : ∀ n, Coordinates n → ℂ) (hm : ∀ n, Measurable (m n))
  {C : ℝ} (hC : 0 ≤ C) (hb : ∀ n Y, ‖m n Y‖ ≤ C)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) Y, m n (fun i => Y (τ i)) = m n Y)

def sectorSpatialMultiplier : ∀ n, Sector n →L[ℂ] Sector n
  | 0 => m 0 0 • ContinuousLinearMap.id ℂ ℂ
  | n+1 => SpatialInteraction.boundedSymmetricMultiplier (n+1) (m (n+1))
      (hm (n+1)) (hb (n+1)) (hp (n+1))

include hC in
theorem sectorSpatialMultiplier_norm (n : ℕ) :
    ‖sectorSpatialMultiplier m hm hb hp n‖ ≤ C := by
  cases n with
  | zero =>
    change ‖m 0 0 • ContinuousLinearMap.id ℂ ℂ‖ ≤ C
    rw [norm_smul,ContinuousLinearMap.norm_id,mul_one]
    exact hb 0 0
  | succ n =>
    exact SpatialInteraction.boundedSymmetricMultiplier_norm (n+1) (m (n+1))
      (hm (n+1)) hC (hb (n+1)) (hp (n+1))

def fockSpatialMultiplier : BosonicFockSpace →L[ℂ] BosonicFockSpace :=
  Spatial.HilbertSpace.diagonalMap (sectorSpatialMultiplier m hm hb hp) hC
    (sectorSpatialMultiplier_norm m hm hC hb hp)

@[simp] theorem fockSpatialMultiplier_sector (u : BosonicFockSpace) (n : ℕ) :
    fockSpatialMultiplier m hm hC hb hp u n = sectorSpatialMultiplier m hm hb hp n (u n) := rfl

theorem fockSpatialMultiplier_norm : ‖fockSpatialMultiplier m hm hC hb hp‖ ≤ C :=
  Spatial.HilbertSpace.diagonalMap_opNorm _ _ _

theorem sectorSpatialMultiplier_ae (n : ℕ) (u : Sector n) :
    (fun Y => m n Y • SpatialInteraction.physicalSector n u Y) =ᵐ[sectorMeasure n]
      SpatialInteraction.physicalSector n (sectorSpatialMultiplier m hm hb hp n u) := by
  cases n with
  | zero =>
    filter_upwards [vacuumAdapter_ae u,
      vacuumAdapter_ae (sectorSpatialMultiplier m hm hb hp 0 u)] with Y hu hv
    change m 0 Y * vacuumAdapterIsometry u Y =
      vacuumAdapterIsometry (sectorSpatialMultiplier m hm hb hp 0 u) Y
    rw [hu,hv,show Y = 0 from Subsingleton.elim _ _]
    rfl
  | succ n =>
    exact SpatialInteraction.boundedSymmetricMultiplier_ae (n+1) (m (n+1))
      (hm (n+1)) (hb (n+1)) (hp (n+1)) u

theorem fockSpatialMultiplier_ae (u : BosonicFockSpace) (n : ℕ) :
    (fun Y => m n Y • SpatialInteraction.physicalSector n (u n) Y) =ᵐ[sectorMeasure n]
      SpatialInteraction.physicalSector n (fockSpatialMultiplier m hm hC hb hp u n) :=
  sectorSpatialMultiplier_ae m hm hb hp n (u n)

/-- Translation invariance is used solely as equality of measurable
multipliers; no derivative of the multiplier is required. -/
theorem fockSpatialMultiplier_translation (b : HilbertBasis J ℂ OneBoson)
    (hinv : ∀ n a Y, m n (configurationShift n a Y) = m n Y)
    (a : Spatial.EuclideanSpace3) (u : BosonicFockSpace) :
    fockSpatialMultiplier m hm hC hb hp (fockTranslation b a u) =
      fockTranslation b a (fockSpatialMultiplier m hm hC hb hp u) := by
  apply lp.ext
  funext n
  apply (SpatialInteraction.physicalSector n).injective
  apply Lp.ext
  have ht := fockTranslation_kernel_ae b a u n
  have htM := fockTranslation_kernel_ae b a (fockSpatialMultiplier m hm hC hb hp u) n
  simp only [ordinarySectorKernel_physicalSector] at ht htM
  have hshift := (configurationShift_preserving n a).quasiMeasurePreserving.ae
    (fockSpatialMultiplier_ae m hm hC hb hp u n)
  filter_upwards [fockSpatialMultiplier_ae m hm hC hb hp (fockTranslation b a u) n,
    ht,htM,hshift] with Y hM ht htM hshift
  rw [← hM,ht,htM,← hshift,hinv]

/-- A bounded operator commuting with physical translations preserves the
actual momentum domain and commutes with its maximal action. -/
theorem phononMomentum_commuting_map (b : HilbertBasis J ℂ OneBoson)
    (j : Fin 3) (B : BosonicFockSpace →L[ℂ] BosonicFockSpace)
    (hB : ∀ a u, B (fockTranslation b a u) = fockTranslation b a (B u))
    (u : (phononMomentum b j).domain) :
    ∃ hBu : B u.val ∈ (phononMomentum b j).domain,
      phononMomentum b j ⟨B u.val,hBu⟩ = B (phononMomentum b j u) := by
  have hs (t : ℝ) : phononTranslationSlope b j t (B u.val) =
      B (phononTranslationSlope b j t u.val) := by
    simp only [phononTranslationSlope,map_smul,map_sub,hB]
  have hv := B.continuous.continuousAt.tendsto.comp (phononTranslationSlope_tendsto b j u)
  have hv' : Tendsto (fun t => phononTranslationSlope b j t (B u.val)) (𝓝[≠] 0)
      (𝓝 ((-Complex.I) • B (phononMomentum b j u))) := by
    simpa only [hs,Function.comp_def,map_smul] using hv
  obtain ⟨hu,he⟩ := phononTranslationSlope_limit_eq b j (B u.val)
    ((-Complex.I) • B (phononMomentum b j u)) hv'
  refine ⟨hu,?_⟩
  have hi := congrArg (fun z : BosonicFockSpace => Complex.I • z) he
  simpa only [smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul] using hi.symm

include hC in
theorem fockSpatialMultiplier_momentum (b : HilbertBasis J ℂ OneBoson)
    (hinv : ∀ n a Y, m n (configurationShift n a Y) = m n Y)
    (j : Fin 3) (u : (phononMomentum b j).domain) :
    ∃ hMu : fockSpatialMultiplier m hm hC hb hp u.val ∈ (phononMomentum b j).domain,
      phononMomentum b j ⟨fockSpatialMultiplier m hm hC hb hp u.val,hMu⟩ =
        fockSpatialMultiplier m hm hC hb hp (phononMomentum b j u) :=
  phononMomentum_commuting_map b j _
    (fockSpatialMultiplier_translation m hm hC hb hp b hinv) u

/-- Number-half commutation holds sector by sector, even before imposing
translation invariance, on precisely the original maximal number domain. -/
theorem fockSpatialMultiplier_numberHalf
    (u : (phononNumberPower (1/2)).domain) :
    ∃ hMu : fockSpatialMultiplier m hm hC hb hp u.val ∈ (phononNumberPower (1/2)).domain,
      phononNumberPower (1/2) ⟨fockSpatialMultiplier m hm hC hb hp u.val,hMu⟩ =
        fockSpatialMultiplier m hm hC hb hp (phononNumberPower (1/2) u) := by
  let v := fockSpatialMultiplier m hm hC hb hp (phononNumberPower (1/2) u)
  have hv (n : ℕ) : (numberPowerCoefficient (1/2) n : ℂ) •
      fockSpatialMultiplier m hm hC hb hp u.val n = v n := by
    change (numberPowerCoefficient (1/2) n : ℂ) •
      sectorSpatialMultiplier m hm hb hp n (u.val n) =
      sectorSpatialMultiplier m hm hb hp n
        ((numberPowerCoefficient (1/2) n : ℂ) • u.val n)
    exact ((sectorSpatialMultiplier m hm hb hp n).map_smul _ _).symm
  have hMu : fockSpatialMultiplier m hm hC hb hp u.val ∈ (phononNumberPower (1/2)).domain := by
    change Memℓp (fun n => (numberPowerCoefficient (1/2) n : ℂ) •
      fockSpatialMultiplier m hm hC hb hp u.val n) 2
    have he : (fun n => (numberPowerCoefficient (1/2) n : ℂ) •
      fockSpatialMultiplier m hm hC hb hp u.val n) = (v : ∀ n, Sector n) := funext hv
    rw [he]
    exact v.property
  refine ⟨hMu,?_⟩
  apply lp.ext
  funext n
  exact hv n

/-- The sharp bound on the simultaneous physical momentum/number form
norm, for every positive alpha (indeed every real inverse-square weight). -/
theorem fockSpatialMultiplier_graph_bound (b : HilbertBasis J ℂ OneBoson)
    (hinv : ∀ n a Y, m n (configurationShift n a Y) = m n Y)
    (u : (phononNumberPower (1/2)).domain)
    (huP : ∀ j, u.val ∈ (phononMomentum b j).domain) (α : ℝ) :
    ∃ hN : fockSpatialMultiplier m hm hC hb hp u.val ∈ (phononNumberPower (1/2)).domain,
    ∃ hP : ∀ j, fockSpatialMultiplier m hm hC hb hp u.val ∈ (phononMomentum b j).domain,
      ‖fockSpatialMultiplier m hm hC hb hp u.val‖ ^ 2 +
        (∑ j : Fin 3, ‖phononMomentum b j ⟨fockSpatialMultiplier m hm hC hb hp u.val,hP j⟩‖ ^ 2) +
        α⁻¹ ^ 2 * ‖phononNumberPower (1/2) ⟨fockSpatialMultiplier m hm hC hb hp u.val,hN⟩‖ ^ 2 ≤
      C ^ 2 * (‖u.val‖ ^ 2 + (∑ j : Fin 3, ‖phononMomentum b j ⟨u.val,huP j⟩‖ ^ 2) +
        α⁻¹ ^ 2 * ‖phononNumberPower (1/2) u‖ ^ 2) := by
  let M := fockSpatialMultiplier m hm hC hb hp
  have hnorm (z : BosonicFockSpace) : ‖M z‖ ^ 2 ≤ C ^ 2 * ‖z‖ ^ 2 := by
    have h := (M.le_opNorm z).trans (mul_le_mul_of_nonneg_right
      (fockSpatialMultiplier_norm m hm hC hb hp) (norm_nonneg z))
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg (M z)) h 2
  obtain ⟨hN,hNa⟩ := fockSpatialMultiplier_numberHalf m hm hC hb hp u
  let hP (j : Fin 3) := (fockSpatialMultiplier_momentum m hm hC hb hp b hinv j ⟨u.val,huP j⟩).choose
  have hPa (j : Fin 3) :=
    (fockSpatialMultiplier_momentum m hm hC hb hp b hinv j ⟨u.val,huP j⟩).choose_spec
  refine ⟨hN,hP,?_⟩
  simp_rw [hPa]
  rw [hNa]
  calc
    _ ≤ C ^ 2 * ‖u.val‖ ^ 2 + (∑ j : Fin 3, C ^ 2 * ‖phononMomentum b j ⟨u.val,huP j⟩‖ ^ 2) +
        α⁻¹ ^ 2 * (C ^ 2 * ‖phononNumberPower (1/2) u‖ ^ 2) :=
      add_le_add (add_le_add (hnorm u.val) (Finset.sum_le_sum (fun j _ => hnorm _)))
        (mul_le_mul_of_nonneg_left (hnorm _) (sq_nonneg _))
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- For an invariant tube indicator, M*u=u is precisely support in the tube.
The differentiated vector has the same support, without a boundary derivative. -/
theorem fockSpatialMultiplier_momentum_support (b : HilbertBasis J ℂ OneBoson)
    (hinv : ∀ n a Y, m n (configurationShift n a Y) = m n Y)
    (j : Fin 3) (u : (phononMomentum b j).domain)
    (hu : fockSpatialMultiplier m hm hC hb hp u.val = u.val) :
    fockSpatialMultiplier m hm hC hb hp (phononMomentum b j u) = phononMomentum b j u := by
  obtain ⟨hMu,ha⟩ := fockSpatialMultiplier_momentum m hm hC hb hp b hinv j u
  have he : (⟨fockSpatialMultiplier m hm hC hb hp u.val,hMu⟩ : (phononMomentum b j).domain) = u :=
    Subtype.ext hu
  rw [he] at ha
  exact ha.symm

end Spatial.Bosons

end
end

section

/-! Configuration-dependent weighted fields. The coefficient is written in
(n+1)-particle coordinates, with particle zero contracted; its symmetry is
only in the n spectator variables. This is R_n(tail K,K 0) in the manuscript. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Bosons

private theorem boundedConfigurationMultiplier_permutation (n : ℕ)
    (m : Coordinates n → ℂ) (hm : Measurable m) {r : ℝ}
    (hb : ∀ᵐ K ∂sectorMeasure n, ‖m K‖ ≤ r) (τ : Equiv.Perm (Fin n))
    (hτ : ∀ K, m (coordinatePermutation n τ K) = m K) (u : AmbientSector n) :
    Spatial.Analysis.boundedMultiplier m hm hb (kernelPermutation n τ u) =
      kernelPermutation n τ (Spatial.Analysis.boundedMultiplier m hm hb u) := by
  apply Lp.ext
  have hpull := (coordinatePermutation_preserving n τ).quasiMeasurePreserving.ae
    (Spatial.Analysis.boundedMultiplier_ae m hm hb u)
  filter_upwards [Spatial.Analysis.boundedMultiplier_ae m hm hb (kernelPermutation n τ u),
    kernelPermutation_ae n τ u,
    kernelPermutation_ae n τ (Spatial.Analysis.boundedMultiplier m hm hb u),hpull]
    with K hM hP hPM hs
  rw [← hM,hP,hPM,← hs,hτ]

variable (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
  {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
    m n (coordinatePermutation (n+1) (extendSpectator n τ) K) = m n K)

def configurationWeightedContraction (g : OneBoson) (n : ℕ) :
    AmbientSector (n+1) →L[ℂ] AmbientSector n :=
  (kernelAnnihilationRaw (ordinaryKernel g) n).comp
    (Spatial.Analysis.boundedMultiplier (m n) (hm n) (hb n))

include hp in
/-- Spectator symmetry suffices; full symmetry of the multiplier is never
assumed, and there is no extra projection in the literal contraction. -/
theorem configurationWeightedContraction_mem (g : OneBoson) (n : ℕ)
    (u : kernelFixed (E := ℂ) (n+1)) :
    configurationWeightedContraction m hm hb g n u ∈ kernelFixed (E := ℂ) n := by
  apply (mem_kernelFixed n _).mpr
  intro τ
  change kernelPermutation n τ (kernelAnnihilationRaw (ordinaryKernel g) n
    (Spatial.Analysis.boundedMultiplier (m n) (hm n) (hb n) u)) = _
  rw [← kernelAnnihilation_spectator,
    ← boundedConfigurationMultiplier_permutation (n+1) (m n) (hm n) (hb n)
      (extendSpectator n τ) (hp n τ)]
  rw [(mem_kernelFixed (n+1) _).mp u.property (extendSpectator n τ)]
  rfl

include hr in
theorem configurationWeightedContraction_norm (g : OneBoson) (n : ℕ) :
    ‖configurationWeightedContraction m hm hb g n‖ ≤ ‖g‖ * r := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have ha : ‖kernelAnnihilationRaw (ordinaryKernel g) n‖ ≤ ‖g‖ := by
    simpa only [ordinaryKernel,ContinuousLinearMap.norm_toSpanSingleton] using
      kernelAnnihilationRaw_norm (ordinaryKernel g) n
  exact mul_le_mul ha (Spatial.Analysis.boundedMultiplier_opNorm_le (m n) (hm n) hr (hb n))
    (norm_nonneg _) (norm_nonneg g)

def configurationWeightedKernelAnnihilation (g : OneBoson) (n : ℕ) :
    kernelFixed (E := ℂ) (n+1) →L[ℂ] kernelFixed (E := ℂ) n :=
  (Real.sqrt (n+1 : ℕ) : ℂ) •
    (((configurationWeightedContraction m hm hb g n).comp
      (kernelFixedInclusion (n+1)).toContinuousLinearMap).codRestrict
      (kernelFixed n).toSubmodule (configurationWeightedContraction_mem m hm hb hp g n))

/-- Transport through the original sector kernel, including the scalar
vacuum, without introducing a second Fock carrier. -/
def configurationWeightedSectorAnnihilation (g : OneBoson) (n : ℕ) : Sector (n+1) →L[ℂ] Sector n :=
  (ordinarySectorKernel n).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((configurationWeightedKernelAnnihilation m hm hb hp g n).comp
      (ordinarySectorKernel (n+1)).toContinuousLinearEquiv.toContinuousLinearMap)

include hr in
theorem configurationWeightedKernelAnnihilation_norm (g : OneBoson) (n : ℕ) :
    ‖configurationWeightedKernelAnnihilation m hm hb hp g n‖ ≤ Real.sqrt (n+1 : ℕ) * (‖g‖ * r) := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (norm_nonneg g) hr))
  intro u
  change ‖((Real.sqrt (n+1 : ℕ) : ℂ) • configurationWeightedContraction m hm hb g n u : AmbientSector n)‖ ≤
    _ * ‖(u : AmbientSector (n+1))‖
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  exact ((configurationWeightedContraction m hm hb g n).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (configurationWeightedContraction_norm m hm hr hb g n) (norm_nonneg _))

include hr in
theorem configurationWeightedSectorAnnihilation_norm (g : OneBoson) (n : ℕ) :
    ‖configurationWeightedSectorAnnihilation m hm hb hp g n‖ ≤ Real.sqrt (n+1 : ℕ) * (‖g‖ * r) := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (norm_nonneg g) hr))
  intro u
  change ‖(ordinarySectorKernel n).symm
    (configurationWeightedKernelAnnihilation m hm hb hp g n (ordinarySectorKernel (n+1) u))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact ((configurationWeightedKernelAnnihilation m hm hb hp g n).le_opNorm _).trans
    (by
      have h := mul_le_mul_of_nonneg_right
        (configurationWeightedKernelAnnihilation_norm m hm hr hb hp g n)
        (norm_nonneg (ordinarySectorKernel (n+1) u))
      simpa only [LinearIsometryEquiv.norm_map] using h)

/-- The sector adjoint has exactly the creation pairing. The displayed
creation kernel formula is established separately before node closure. -/
def configurationWeightedSectorCreation (g : OneBoson) (n : ℕ) : Sector n →L[ℂ] Sector (n+1) :=
  (configurationWeightedSectorAnnihilation m hm hb hp g n).adjoint

include hr in
theorem configurationWeightedSectorCreation_norm (g : OneBoson) (n : ℕ) :
    ‖configurationWeightedSectorCreation m hm hb hp g n‖ ≤ Real.sqrt (n+1 : ℕ) * (‖g‖ * r) := by
  simpa only [configurationWeightedSectorCreation,LinearIsometryEquiv.norm_map] using
    configurationWeightedSectorAnnihilation_norm m hm hr hb hp g n

theorem configurationWeightedSector_pairing (g : OneBoson) (n : ℕ) (u : Sector n) (v : Sector (n+1)) :
    ⟪configurationWeightedSectorCreation m hm hb hp g n u,v⟫_ℂ =
      ⟪u,configurationWeightedSectorAnnihilation m hm hb hp g n v⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

def configurationWeightedAnnihilation (g : OneBoson) : BosonicFockSpace →ₗ.[ℂ] BosonicFockSpace :=
  maximalSectorAnnihilation (configurationWeightedSectorAnnihilation m hm hb hp g)

def configurationWeightedCreation (g : OneBoson) : BosonicFockSpace →ₗ.[ℂ] BosonicFockSpace :=
  maximalSectorCreation (configurationWeightedSectorCreation m hm hb hp g)

include hr in
theorem configurationWeightedAnnihilation_coordinate_bound (g : OneBoson)
    (u : (phononNumberPower (1/2)).domain) (n : ℕ) :
    ‖configurationWeightedSectorAnnihilation m hm hb hp g n (u.val (n+1))‖ ≤
      (‖g‖ * r) * ‖phononNumberPower (1/2) u (n+1)‖ := by
  have h := ((configurationWeightedSectorAnnihilation m hm hb hp g n).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (configurationWeightedSectorAnnihilation_norm m hm hr hb hp g n)
      (norm_nonneg (u.val (n+1))))
  have he : ‖phononNumberPower (1/2) u (n+1)‖ = Real.sqrt (n+1 : ℕ) * ‖u.val (n+1)‖ := by
    change ‖(numberPowerCoefficient (1/2) (n+1) : ℂ) • u.val (n+1)‖ = _
    rw [rootNumberCoefficient,norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [he]
  convert h using 1; ring

include hr in
theorem configurationWeightedCreation_coordinate_bound (g : OneBoson)
    (u : (shiftedNumberPower Sector (1/2)).domain) (n : ℕ) :
    ‖configurationWeightedSectorCreation m hm hb hp g n (u.val n)‖ ≤
      (‖g‖ * r) * ‖shiftedNumberPower Sector (1/2) u n‖ := by
  have h := ((configurationWeightedSectorCreation m hm hb hp g n).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (configurationWeightedSectorCreation_norm m hm hr hb hp g n)
      (norm_nonneg (u.val n)))
  have he : ‖shiftedNumberPower Sector (1/2) u n‖ = Real.sqrt (n+1 : ℕ) * ‖u.val n‖ := by
    rw [shiftedNumberPower_apply,norm_smul,Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    rw [Real.sqrt_eq_rpow,Nat.cast_add,Nat.cast_one]
  rw [he]
  convert h using 1; ring

include hr in
theorem configurationWeightedAnnihilation_mem (g : OneBoson)
    (u : (phononNumberPower (1/2)).domain) : u.val ∈ (configurationWeightedAnnihilation m hm hb hp g).domain := by
  apply (maximalSectorAnnihilation_domain _ _).mpr
  have hs := (Spatial.Analysis.memℓp_two_iff_sq _).mp (phononNumberPower (1/2) u).property
  have ht : Summable (fun n => ‖phononNumberPower (1/2) u (n+1)‖^2) := (summable_nat_add_iff 1).mpr hs
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ (ht.mul_left ((‖g‖*r)^2))
  intro n
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (configurationWeightedAnnihilation_coordinate_bound m hm hr hb hp g u n) 2

include hr in
theorem configurationWeightedCreation_mem (g : OneBoson)
    (u : (shiftedNumberPower Sector (1/2)).domain) : u.val ∈ (configurationWeightedCreation m hm hb hp g).domain := by
  apply (maximalSectorCreation_domain _ _).mpr
  have hs := (Spatial.Analysis.memℓp_two_iff_sq _).mp (shiftedNumberPower Sector (1/2) u).property
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ (hs.mul_left ((‖g‖*r)^2))
  intro n
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (configurationWeightedCreation_coordinate_bound m hm hr hb hp g u n) 2

include hr in
theorem configurationWeightedAnnihilation_norm (g : OneBoson)
    (u : (phononNumberPower (1/2)).domain) :
    ‖configurationWeightedAnnihilation m hm hb hp g
      ⟨u.val,configurationWeightedAnnihilation_mem m hm hr hb hp g u⟩‖ ≤
      (‖g‖*r) * ‖phononNumberPower (1/2) u‖ := by
  let v := configurationWeightedAnnihilation m hm hb hp g
    ⟨u.val,configurationWeightedAnnihilation_mem m hm hr hb hp g u⟩
  let w := phononNumberPower (1/2) u
  change ‖v‖ ≤ (‖g‖*r) * ‖w‖
  apply (sq_le_sq₀ (norm_nonneg v) (mul_nonneg (mul_nonneg (norm_nonneg g) hr) (norm_nonneg w))).mp
  have hv := (Spatial.Analysis.memℓp_two_iff_sq _).mp v.property
  have hw := (Spatial.Analysis.memℓp_two_iff_sq _).mp w.property
  have ht : Summable (fun n => ‖w (n+1)‖^2) := (summable_nat_add_iff 1).mpr hw
  have hw₀ : w 0 = 0 := by
    change (numberPowerCoefficient (1/2) 0 : ℂ) • u.val 0 = 0
    rw [rootNumberCoefficient,Nat.cast_zero,Real.sqrt_zero,Complex.ofReal_zero,zero_smul]
  rw [Spatial.Analysis.lp_norm_sq,mul_pow,Spatial.Analysis.lp_norm_sq,hw.tsum_eq_zero_add,
    hw₀,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_add,← tsum_mul_left]
  apply Summable.tsum_le_tsum _ hv (ht.mul_left _)
  intro n
  rw [← mul_pow]
  have he : v n = configurationWeightedSectorAnnihilation m hm hb hp g n (u.val (n+1)) :=
    maximalSectorAnnihilation_apply _ _ n
  rw [he]
  exact pow_le_pow_left₀ (norm_nonneg _) (configurationWeightedAnnihilation_coordinate_bound m hm hr hb hp g u n) 2

include hr in
theorem configurationWeightedCreation_norm (g : OneBoson)
    (u : (shiftedNumberPower Sector (1/2)).domain) :
    ‖configurationWeightedCreation m hm hb hp g
      ⟨u.val,configurationWeightedCreation_mem m hm hr hb hp g u⟩‖ ≤
      (‖g‖*r) * ‖shiftedNumberPower Sector (1/2) u‖ := by
  let v := configurationWeightedCreation m hm hb hp g
    ⟨u.val,configurationWeightedCreation_mem m hm hr hb hp g u⟩
  let w := shiftedNumberPower Sector (1/2) u
  change ‖v‖ ≤ (‖g‖*r) * ‖w‖
  apply (sq_le_sq₀ (norm_nonneg v) (mul_nonneg (mul_nonneg (norm_nonneg g) hr) (norm_nonneg w))).mp
  have hv := (Spatial.Analysis.memℓp_two_iff_sq _).mp v.property
  have ht : Summable (fun n => ‖v (n+1)‖^2) := (summable_nat_add_iff 1).mpr hv
  have hw := (Spatial.Analysis.memℓp_two_iff_sq _).mp w.property
  rw [Spatial.Analysis.lp_norm_sq,mul_pow,Spatial.Analysis.lp_norm_sq,hv.tsum_eq_zero_add,
    show v 0 = 0 from maximalSectorCreation_zero _ _,norm_zero,
    zero_pow (by decide : (2 : ℕ) ≠ 0),zero_add,← tsum_mul_left]
  apply Summable.tsum_le_tsum _ ht (hw.mul_left _)
  intro n
  rw [← mul_pow]
  have he : v (n+1) = configurationWeightedSectorCreation m hm hb hp g n (u.val n) :=
    maximalSectorCreation_succ _ _ n
  rw [he]
  exact pow_le_pow_left₀ (norm_nonneg _) (configurationWeightedCreation_coordinate_bound m hm hr hb hp g u n) 2

theorem configurationWeighted_pairing (g : OneBoson)
    (u : (configurationWeightedCreation m hm hb hp g).domain)
    (v : (configurationWeightedAnnihilation m hm hb hp g).domain) :
    ⟪configurationWeightedCreation m hm hb hp g u,v.val⟫_ℂ =
      ⟪u.val,configurationWeightedAnnihilation m hm hb hp g v⟫_ℂ :=
  creation_annihilation_pairing _ _ (configurationWeightedSector_pairing m hm hb hp g) u v

end Spatial.Bosons

end
end
