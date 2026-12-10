import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Spatial.Fock.Weyl
import StrongCoupling.Spatial.Fourier.TensorUnitaries

/-!
# Configuration Translations
-/

section

/-! Weyl covariance for the existing induced Fock unitary, with the original
exponential vectors and physical Fourier normalization. -/
noncomputable section
open scoped InnerProductSpace
namespace Spatial.Bosons
variable {J : Type*}

private theorem tensorPower_kernel (n : ℕ) (g : OneBoson) :
    (ordinarySectorKernel n (tensorPower n g) : AmbientSector n) =
      rawTensor n (fun _ => g) := by
  cases n with
  | zero => rw [rawTensor_zero]; rfl
  | succ n => rfl

/-- The original induced unitary sends E(g) to E(Ug). -/
theorem secondQuantization_exponentialVector (b : HilbertBasis J ℂ OneBoson)
    (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (g : OneBoson) :
    secondQuantization b U (exponentialVector g) = exponentialVector (U g) := by
  apply lp.ext
  funext n
  apply (ordinarySectorKernel n).injective
  apply Subtype.ext
  rw [secondQuantization_configuration]
  simp only [exponentialVector_apply,exponentialRaw,map_smul]
  change configurationUnitary b U n
    ((((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) •
      (ordinarySectorKernel n (tensorPower n g) : AmbientSector n)) =
    (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) •
      (ordinarySectorKernel n (tensorPower n (U g)) : AmbientSector n)
  rw [map_smul,tensorPower_kernel,tensorPower_kernel,configurationUnitary_rawTensor]

/-- Covariance of the actual Weyl operator, covering Fourier and modulation. -/
theorem secondQuantization_weyl (b : HilbertBasis J ℂ OneBoson)
    (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (f : OneBoson) (u : BosonicFockSpace) :
    secondQuantization b U (weylUnitary f u) =
      weylUnitary (U f) (secondQuantization b U u) := by
  let T := (secondQuantization b U).toContinuousLinearEquiv.toContinuousLinearMap
  have he : T.comp (weylUnitary f : BosonicFockSpace →L[ℂ] BosonicFockSpace) =
      (weylUnitary (U f) : BosonicFockSpace →L[ℂ] BosonicFockSpace).comp T := by
    apply exponentialVector_ext
    intro g
    change secondQuantization b U (weylUnitary f (exponentialVector g)) =
      weylUnitary (U f) (secondQuantization b U (exponentialVector g))
    rw [weylUnitary_exponential,map_smul,secondQuantization_exponentialVector,
      secondQuantization_exponentialVector,weylUnitary_exponential]
    simp only [weylCoefficient,U.norm_map,U.inner_map_map,map_add]
  exact congrArg (fun A : BosonicFockSpace →L[ℂ] BosonicFockSpace => A u) he

end Spatial.Bosons

end
end

section

/-! Actual simultaneous spatial translations of the original configuration kernels. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal Classical
namespace Spatial.Bosons

/-- The existing one-particle translation upgraded using its existing inverse. -/
def oneBosonTranslation (a : Spatial.EuclideanSpace3) : OneBoson ≃ₗᵢ[ℂ] OneBoson :=
  LinearIsometryEquiv.ofSurjective (StrongCoupling.Analysis.Sobolev.lpTranslation 2 a)
    (fun u => ⟨StrongCoupling.Analysis.Sobolev.lpTranslation 2 (-a) u, StrongCoupling.Analysis.Sobolev.lpTranslation_neg_right 2 a u⟩)

@[simp] theorem oneBosonTranslation_apply (a : Spatial.EuclideanSpace3) (f : OneBoson) :
    oneBosonTranslation a f = StrongCoupling.Analysis.Sobolev.lpTranslation 2 a f := rfl

/-- All phonons are translated by the same physical vector; this includes n=0. -/
def configurationShift (n : ℕ) (a : Spatial.EuclideanSpace3) (Y : Coordinates n) : Coordinates n :=
  fun i => Y i - a

theorem configurationShift_preserving (n : ℕ) (a : Spatial.EuclideanSpace3) :
    MeasurePreserving (configurationShift n a) (sectorMeasure n) (sectorMeasure n) :=
  measurePreserving_pi (fun _ : Fin n => (volume : Measure Spatial.EuclideanSpace3))
    (fun _ : Fin n => (volume : Measure Spatial.EuclideanSpace3))
    (fun _ => measurePreserving_sub_right volume a)

def configurationTranslation (n : ℕ) (a : Spatial.EuclideanSpace3) : AmbientSector n →ₗᵢ[ℂ] AmbientSector n :=
  Lp.compMeasurePreservingₗᵢ ℂ (configurationShift n a) (configurationShift_preserving n a)

theorem configurationTranslation_ae (n : ℕ) (a : Spatial.EuclideanSpace3) (u : AmbientSector n) :
    configurationTranslation n a u =ᵐ[sectorMeasure n] fun Y => u (configurationShift n a Y) :=
  Lp.coeFn_compMeasurePreserving u (configurationShift_preserving n a)

@[simp] theorem configurationTranslation_zero (n : ℕ) (u : AmbientSector n) :
    configurationTranslation n 0 u = u := by
  apply Lp.ext
  filter_upwards [configurationTranslation_ae n 0 u] with Y hY
  have hs : configurationShift n 0 Y = Y := by
    funext i
    exact sub_zero (Y i)
  rw [hs] at hY
  exact hY

theorem configurationTranslation_add (n : ℕ) (a b : Spatial.EuclideanSpace3) (u : AmbientSector n) :
    configurationTranslation n a (configurationTranslation n b u) = configurationTranslation n (a+b) u := by
  apply Lp.ext
  have hpull := (configurationShift_preserving n a).quasiMeasurePreserving.ae
    (configurationTranslation_ae n b u)
  filter_upwards [configurationTranslation_ae n a (configurationTranslation n b u), hpull,
    configurationTranslation_ae n (a+b) u] with Y ha hb hab
  rw [ha,hb,hab]
  congr 1
  funext i
  dsimp [configurationShift]
  abel

/-- Translation of the represented product is the product of the translated
original one-particle classes; representative changes use the existing Pi slices. -/
theorem configurationTranslation_rawTensor (n : ℕ) (a : Spatial.EuclideanSpace3) (f : Fin n → OneBoson) :
    configurationTranslation n a (rawTensor n f) = rawTensor n (fun i => oneBosonTranslation a (f i)) := by
  apply Lp.ext
  have hpull := (configurationShift_preserving n a).quasiMeasurePreserving.ae (rawTensor_ae n f)
  have hrep := rawTensorRep_change n (fun i => oneBosonTranslation a (f i))
    (fun i x => f i (x-a)) (fun i => StrongCoupling.Analysis.Sobolev.lpTranslation_ae 2 a (f i))
  filter_upwards [configurationTranslation_ae n a (rawTensor n f), hpull,
    rawTensor_ae n (fun i => oneBosonTranslation a (f i)), hrep] with Y hT hf hTf hR
  rw [hT,hf,hTf,hR]
  rfl

/-- Simultaneous translation commutes with every permutation, before restriction
to symmetric sectors. No derivative or regularity of the state is required. -/
theorem configurationTranslation_permutation (n : ℕ) (a : Spatial.EuclideanSpace3)
    (τ : Equiv.Perm (Fin n)) (u : AmbientSector n) :
    configurationTranslation n a (permutationL2 n τ u) = permutationL2 n τ (configurationTranslation n a u) := by
  apply Lp.ext
  have hpullT := (configurationShift_preserving n a).quasiMeasurePreserving.ae (permutationL2_ae n τ u)
  have hpullP := (coordinatePermutation_preserving n τ).quasiMeasurePreserving.ae (configurationTranslation_ae n a u)
  filter_upwards [configurationTranslation_ae n a (permutationL2 n τ u), hpullT,
    permutationL2_ae n τ (configurationTranslation n a u), hpullP] with Y hT hTP hP hPT
  rw [hT,hTP,hP,hPT]
  congr 1
  funext i
  simp only [coordinatePermutation_apply, configurationShift]

theorem configurationTranslation_symmetrizer (n : ℕ) (a : Spatial.EuclideanSpace3) (u : AmbientSector n) :
    configurationTranslation n a (symmetrizer n u) = symmetrizer n (configurationTranslation n a u) := by
  rw [symmetrizer_apply, map_smul, map_sum, symmetrizer_apply]
  simp_rw [configurationTranslation_permutation]

/-- Exact source-normalized occupation kernel transport in physical coordinates. -/
theorem configurationTranslation_occupationKernel {J : Type*} (b : HilbertBasis J ℂ OneBoson)
    (n : ℕ) (m : OccupationSectorIndex J n) (a : Spatial.EuclideanSpace3) :
    configurationTranslation n a (occupationKernelVector b n m) =
      occupationKernelVector (unitaryImageBasis b (oneBosonTranslation a)) n m := by
  unfold occupationKernelVector
  rw [map_smul, configurationTranslation_symmetrizer, configurationTranslation_rawTensor]
  simp only [unitaryImageBasis_apply]

private theorem configurationTranslation_kernelFixed (n : ℕ) (a : Spatial.EuclideanSpace3)
    (u : kernelFixed (E := ℂ) n) : configurationTranslation n a u.val ∈ kernelFixed (E := ℂ) n := by
  apply (ordinaryKernelFixed_iff n _).mpr
  have hu : ∀ τ, permutationL2 n τ u.val = u.val := (ordinaryKernelFixed_iff n u.val).mp u.property
  change ∀ τ, permutationL2 n τ (configurationTranslation n a u.val) = configurationTranslation n a u.val
  intro τ
  rw [← configurationTranslation_permutation, hu τ]

private def kernelConfigurationTranslation (n : ℕ) (a : Spatial.EuclideanSpace3) :
    kernelFixed (E := ℂ) n →ₗᵢ[ℂ] kernelFixed (E := ℂ) n where
  toFun u := ⟨configurationTranslation n a u.val, configurationTranslation_kernelFixed n a u⟩
  map_add' u v := Subtype.ext ((configurationTranslation n a).map_add u.val v.val)
  map_smul' c u := Subtype.ext ((configurationTranslation n a).map_smul c u.val)
  norm_map' u := (configurationTranslation n a).norm_map u.val

private def kernelConfigurationTranslationUnitary (n : ℕ) (a : Spatial.EuclideanSpace3) :
    kernelFixed (E := ℂ) n ≃ₗᵢ[ℂ] kernelFixed (E := ℂ) n :=
  LinearIsometryEquiv.ofSurjective (kernelConfigurationTranslation n a) (fun u =>
    ⟨kernelConfigurationTranslation n (-a) u, by
      apply Subtype.ext
      change configurationTranslation n a (configurationTranslation n (-a) u.val) = u.val
      rw [configurationTranslation_add, add_neg_cancel, configurationTranslation_zero]⟩)

/-- Actual simultaneous translation on the original symmetric sector,
including the project's scalar-vacuum equivalence at n=0. -/
def sectorTranslation (n : ℕ) (a : Spatial.EuclideanSpace3) : Sector n ≃ₗᵢ[ℂ] Sector n :=
  ((ordinarySectorKernel n).trans (kernelConfigurationTranslationUnitary n a)).trans (ordinarySectorKernel n).symm

theorem sectorTranslation_kernel (n : ℕ) (a : Spatial.EuclideanSpace3) (u : Sector n) :
    (ordinarySectorKernel n (sectorTranslation n a u) : AmbientSector n) =
      configurationTranslation n a (ordinarySectorKernel n u) := by
  exact congrArg Subtype.val ((ordinarySectorKernel n).apply_symm_apply _)

theorem sectorTranslation_occupation {J : Type*} (b : HilbertBasis J ℂ OneBoson)
    (n : ℕ) (m : OccupationSectorIndex J n) (a : Spatial.EuclideanSpace3) :
    sectorTranslation n a (occupationSectorVector b n m) =
      occupationSectorVector (unitaryImageBasis b (oneBosonTranslation a)) n m := by
  apply (ordinarySectorKernel n).injective
  apply Subtype.ext
  rw [sectorTranslation_kernel, occupationSectorVector_kernel,
    occupationSectorVector_kernel, configurationTranslation_occupationKernel]

/-- The induced translation on the original Fock carrier. Its physical
sector action below proves that the auxiliary mode basis has no effect. -/
def fockTranslation {J : Type*} (b : HilbertBasis J ℂ OneBoson) (a : Spatial.EuclideanSpace3) :
    BosonicFockSpace ≃ₗᵢ[ℂ] BosonicFockSpace := secondQuantization b (oneBosonTranslation a)

theorem fockTranslation_sector {J : Type*} (b : HilbertBasis J ℂ OneBoson)
    (a : Spatial.EuclideanSpace3) (u : BosonicFockSpace) (n : ℕ) :
    fockTranslation b a u n = sectorTranslation n a (u n) := by
  have hz : fockTranslation b a u n - sectorTranslation n a (u n) = 0 := by
    apply occupationSectorVector_total (unitaryImageBasis b (oneBosonTranslation a)) n
    intro m
    rw [inner_sub_right]
    have hL := occupation_coordinate_sector (unitaryImageBasis b (oneBosonTranslation a)) n m (fockTranslation b a u)
    change (occupationFockHilbertBasis (unitaryImageBasis b (oneBosonTranslation a))).repr
      (secondQuantization b (oneBosonTranslation a) u) m.val = _ at hL
    rw [secondQuantization_coordinates, occupation_coordinate_sector b n m u] at hL
    have hR := (sectorTranslation n a).inner_map_map (occupationSectorVector b n m) (u n)
    rw [sectorTranslation_occupation] at hR
    exact sub_eq_zero.mpr (hL.symm.trans hR.symm)
  exact sub_eq_zero.mp hz

/-- The literal simultaneous-shift representative identity. -/
theorem fockTranslation_kernel_ae {J : Type*} (b : HilbertBasis J ℂ OneBoson)
    (a : Spatial.EuclideanSpace3) (u : BosonicFockSpace) (n : ℕ) :
    (ordinarySectorKernel n (fockTranslation b a u n) : AmbientSector n) =ᵐ[sectorMeasure n]
      fun Y => (ordinarySectorKernel n (u n) : AmbientSector n) (configurationShift n a Y) := by
  rw [fockTranslation_sector, sectorTranslation_kernel]
  exact configurationTranslation_ae n a _

/-- Strong continuity on the actual configuration L² classes, by the existing
continuous measure-preserving composition theorem. -/
theorem configurationTranslation_continuous (n : ℕ) (u : AmbientSector n) :
    Continuous (fun a : Spatial.EuclideanSpace3 => configurationTranslation n a u) := by
  let : IsLocallyFiniteMeasure (sectorMeasure n) := by
    change IsLocallyFiniteMeasure (volume : Measure (Coordinates n))
    infer_instance
  let family : C(Spatial.EuclideanSpace3, C(Coordinates n, Coordinates n)) :=
    ContinuousMap.curry ⟨fun p => configurationShift n p.1 p.2, by
      apply continuous_pi
      intro i
      change Continuous (fun p : Spatial.EuclideanSpace3 × Coordinates n => p.2 i - p.1)
      exact ((continuous_apply i).comp continuous_snd).sub continuous_fst⟩
  exact continuous_const.compMeasurePreservingLp family.continuous
    (fun a => configurationShift_preserving n a) ENNReal.ofNat_ne_top

/-- The original symmetric sector topology is preserved, including the vacuum. -/
theorem sectorTranslation_continuous (n : ℕ) (u : Sector n) :
    Continuous (fun a : Spatial.EuclideanSpace3 => sectorTranslation n a u) := by
  have hc : Continuous (fun a : Spatial.EuclideanSpace3 =>
      (⟨configurationTranslation n a (ordinarySectorKernel n u),
        configurationTranslation_kernelFixed n a (ordinarySectorKernel n u)⟩ : kernelFixed (E := ℂ) n)) :=
    (configurationTranslation_continuous n (ordinarySectorKernel n u)).subtype_mk _
  exact (ordinarySectorKernel n).symm.continuous.comp hc

private theorem fockTranslation_occupation_continuous {J : Type*} (b : HilbertBasis J ℂ OneBoson)
    (m : J →₀ ℕ) : Continuous (fun a : Spatial.EuclideanSpace3 => fockTranslation b a (occupationFockVector b m)) := by
  let r := m.sum (fun _ k => k)
  let v := occupationSectorVector b r ⟨m,rfl⟩
  have heq (a : Spatial.EuclideanSpace3) : fockTranslation b a (occupationFockVector b m) =
      lp.single 2 r (sectorTranslation r a v) := by
    change secondQuantization b (oneBosonTranslation a) (occupationFockVector b m) = _
    rw [secondQuantization_occupation, occupationFockVector_at_sector
      (unitaryImageBasis b (oneBosonTranslation a)) r ⟨m,rfl⟩]
    rw [sectorTranslation_occupation]
  have h := (lp.singleContinuousLinearMap (𝕜 := ℂ) (E := Sector) (p := 2) r).continuous.comp
    (sectorTranslation_continuous r v)
  change Continuous (fun a : Spatial.EuclideanSpace3 => lp.single 2 r (sectorTranslation r a v)) at h
  simpa only [← heq] using h

private theorem fockTranslation_span_continuous {J : Type*} (b : HilbertBasis J ℂ OneBoson)
    (u : BosonicFockSpace) (hu : u ∈ Submodule.span ℂ (Set.range (occupationFockVector b))) :
    Continuous (fun a : Spatial.EuclideanSpace3 => fockTranslation b a u) := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m,rfl⟩ := hx
    exact fockTranslation_occupation_continuous b m
  | zero => simp only [map_zero]; exact continuous_const
  | add x y hx hy ihx ihy => simpa only [map_add] using ihx.fun_add ihy
  | smul c x hx ih => simpa only [map_smul] using ih.fun_const_smul c

/-- Strong continuity on the whole original Fock space, extended from its
existing occupation core by uniform isometry bounds. -/
theorem fockTranslation_strong_continuous {J : Type*} (b : HilbertBasis J ℂ OneBoson)
    (u : BosonicFockSpace) : Continuous (fun a : Spatial.EuclideanSpace3 => fockTranslation b a u) := by
  have hd : Dense (Submodule.span ℂ (Set.range (occupationFockVector b)) : Set BosonicFockSpace) := by
    have he : occupationFockVector b = (occupationFockHilbertBasis b : (J →₀ ℕ) → BosonicFockSpace) :=
      funext (fun m => (occupationFockHilbertBasis_apply b m).symm)
    rw [he, Submodule.dense_iff_topologicalClosure_eq_top]
    exact (occupationFockHilbertBasis b).dense_span
  apply continuous_iff_continuousAt.mpr
  intro a₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨v,hv,huv⟩ := hd.exists_dist_lt u (by linarith : 0 < ε/4)
  obtain ⟨δ,hδ,hδv⟩ := Metric.continuousAt_iff.mp (fockTranslation_span_continuous b v hv).continuousAt
    (ε/2) (by linarith)
  refine ⟨δ,hδ,?_⟩
  intro a ha
  have hmid := hδv ha
  have h₁ := dist_triangle (fockTranslation b a u) (fockTranslation b a v) (fockTranslation b a₀ u)
  have h₂ := dist_triangle (fockTranslation b a v) (fockTranslation b a₀ v) (fockTranslation b a₀ u)
  rw [(fockTranslation b a).isometry.dist_eq] at h₁
  rw [(fockTranslation b a₀).isometry.dist_eq, dist_comm v u] at h₂
  linarith

@[simp] theorem fockTranslation_zero {J : Type*} (b : HilbertBasis J ℂ OneBoson) :
    fockTranslation b 0 = LinearIsometryEquiv.refl ℂ BosonicFockSpace := by
  have h : oneBosonTranslation 0 = LinearIsometryEquiv.refl ℂ OneBoson := by
    apply LinearIsometryEquiv.ext
    intro f
    exact StrongCoupling.Analysis.Sobolev.lpTranslation_zero 2 f
  change secondQuantization b (oneBosonTranslation 0) = _
  rw [h, secondQuantization_refl]

theorem fockTranslation_add {J : Type*} (b : HilbertBasis J ℂ OneBoson)
    (a d : Spatial.EuclideanSpace3) (u : BosonicFockSpace) :
    fockTranslation b a (fockTranslation b d u) = fockTranslation b (a+d) u := by
  have h : oneBosonTranslation (a+d) = (oneBosonTranslation d).trans (oneBosonTranslation a) := by
    apply LinearIsometryEquiv.ext
    intro f
    exact (StrongCoupling.Analysis.Sobolev.lpTranslation_add 2 a d f).symm
  change secondQuantization b (oneBosonTranslation a) (secondQuantization b (oneBosonTranslation d) u) =
    secondQuantization b (oneBosonTranslation (a+d)) u
  rw [h, secondQuantization_trans]
  rfl

end Spatial.Bosons

end
end
