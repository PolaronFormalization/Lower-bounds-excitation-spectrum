import Mathlib.Analysis.Normed.Lp.lpHolder
import ExcitationLowerBound.Ground.Displacement.PekarResidualElectronGap
import ExcitationLowerBound.Ground.Displacement.PhysicalEnergyWindowKinetic
import StrongCoupling.Analysis.Sobolev.Mollification
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Classical.Electron.EnergySpace
import StrongCoupling.Classical.Electron.GroundState
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Basic

/-!
# Physical Electron Excitation Decay
-/

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
variable {R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]

/-- Actual product embedding of the scalar electron state into original
Bochner electron space, linear in the unchanged residual Hilbert vector. -/
def electronGroundProductLift (φ : Spatial.OnePhonon) :
    R →L[ℂ] Lp R 2 (volume : Measure Spatial.EuclideanSpace3) :=
  (ContinuousLinearMap.compLpL₂ 2 volume
    ((ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] R →L[ℂ] R).flip)).flip φ

@[simp] theorem electronGroundProductLift_apply (φ : Spatial.OnePhonon) (z : R) :
    electronGroundProductLift φ z = residualElectronBasisLift z φ := rfl

theorem electronGroundProductLift_inner (φ : Spatial.OnePhonon)
    (hm : ‖φ‖ ^ 2 = 1) (z w : R) :
    inner ℂ (electronGroundProductLift φ z) (electronGroundProductLift φ w) = inner ℂ z w := by
  rw [electronGroundProductLift_apply, electronGroundProductLift_apply,
    residualElectronBasisLift_inner, inner_self_eq_norm_sq_to_K]
  have hn : ‖φ‖ = 1 := by nlinarith [norm_nonneg φ]
  rw [hn]
  norm_num

theorem electronGroundProductLift_adjoint_lift (φ : Spatial.OnePhonon)
    (hm : ‖φ‖ ^ 2 = 1) (z : R) :
    (electronGroundProductLift φ).adjoint (electronGroundProductLift φ z) = z := by
  apply ext_inner_left ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right, electronGroundProductLift_inner φ hm]

/-- The original electron ground-state orthogonal complement projection.
It acts on the full original Bochner space, without an H1 premise. -/
def physicalElectronExcitationProjection (φ : Spatial.OnePhonon) :
    Lp R 2 (volume : Measure Spatial.EuclideanSpace3) →L[ℂ]
      Lp R 2 (volume : Measure Spatial.EuclideanSpace3) :=
  ContinuousLinearMap.id ℂ _ - (electronGroundProductLift (R := R) φ).comp (electronGroundProductLift (R := R) φ).adjoint

@[simp] theorem physicalElectronExcitationProjection_apply (φ : Spatial.OnePhonon)
    (U : Lp R 2 (volume : Measure Spatial.EuclideanSpace3)) :
    physicalElectronExcitationProjection φ U = U -
      electronGroundProductLift φ ((electronGroundProductLift φ).adjoint U) := rfl

theorem physicalElectronExcitationProjection_orthogonal (φ : Spatial.OnePhonon)
    (hm : ‖φ‖ ^ 2 = 1) (U : Lp R 2 (volume : Measure Spatial.EuclideanSpace3)) (z : R) :
    inner ℂ (residualElectronBasisLift z φ) (physicalElectronExcitationProjection φ U) = 0 := by
  rw [physicalElectronExcitationProjection_apply, inner_sub_right,
    ← electronGroundProductLift_apply, electronGroundProductLift_inner φ hm,
    ← ContinuousLinearMap.adjoint_inner_right, sub_self]

theorem physicalElectronExcitationProjection_idempotent (φ : Spatial.OnePhonon)
    (hm : ‖φ‖ ^ 2 = 1) (U : Lp R 2 (volume : Measure Spatial.EuclideanSpace3)) :
    physicalElectronExcitationProjection φ (physicalElectronExcitationProjection φ U) =
      physicalElectronExcitationProjection φ U := by
  rw [physicalElectronExcitationProjection_apply]
  have hz : (electronGroundProductLift φ).adjoint (physicalElectronExcitationProjection φ U) = 0 := by
    apply ext_inner_left ℂ
    intro z
    rw [inner_zero_right, ContinuousLinearMap.adjoint_inner_right, electronGroundProductLift_apply]
    exact physicalElectronExcitationProjection_orthogonal φ hm U z
  rw [hz, map_zero, sub_zero]

end Spatial.Analysis

end
end

section

noncomputable section
open scoped InnerProductSpace
namespace Spatial.Analysis

private theorem electronSesq_add_right (u : StrongCoupling.Analysis.Sobolev.WeakSpace 1) hm he
    (h k z : StrongCoupling.Analysis.Sobolev.WeakSpace 1) :
    StrongCoupling.Pekar.electronSesq u hm he h (k + z) = StrongCoupling.Pekar.electronSesq u hm he h k +
      StrongCoupling.Pekar.electronSesq u hm he h z := by
  rw [← StrongCoupling.Pekar.electronSesq_conj_symm, StrongCoupling.Pekar.electronSesq_add_left, star_add,
    StrongCoupling.Pekar.electronSesq_conj_symm, StrongCoupling.Pekar.electronSesq_conj_symm]

private theorem electronSesq_smul_right (u : StrongCoupling.Analysis.Sobolev.WeakSpace 1) hm he
    (h k : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (c : ℂ) :
    StrongCoupling.Pekar.electronSesq u hm he h (c • k) = c * StrongCoupling.Pekar.electronSesq u hm he h k := by
  rw [← StrongCoupling.Pekar.electronSesq_conj_symm, StrongCoupling.Pekar.electronSesq_smul_left, star_mul, star_star,
    StrongCoupling.Pekar.electronSesq_conj_symm, mul_comm]

private theorem electronSesq_re_symm (u : StrongCoupling.Analysis.Sobolev.WeakSpace 1) hm he
    (h k : StrongCoupling.Analysis.Sobolev.WeakSpace 1) :
    (StrongCoupling.Pekar.electronSesq u hm he h k).re = (StrongCoupling.Pekar.electronSesq u hm he k h).re := by
  have h := congrArg Complex.re (StrongCoupling.Pekar.electronSesq_conj_symm u hm he h k)
  exact h.symm

private def electronRealBilin (u : StrongCoupling.Analysis.Sobolev.WeakSpace 1)
    (hm : ‖u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖ ^ 2 = 1)
    (he : StrongCoupling.Pekar.electronEnergy u = StrongCoupling.Pekar.massEnergy 1) :
    LinearMap.BilinForm ℝ (StrongCoupling.Analysis.Sobolev.WeakSpace 1) :=
  LinearMap.mk₂ ℝ (fun h k => (StrongCoupling.Pekar.electronSesq u hm he h k).re)
    (by intro h k z; rw [StrongCoupling.Pekar.electronSesq_add_left, Complex.add_re])
    (by
      intro c h k
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), StrongCoupling.Pekar.electronSesq_smul_left]
      simp [Complex.mul_re])
    (by intro h k z; rw [electronSesq_add_right, Complex.add_re])
    (by
      intro c h k
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), electronSesq_smul_right]
      simp [Complex.mul_re])

private theorem electronRealBilin_null (u : StrongCoupling.Analysis.Sobolev.WeakSpace 1) hm he
    (z h : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (hz : StrongCoupling.Pekar.electronForm u z = 0) :
    (StrongCoupling.Pekar.electronSesq u hm he z h).re = 0 := by
  let B := electronRealBilin u hm he
  have hpos : ∀ v, 0 ≤ B v v := by
    intro v
    change 0 ≤ (StrongCoupling.Pekar.electronSesq u hm he v v).re
    rw [StrongCoupling.Pekar.electronSesq_re_self]
    exact StrongCoupling.Pekar.electronForm_nonneg u hm he v
  have hsym : LinearMap.IsSymm B := ⟨fun x y => electronSesq_re_symm u hm he x y⟩
  have hsq := B.apply_sq_le_of_symm hpos hsym z h
  change (StrongCoupling.Pekar.electronSesq u hm he z h).re ^ 2 ≤
    (StrongCoupling.Pekar.electronSesq u hm he z z).re * (StrongCoupling.Pekar.electronSesq u hm he h h).re at hsq
  rw [StrongCoupling.Pekar.electronSesq_re_self, hz, zero_mul] at hsq
  nlinarith only [hsq, sq_nonneg (StrongCoupling.Pekar.electronSesq u hm he z h).re]

/-- The original scalar electron projection, bounded on the actual H1 graph. -/
def pekarElectronExcitationH1 (u : StrongCoupling.Analysis.Sobolev.WeakSpace 1) :
    StrongCoupling.Analysis.Sobolev.WeakSpace 1 →L[ℂ] StrongCoupling.Analysis.Sobolev.WeakSpace 1 :=
  ContinuousLinearMap.id ℂ _ -
    (((innerSL ℂ (u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))).comp
      (StrongCoupling.Analysis.Sobolev.coordinate 1 (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))).smulRight u)

@[simp] theorem pekarElectronExcitationH1_apply (u h : StrongCoupling.Analysis.Sobolev.WeakSpace 1) :
    pekarElectronExcitationH1 u h = h -
      inner ℂ (u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) (h.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) • u := rfl

theorem pekarElectronExcitationH1_orthogonal (u : StrongCoupling.Analysis.Sobolev.WeakSpace 1)
    (hm : ‖u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖ ^ 2 = 1) (h : StrongCoupling.Analysis.Sobolev.WeakSpace 1) :
    inner ℂ ((pekarElectronExcitationH1 u h).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
      (u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = 0 := by
  change inner ℂ (h.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) -
    inner ℂ (u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) (h.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) •
      u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) (u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = 0
  have hn : ‖u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖ = 1 := by nlinarith [norm_nonneg (u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))]
  rw [inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K, hn]
  norm_num [inner_conj_symm]

/-- Exact removal of the ground-state component preserves the actual form. -/
theorem pekarElectronExcitationH1_form (u : StrongCoupling.Analysis.Sobolev.WeakSpace 1)
    (hm : ‖u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖ ^ 2 = 1)
    (he : StrongCoupling.Pekar.electronEnergy u = StrongCoupling.Pekar.massEnergy 1)
    (h : StrongCoupling.Analysis.Sobolev.WeakSpace 1) :
    StrongCoupling.Pekar.electronForm u (pekarElectronExcitationH1 u h) = StrongCoupling.Pekar.electronForm u h := by
  let c := inner ℂ (u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) (h.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
  let z := (-c) • u
  have hz : StrongCoupling.Pekar.electronForm u z = 0 := by
    rw [← StrongCoupling.Pekar.electronSesq_re_self u hm he]
    change (StrongCoupling.Pekar.electronSesq u hm he ((-c) • u) ((-c) • u)).re = 0
    rw [StrongCoupling.Pekar.electronSesq_smul_left, electronSesq_smul_right,
      StrongCoupling.Pekar.electronSesq_self, StrongCoupling.Pekar.electronForm_self u hm he]
    simp
  have hcross := electronRealBilin_null u hm he z h hz
  have hcross' := (electronSesq_re_symm u hm he h z).trans hcross
  have heq : pekarElectronExcitationH1 u h = h + z := by
    rw [pekarElectronExcitationH1_apply]
    simp only [z, neg_smul, sub_eq_add_neg, c]
  rw [heq, ← StrongCoupling.Pekar.electronSesq_re_self u hm he, StrongCoupling.Pekar.electronSesq_add_left,
    electronSesq_add_right, electronSesq_add_right]
  simp only [Complex.add_re, hcross, hcross', StrongCoupling.Pekar.electronSesq_re_self, hz, add_zero]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
variable {I R : Type*} [Countable I] [NormedAddCommGroup R]
  [InnerProductSpace ℂ R] [CompleteSpace R]

/-- Apply the actual bounded scalar H1 projection to the constructed
square-summable coordinates. -/
def pekarResidualExcitationCoordinates (u : StrongCoupling.Analysis.Sobolev.WeakSpace 1)
    (v : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2 :=
  lp.mapCLM 2 (fun _ => pekarElectronExcitationH1 u)
    (K := ‖pekarElectronExcitationH1 u‖) (ContinuousLinearMap.opNorm_nonneg _) (fun _ => le_rfl) v

@[simp] theorem pekarResidualExcitationCoordinates_apply (u : StrongCoupling.Analysis.Sobolev.WeakSpace 1)
    (v : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) (i : I) :
    pekarResidualExcitationCoordinates u v i = pekarElectronExcitationH1 u (v i) := rfl

/-- The actual weak H1 graph of the projected state is constructed, not
assumed as a domain packet. -/
def pekarPhysicalElectronProjectedGraph (b : HilbertBasis I ℂ R)
    (u : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (G : ResidualElectronSobolevSpace R) : ResidualElectronSobolevSpace R :=
  ⟨WithLp.toLp 2 (fun β => pekarResidualGraphComponent b.orthonormal
      (pekarResidualExcitationCoordinates u (residualElectronGraphCoordinates b G)) β),
    (mem_residualElectronSobolevGraph _).mpr
      ((residualElectronWeakGraph_iff_coordinates b _).mpr ⟨_, fun _ => rfl⟩)⟩

private theorem residualElectronBasisCoefficient_groundLift (z w : R) (φ : Spatial.OnePhonon) :
    residualElectronBasisCoefficient z (electronGroundProductLift φ w) = inner ℂ z w • φ := by
  apply Lp.ext
  filter_upwards [(innerSL ℂ z).coeFn_compLpL (electronGroundProductLift φ w),
    residualElectronBasisLift_ae w φ, Lp.coeFn_smul (inner ℂ z w) φ] with x hc hl hs
  change residualElectronBasisCoefficient z (electronGroundProductLift φ w) x = _ at hc
  rw [hc, electronGroundProductLift_apply, hl, hs, Pi.smul_apply, innerSL_apply_apply, inner_smul_right]
  change φ x * inner ℂ z w = inner ℂ z w * φ x
  exact mul_comm _ _

omit [CompleteSpace R] in
private theorem residualElectronBasisCoefficient_injective (b : HilbertBasis I ℂ R)
    (U V : Lp R 2 (volume : Measure Spatial.EuclideanSpace3))
    (h : ∀ i, residualElectronBasisCoefficient (b i) U = residualElectronBasisCoefficient (b i) V) : U = V := by
  apply Lp.ext
  have ha : ∀ᵐ x ∂volume, ∀ i, inner ℂ (b i) (U x) = inner ℂ (b i) (V x) := by
    apply ae_all_iff.mpr
    intro i
    have hu := (innerSL ℂ (b i)).coeFn_compLpL U
    have hv := (innerSL ℂ (b i)).coeFn_compLpL V
    change residualElectronBasisCoefficient (b i) U =ᵐ[volume] _ at hu
    change residualElectronBasisCoefficient (b i) V =ᵐ[volume] _ at hv
    rw [h i] at hu
    exact hu.symm.trans hv
  filter_upwards [ha] with x hx
  apply b.repr.injective
  apply lp.ext
  funext i
  simpa only [HilbertBasis.repr_apply_apply] using hx i

/-- Native L2 projection agrees with the zeroth component of the genuine
projected weak graph. -/
theorem pekarPhysicalElectronProjectedGraph_value (b : HilbertBasis I ℂ R)
    (u : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (G : ResidualElectronSobolevSpace R) :
    (pekarPhysicalElectronProjectedGraph b u G).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) =
      physicalElectronExcitationProjection (u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
        (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) := by
  apply residualElectronBasisCoefficient_injective b
  intro i
  have hnew := residualElectronBasisCoefficient_coordinateIsometry b
    (pekarResidualSobolevCoordinates
      (pekarResidualExcitationCoordinates u (residualElectronGraphCoordinates b G))
      (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) i
  have hold := residualElectronBasisCoefficient_coordinateIsometry b
    (pekarResidualSobolevCoordinates (residualElectronGraphCoordinates b G)
      (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) i
  change residualElectronBasisCoefficient (b i)
    (pekarResidualGraphComponent b.orthonormal (residualElectronGraphCoordinates b G)
      (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = _ at hold
  rw [residualElectronGraphCoordinates_component] at hold
  change residualElectronBasisCoefficient (b i)
    (pekarResidualGraphComponent b.orthonormal
      (pekarResidualExcitationCoordinates u (residualElectronGraphCoordinates b G))
      (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = _ at hnew
  change residualElectronBasisCoefficient (b i)
    (pekarResidualGraphComponent b.orthonormal
      (pekarResidualExcitationCoordinates u (residualElectronGraphCoordinates b G))
      (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = _
  rw [hnew, physicalElectronExcitationProjection_apply, map_sub,
    residualElectronBasisCoefficient_groundLift,
    ContinuousLinearMap.adjoint_inner_right, electronGroundProductLift_apply,
    residualElectronBasisCoefficient_pairing, hold]
  rfl

/-- Exact source form splitting on the original physical weak graph. -/
theorem pekarPhysicalElectronProjectedGraph_form (b : HilbertBasis I ℂ R)
    (u : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (hm : ‖u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖ ^ 2 = 1)
    (he : StrongCoupling.Pekar.electronEnergy u = StrongCoupling.Pekar.massEnergy 1) (G : ResidualElectronSobolevSpace R) :
    pekarPhysicalElectronForm b u (pekarPhysicalElectronProjectedGraph b u G) =
      pekarPhysicalElectronForm b u G := by
  have hc : residualElectronGraphCoordinates b (pekarPhysicalElectronProjectedGraph b u G) =
      pekarResidualExcitationCoordinates u (residualElectronGraphCoordinates b G) := by
    apply lp.ext
    funext i
    apply Subtype.ext
    apply WithLp.ofLp_injective 2
    funext β
    have h := residualElectronBasisCoefficient_coordinateIsometry b
      (pekarResidualSobolevCoordinates (residualElectronGraphCoordinates b
        (pekarPhysicalElectronProjectedGraph b u G)) β) i
    change residualElectronBasisCoefficient (b i)
      (pekarResidualGraphComponent b.orthonormal _ β) = _ at h
    rw [residualElectronGraphCoordinates_component] at h
    exact h.symm.trans (residualElectronBasisCoefficient_coordinateIsometry b
      (pekarResidualSobolevCoordinates (pekarResidualExcitationCoordinates u
        (residualElectronGraphCoordinates b G)) β) i)
  rw [pekarPhysicalElectronForm_eq_coordinates, hc, pekarPhysicalElectronForm_eq_coordinates]
  have heach (i : I) : StrongCoupling.Pekar.electronForm u
      (pekarResidualExcitationCoordinates u (residualElectronGraphCoordinates b G) i) =
      StrongCoupling.Pekar.electronForm u (residualElectronGraphCoordinates b G i) := by
    rw [pekarResidualExcitationCoordinates_apply]
    exact pekarElectronExcitationH1_form u hm he _
  have hs : HasSum (fun i => StrongCoupling.Pekar.electronForm u
      (pekarResidualExcitationCoordinates u (residualElectronGraphCoordinates b G) i))
      (pekarResidualElectronForm u (residualElectronGraphCoordinates b G)) :=
    (pekarResidualElectronForm_hasSum u (residualElectronGraphCoordinates b G)).congr_fun heach
  exact (pekarResidualElectronForm_hasSum u
    (pekarResidualExcitationCoordinates u (residualElectronGraphCoordinates b G))).unique hs

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace ContDiff
namespace Spatial.Analysis

/-- The actual full-space electron excitation projection preserves the weak
H1 graph, and the original form satisfies a[Qw]=a[w]>=gamma ||Qw||^2.
The positive spectral constant is derived before the state and residual basis. -/
theorem exists_pekarPhysicalElectronExcitation_gap (u : StrongCoupling.Analysis.Sobolev.WeakSpace 1)
    (hm : ‖u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖ ^ 2 = 1)
    (he : StrongCoupling.Pekar.electronEnergy u = StrongCoupling.Pekar.massEnergy 1)
    (r : Spatial.EuclideanSpace3 → ℝ) (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (hu : u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ))) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ {I R : Type*} [Countable I] [NormedAddCommGroup R]
      [InnerProductSpace ℂ R] [CompleteSpace R] (b : HilbertBasis I ℂ R)
      (G : ResidualElectronSobolevSpace R),
      γ * ‖physicalElectronExcitationProjection (u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
        (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))‖ ^ 2 ≤ pekarPhysicalElectronForm b u G := by
  obtain ⟨γ, hγ, hgap⟩ := exists_pekarPhysicalElectronForm_gap u hm he r hr hpos hu
  refine ⟨γ, hγ, ?_⟩
  intro I R _ _ _ _ b G
  have ho (z : R) : inner ℂ (residualElectronBasisLift z (u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)))
      ((pekarPhysicalElectronProjectedGraph b u G).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = 0 := by
    rw [pekarPhysicalElectronProjectedGraph_value]
    exact physicalElectronExcitationProjection_orthogonal _ hm _ z
  have h := hgap b (pekarPhysicalElectronProjectedGraph b u G) ho
  rw [pekarPhysicalElectronProjectedGraph_value, pekarPhysicalElectronProjectedGraph_form b u hm he G] at h
  exact h

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

def physicalElectronExcitationDecayConstant (D C₁ : ℝ) : ℝ :=
  |D| + physicalShiftedInteractionDecayConstant
    (physicalEnergyWindowKineticConstant (StrongCoupling.Pekar.massEnergy 1) D) C₁ StrongCoupling.Pekar.centeredField + 1

theorem physicalElectronExcitationDecayConstant_pos (D C₁ : ℝ) (hC : 0 ≤ C₁) :
    0 < physicalElectronExcitationDecayConstant D C₁ := by
  unfold physicalElectronExcitationDecayConstant physicalShiftedInteractionDecayConstant
    physicalSingularInteractionDecayConstant physicalEnergyWindowKineticConstant
  positivity

/-- Original physical energy and number-half hypotheses imply the actual
full-space electron excitation-form rate, with a fixed uniform constant. -/
theorem physicalElectronExcitation_decay {I : Type*} [Countable I]
    (b : HilbertBasis I ℂ BosonicFockSpace) (D C₁ α : ℝ) (hC : 0 ≤ C₁) (ha : 1 ≤ α)
    (u : FreeFormDomain) (hunit : ‖u.val‖ ^ 2 = 1)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hG : G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) = u.val)
    (hgrad : residualElectronGradientNorm G =
      ‖freeMomentumModulus ⟨u.val, freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖)
    (henergy : (fullSpacePhysicalForm α ha
      (show freeFormOperator.domain from constantWeylFormInput ((α : ℂ) • StrongCoupling.Pekar.centeredField) u)
      (show freeFormOperator.domain from constantWeylFormInput ((α : ℂ) • StrongCoupling.Pekar.centeredField) u)).re ≤
      StrongCoupling.Pekar.massEnergy 1 + D * α⁻¹ ^ 2)
    (hmean : α⁻¹ ^ 2 * ‖physicalNumberPower (1 / 2) (uniformRootInput u)‖ ^ 2 ≤
      C₁ * densityObservableRate α) :
    pekarPhysicalElectronForm b StrongCoupling.Pekar.centeredMinimizer G ≤
      physicalElectronExcitationDecayConstant D C₁ * α ^ (-(1 : ℝ) / 29) := by
  let K := physicalEnergyWindowKineticConstant (StrongCoupling.Pekar.massEnergy 1) D
  let v := constantWeylFormInput ((α : ℂ) • StrongCoupling.Pekar.centeredField) u
  have hv : ‖v.val‖ ^ 2 = 1 := by
    change ‖fiberWeylUnitary (fun _ => (α : ℂ) • StrongCoupling.Pekar.centeredField) stronglyMeasurable_const u.val‖ ^ 2 = 1
    rw [LinearIsometryEquiv.norm_map, hunit]
  have hKv := physicalEnergyWindow_kinetic (StrongCoupling.Pekar.massEnergy 1) D α ha v hv henergy
  have hk : ‖freeMomentumModulus (freeFormMomentumModulusInput u)‖ ≤ K := by
    have he := constantWeylFreeInput_momentum_norm ((α : ℂ) • StrongCoupling.Pekar.centeredField) u
    change ‖freeMomentumModulus (freeFormMomentumModulusInput v)‖ =
      ‖freeMomentumModulus (freeFormMomentumModulusInput u)‖ at he
    exact he.symm.trans_le hKv
  have hshift := physicalShiftedInteraction_decay K C₁ α
    (physicalEnergyWindowKineticConstant_pos (StrongCoupling.Pekar.massEnergy 1) D).le hC ha StrongCoupling.Pekar.centeredField u hunit hk hmean
  have hcomplete := fullSpacePhysicalForm_pekar_completion b α ha u G hG hgrad
  rw [hunit, mul_one] at hcomplete
  have hpow : α⁻¹ ^ 2 ≤ α ^ (-(1 : ℝ) / 29) :=
    (inv_sq_le_densityObservableRate α ha).trans
      (Real.rpow_le_rpow_of_exponent_le ha (by norm_num))
  have hD : D * α⁻¹ ^ 2 ≤ |D| * α ^ (-(1 : ℝ) / 29) :=
    (mul_le_mul_of_nonneg_right (le_abs_self D) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hpow (abs_nonneg D))
  have hN : 0 ≤ α⁻¹ ^ 2 * ‖physicalNumberPower (1 / 2) (uniformRootInput u)‖ ^ 2 :=
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hneg := neg_le_abs (physicalShiftedInteraction α ha StrongCoupling.Pekar.centeredField u)
  have hrate : 0 ≤ α ^ (-(1 : ℝ) / 29) := Real.rpow_nonneg (by linarith) _
  unfold physicalElectronExcitationDecayConstant
  change pekarPhysicalElectronForm b StrongCoupling.Pekar.centeredMinimizer G ≤
    (|D| + physicalShiftedInteractionDecayConstant K C₁ StrongCoupling.Pekar.centeredField + 1) * α ^ (-(1 : ℝ) / 29)
  nlinarith only [hcomplete, henergy, hD, hN, hneg, hshift, hrate]

end Spatial.Analysis

end
end
