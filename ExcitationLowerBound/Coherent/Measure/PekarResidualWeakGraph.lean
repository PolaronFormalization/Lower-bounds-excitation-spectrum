import ExcitationLowerBound.Coherent.Measure.PekarResidualReconstruction
import StrongCoupling.Analysis.Sobolev.Embedding
import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Spatial.Analysis.L2Quotient

/-!
# Pekar Residual Weak Graph
-/

section

/-! The L² coordinate isometry required in each of the four residual electron
Sobolev graph components. The Hilbert sum is the existing mathlib construction. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace BigOperators Topology ENNReal
namespace Spatial.Analysis
variable {I R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]

def residualElectronBasisLift (e : R) :
    Spatial.OnePhonon →L[ℂ] Lp R 2 (volume : Measure Spatial.EuclideanSpace3) :=
  ((1 : ℂ →L[ℂ] ℂ).smulRight e).compLpL 2 volume

theorem residualElectronBasisLift_ae (e : R) (u : Spatial.OnePhonon) :
    residualElectronBasisLift e u =ᵐ[volume] fun x => u x • e :=
  ((1 : ℂ →L[ℂ] ℂ).smulRight e).coeFn_compLpL u

theorem residualElectronBasisLift_inner (e f : R) (u v : Spatial.OnePhonon) :
    ⟪residualElectronBasisLift e u,residualElectronBasisLift f v⟫_ℂ =
      ⟪e,f⟫_ℂ * ⟪u,v⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [residualElectronBasisLift_ae e u,residualElectronBasisLift_ae f v] with x hu hv
  rw [hu,hv,inner_smul_left,inner_smul_right]
  simp only [RCLike.inner_apply]
  ring

def residualElectronBasisIsometry (e : R) (he : ‖e‖=1) :
    Spatial.OnePhonon →ₗᵢ[ℂ] Lp R 2 (volume : Measure Spatial.EuclideanSpace3) where
  toLinearMap := (residualElectronBasisLift e).toLinearMap
  norm_map' u := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg u)).mp
    change ‖residualElectronBasisLift e u‖^2 = ‖u‖^2
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),norm_sq_eq_re_inner (𝕜 := ℂ),
      RCLike.re_eq_complex_re,residualElectronBasisLift_inner]
    have hee : ⟪e,e⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K,he]
      norm_num
    rw [hee,one_mul]

theorem residualElectronBasisIsometry_orthogonal {e : I → R} (he : Orthonormal ℂ e) :
    OrthogonalFamily ℂ (fun _ : I => Spatial.OnePhonon)
      (fun j => residualElectronBasisIsometry (e j) (he.norm_eq_one j)) := by
  intro i j hij u v
  change ⟪residualElectronBasisLift (e i) u,residualElectronBasisLift (e j) v⟫_ℂ=0
  rw [residualElectronBasisLift_inner,he.inner_eq_zero hij,zero_mul]

/-- No new completion is used: this is mathlib's orthogonal Hilbert-sum isometry. -/
def residualElectronCoordinateIsometry {e : I → R} (he : Orthonormal ℂ e) :
    lp (fun _ : I => Spatial.OnePhonon) 2 →ₗᵢ[ℂ]
      Lp R 2 (volume : Measure Spatial.EuclideanSpace3) :=
  (residualElectronBasisIsometry_orthogonal he).linearIsometry

theorem residualElectronCoordinateIsometry_hasSum {e : I → R} (he : Orthonormal ℂ e)
    (u : lp (fun _ : I => Spatial.OnePhonon) 2) :
    HasSum (fun j => residualElectronBasisLift (e j) (u j))
      (residualElectronCoordinateIsometry he u) :=
  (residualElectronBasisIsometry_orthogonal he).hasSum_linearIsometry u

private def residualElectronVectorLift (u : Spatial.OnePhonon) :
    R →L[ℂ] Lp R 2 (volume : Measure Spatial.EuclideanSpace3) :=
  (ContinuousLinearMap.compLpL₂ 2 volume
    ((ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] R →L[ℂ] R).flip)).flip u

omit [CompleteSpace R] in
private theorem residualElectronVectorLift_apply (u : Spatial.OnePhonon) (r : R) :
    residualElectronVectorLift u r = residualElectronBasisLift r u := rfl

/-- A complete residual basis gives all physical Bochner L² vectors, not a
proper coordinate subspace. Density uses only constant indicators and the basis. -/
theorem residualElectronCoordinateIsometry_surjective (b : HilbertBasis I ℂ R) :
    Function.Surjective (residualElectronCoordinateIsometry b.orthonormal) := by
  classical
  let T := residualElectronCoordinateIsometry b.orthonormal
  let C := LinearMap.range T.toLinearMap
  have hC : IsClosed (C : Set (Lp R 2 (volume : Measure Spatial.EuclideanSpace3))) :=
    T.isometry.isUniformInducing.isComplete_range.isClosed
  have hlift (u : Spatial.OnePhonon) (r : R) : residualElectronBasisLift r u ∈ C := by
    let L : R →L[ℂ] Lp R 2 (volume : Measure Spatial.EuclideanSpace3) := residualElectronVectorLift u
    let W := C.comap L.toLinearMap
    have hW : IsClosed (W : Set R) := hC.preimage L.continuous
    have hs : Submodule.span ℂ (Set.range b) ≤ W := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      change L (b j) ∈ C
      rw [residualElectronVectorLift_apply]
      refine ⟨lp.single 2 j u, ?_⟩
      exact (residualElectronBasisIsometry_orthogonal b.orthonormal).linearIsometry_apply_single u
    have ht := (Submodule.span ℂ (Set.range b)).topologicalClosure_minimal hs hW
    rw [b.dense_span] at ht
    have hr : r ∈ W := ht Submodule.mem_top
    exact hr
  intro U
  change U ∈ C
  refine Lp.induction (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (fun V => V ∈ C) ?_ ?_ hC U
  · intro r s hs hfinite
    rw [Lp.simpleFunc.coe_indicatorConst]
    have heq : indicatorConstLp 2 hs hfinite.ne r =
        residualElectronBasisLift r (indicatorConstLp 2 hs hfinite.ne (1:ℂ)) := by
      apply Lp.ext
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hfinite.ne) (c := r),
        residualElectronBasisLift_ae r (indicatorConstLp 2 hs hfinite.ne (1:ℂ)),
        indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hfinite.ne) (c := (1:ℂ))] with x hr hl hc
      rw [hr,hl,hc]
      by_cases hx : x ∈ s <;> simp [hx]
    rw [heq]
    exact hlift _ r
  · intro f g hf hg hdis hj hk
    exact C.add_mem hj hk

end Spatial.Analysis

end
end

section

/-! The four actual Bochner L² components and their distributional identities,
reconstructed from the original scalar weak Sobolev graph. -/
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace ENNReal Topology
namespace Spatial.Analysis
variable {I R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]

def pekarResidualSobolevCoordinates (u : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2)
    (β : StrongCoupling.Analysis.Sobolev.MultiIndex 1) : lp (fun _ : I => Spatial.OnePhonon) 2 :=
  ⟨fun j => (u j).val β, by
    apply (memℓp_gen_iff (show 0 < (2 : ℝ≥0∞).toReal by norm_num)).mpr
    have hs := (lp.memℓp u).summable (show 0 < (2 : ℝ≥0∞).toReal by norm_num)
    simp only [ENNReal.toReal_ofNat,Real.rpow_two] at hs ⊢
    exact hs.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j =>
      pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (u j).val β) 2)⟩

def pekarResidualGraphComponent {e : I → R} (he : Orthonormal ℂ e)
    (u : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) (β : StrongCoupling.Analysis.Sobolev.MultiIndex 1) :
    Lp R 2 (volume : Measure Spatial.EuclideanSpace3) :=
  residualElectronCoordinateIsometry he (pekarResidualSobolevCoordinates u β)

theorem pekarResidualGraphComponent_hasSum {e : I → R} (he : Orthonormal ℂ e)
    (u : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) (β : StrongCoupling.Analysis.Sobolev.MultiIndex 1) :
    HasSum (fun j => residualElectronBasisLift (e j) ((u j).val β))
      (pekarResidualGraphComponent he u β) :=
  residualElectronCoordinateIsometry_hasSum he (pekarResidualSobolevCoordinates u β)

theorem pekarResidualGraphComponent_norm_sq {e : I → R} (he : Orthonormal ℂ e)
    (u : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) (β : StrongCoupling.Analysis.Sobolev.MultiIndex 1) :
    ‖pekarResidualGraphComponent he u β‖^2 = ∑' j, ‖(u j).val β‖^2 := by
  change ‖residualElectronCoordinateIsometry he (pekarResidualSobolevCoordinates u β)‖^2 = _
  rw [(residualElectronCoordinateIsometry he).norm_map]
  have h := lp.norm_rpow_eq_tsum (show 0 < (2 : ℝ≥0∞).toReal by norm_num)
    (pekarResidualSobolevCoordinates u β)
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,pekarResidualSobolevCoordinates] using h

/-- Weak derivatives are tested against every residual vector and every
original compact scalar test, with the unchanged conjugate-first convention. -/
theorem pekarResidualGraphComponent_weak_identity {e : I → R} (he : Orthonormal ℂ e)
    (u : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2)
    (β : StrongCoupling.Analysis.Sobolev.MultiIndex 1) (φ : StrongCoupling.Analysis.Sobolev.Test) (r : R) :
    ⟪residualElectronBasisLift r (StrongCoupling.Analysis.Sobolev.Test.toLp 2 φ),
      pekarResidualGraphComponent he u β⟫_ℂ =
      (-1:ℂ)^β.degree * ⟪residualElectronBasisLift r
        (StrongCoupling.Analysis.Sobolev.Test.toLp 2 (StrongCoupling.Analysis.Sobolev.testDerivative β φ)),
        pekarResidualGraphComponent he u (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)⟫_ℂ := by
  have ha := (pekarResidualGraphComponent_hasSum he u β).mapL
    (innerSL ℂ (residualElectronBasisLift r (StrongCoupling.Analysis.Sobolev.Test.toLp 2 φ)))
  have hb := ((pekarResidualGraphComponent_hasSum he u (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)).mapL
    (innerSL ℂ (residualElectronBasisLift r
      (StrongCoupling.Analysis.Sobolev.Test.toLp 2 (StrongCoupling.Analysis.Sobolev.testDerivative β φ))))).mul_left ((-1:ℂ)^β.degree)
  have hterm (j : I) :
      ⟪residualElectronBasisLift r (StrongCoupling.Analysis.Sobolev.Test.toLp 2 φ),
        residualElectronBasisLift (e j) ((u j).val β)⟫_ℂ =
      (-1:ℂ)^β.degree * ⟪residualElectronBasisLift r
        (StrongCoupling.Analysis.Sobolev.Test.toLp 2 (StrongCoupling.Analysis.Sobolev.testDerivative β φ)),
        residualElectronBasisLift (e j) ((u j).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))⟫_ℂ := by
    rw [residualElectronBasisLift_inner,residualElectronBasisLift_inner,
      (StrongCoupling.Analysis.Sobolev.mem_weakGraph_iff (u j).val).mp (u j).property β φ]
    ring
  exact (ha.congr_fun (fun j => (hterm j).symm)).unique hb

/-- Parseval for the physical zeroth component is exactly the source mass. -/
theorem pekarResidualGraphComponent_mass {e : I → R} (he : Orthonormal ℂ e)
    (u : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) :
    ‖pekarResidualGraphComponent he u (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2 = pekarResidualMassSq u :=
  pekarResidualGraphComponent_norm_sq he u _

/-- Parseval for all three actual derivative components. -/
theorem pekarResidualGraphComponent_kinetic {e : I → R} (he : Orthonormal ℂ e)
    (u : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) :
    (∑ k : Fin 3, ‖pekarResidualGraphComponent he u (StrongCoupling.Analysis.Sobolev.firstIndex k)‖^2) =
      pekarResidualKineticEnergy u := by
  simp_rw [pekarResidualGraphComponent_norm_sq]
  unfold pekarResidualKineticEnergy StrongCoupling.Analysis.Sobolev.gradientNorm
  simp_rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  have hs (k : Fin 3) : Summable (fun j : I => ‖(u j).val (StrongCoupling.Analysis.Sobolev.firstIndex k)‖^2) := by
    have hc := lp.memℓp (pekarResidualSobolevCoordinates u (StrongCoupling.Analysis.Sobolev.firstIndex k))
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,pekarResidualSobolevCoordinates] using
      hc.summable (show 0 < (2 : ℝ≥0∞).toReal by norm_num)
  simp_rw [Fin.sum_univ_three]
  rw [((hs 0).add (hs 1)).tsum_add (hs 2),(hs 0).tsum_add (hs 1)]

/-- The actual scalar coefficient of a Bochner L² electron vector. -/
def residualElectronBasisCoefficient (e : R) :
    Lp R 2 (volume : Measure Spatial.EuclideanSpace3) →L[ℂ] Spatial.OnePhonon :=
  (innerSL ℂ e).compLpL 2 volume

theorem residualElectronBasisCoefficient_lift [DecidableEq I] (b : HilbertBasis I ℂ R)
    (i j : I) (u : Spatial.OnePhonon) :
    residualElectronBasisCoefficient (b i) (residualElectronBasisLift (b j) u) =
      if i=j then u else 0 := by
  classical
  apply Lp.ext
  filter_upwards [(innerSL ℂ (b i)).coeFn_compLpL (residualElectronBasisLift (b j) u),
    residualElectronBasisLift_ae (b j) u,
    Lp.coeFn_zero ℂ 2 (volume : Measure Spatial.EuclideanSpace3)] with x hp hl hz
  change residualElectronBasisCoefficient (b i) (residualElectronBasisLift (b j) u) x = _
  change residualElectronBasisCoefficient (b i) (residualElectronBasisLift (b j) u) x = _ at hp
  rw [hp,hl,innerSL_apply_apply,inner_smul_right,
    (orthonormal_iff_ite.mp b.orthonormal) i j]
  split_ifs with h
  · simp
  · simpa using hz.symm

theorem residualElectronBasisCoefficient_coordinateIsometry (b : HilbertBasis I ℂ R)
    (u : lp (fun _ : I => Spatial.OnePhonon) 2) (i : I) :
    residualElectronBasisCoefficient (b i) (residualElectronCoordinateIsometry b.orthonormal u) = u i := by
  classical
  have hs := (residualElectronCoordinateIsometry_hasSum b.orthonormal u).mapL
    (residualElectronBasisCoefficient (b i))
  have heach (j : I) : residualElectronBasisCoefficient (b i)
      (residualElectronBasisLift (b j) (u j)) = if j=i then u i else 0 := by
    rw [residualElectronBasisCoefficient_lift]
    by_cases h : j=i
    · subst j; simp
    · simp [h,Ne.symm h]
  have ht : HasSum (fun j : I => if j=i then u i else 0) (u i) := hasSum_ite_eq i (u i)
  exact (hs.congr_fun (fun j => (heach j).symm)).unique ht

/-- The actual pointwise Hilbert series has the prescribed scalar coefficients. -/
theorem pekarResidualVector_inner_ae [Countable I] (b : HilbertBasis I ℂ R)
    (u : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) :
    ∀ᵐ x ∂volume, ∀ i : I, ⟪b i,pekarResidualVector b u x⟫_ℂ =
      (u i).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) x := by
  classical
  filter_upwards [pekarResidualDensity_hasSum_ae u] with x hx
  intro i
  have hs := (StrongCoupling.Analysis.Spectral.summable_orthonormalSeries b.orthonormal
    (fun j => (u j).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) x) hx.summable).hasSum.mapL (innerSL ℂ (b i))
  have ht (j : I) : ⟪b i,(u j).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) x • b j⟫_ℂ =
      if j=i then (u i).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) x else 0 := by
    rw [inner_smul_right,(orthonormal_iff_ite.mp b.orthonormal) i j]
    by_cases h : j=i
    · subst j; simp
    · simp [h,Ne.symm h]
  have hh : HasSum (fun j : I => if j=i then
      (u i).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) x else 0)
      ((u i).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) x) := hasSum_ite_eq i _
  exact (hs.congr_fun (fun j => (ht j).symm)).unique hh

/-- The reconstructed graph's zeroth component is the same actual vector
whose norm-square defines the density; no independent carrier is substituted. -/
theorem pekarResidualGraphComponent_zero_ae [Countable I] (b : HilbertBasis I ℂ R)
    (u : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) :
    pekarResidualGraphComponent b.orthonormal u (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) =ᵐ[volume]
      pekarResidualVector b u := by
  have hcoord : ∀ᵐ x ∂volume, ∀ i : I,
      ⟪b i,pekarResidualGraphComponent b.orthonormal u (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) x⟫_ℂ =
        (u i).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) x := by
    apply ae_all_iff.mpr
    intro i
    have hclass := residualElectronBasisCoefficient_coordinateIsometry b
      (pekarResidualSobolevCoordinates u (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) i
    have ha := (innerSL ℂ (b i)).coeFn_compLpL
      (pekarResidualGraphComponent b.orthonormal u (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
    change residualElectronBasisCoefficient (b i)
      (pekarResidualGraphComponent b.orthonormal u (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = _ at hclass
    change residualElectronBasisCoefficient (b i)
      (pekarResidualGraphComponent b.orthonormal u (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) =ᵐ[volume]
      (fun x => ⟪b i,pekarResidualGraphComponent b.orthonormal u (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) x⟫_ℂ) at ha
    rw [hclass] at ha
    exact ha.symm
  filter_upwards [hcoord,pekarResidualVector_inner_ae b u] with x hc hv
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [b.repr_apply_apply,b.repr_apply_apply,hc i,hv i]

/-- Scalar testing of an actual Bochner vector is the L² basis coefficient. -/
theorem residualElectronBasisCoefficient_pairing (r : R) (φ : Spatial.OnePhonon)
    (U : Lp R 2 (volume : Measure Spatial.EuclideanSpace3)) :
    ⟪residualElectronBasisLift r φ,U⟫_ℂ =
      ⟪φ,residualElectronBasisCoefficient r U⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [residualElectronBasisLift_ae r φ,(innerSL ℂ r).coeFn_compLpL U] with x hl hc
  change residualElectronBasisCoefficient r U x = ⟪r,U x⟫_ℂ at hc
  rw [hl,hc,inner_smul_left]
  simp only [RCLike.inner_apply]
  ring

/-- Distributional H¹ identities on the four original Bochner L² components. -/
def ResidualElectronWeakGraph (G : StrongCoupling.Analysis.Sobolev.MultiIndex 1 →
    Lp R 2 (volume : Measure Spatial.EuclideanSpace3)) : Prop :=
  ∀ (β : StrongCoupling.Analysis.Sobolev.MultiIndex 1) (φ : StrongCoupling.Analysis.Sobolev.Test) (r : R),
    ⟪residualElectronBasisLift r (StrongCoupling.Analysis.Sobolev.Test.toLp 2 φ),G β⟫_ℂ =
      (-1:ℂ)^β.degree * ⟪residualElectronBasisLift r
        (StrongCoupling.Analysis.Sobolev.Test.toLp 2 (StrongCoupling.Analysis.Sobolev.testDerivative β φ)),G (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)⟫_ℂ

/-- The source coordinate model is equivalent to the actual vector weak graph,
with no hypothesis that its components already admit Sobolev coordinates. -/
theorem residualElectronWeakGraph_iff_coordinates (b : HilbertBasis I ℂ R)
    (G : StrongCoupling.Analysis.Sobolev.MultiIndex 1 → Lp R 2 (volume : Measure Spatial.EuclideanSpace3)) :
    ResidualElectronWeakGraph G ↔ ∃ u : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2,
      ∀ β, pekarResidualGraphComponent b.orthonormal u β = G β := by
  constructor
  · intro hG
    let g : StrongCoupling.Analysis.Sobolev.MultiIndex 1 → lp (fun _ : I => Spatial.OnePhonon) 2 := fun β =>
      Classical.choose (residualElectronCoordinateIsometry_surjective b (G β))
    have hg (β) : residualElectronCoordinateIsometry b.orthonormal (g β) = G β :=
      Classical.choose_spec (residualElectronCoordinateIsometry_surjective b (G β))
    have hcoeff (β) (j : I) : residualElectronBasisCoefficient (b j) (G β) = g β j := by
      rw [← hg β]
      exact residualElectronBasisCoefficient_coordinateIsometry b (g β) j
    let w : I → StrongCoupling.Analysis.Sobolev.WeakSpace 1 := fun j =>
      ⟨WithLp.toLp 2 (fun β => g β j), by
        apply (StrongCoupling.Analysis.Sobolev.mem_weakGraph_iff _).mpr
        intro β φ
        have h := hG β φ (b j)
        simp_rw [residualElectronBasisCoefficient_pairing,hcoeff] at h
        exact h⟩
    have hw (j : I) : ‖w j‖^2 = ∑ β : StrongCoupling.Analysis.Sobolev.MultiIndex 1, ‖g β j‖^2 :=
      StrongCoupling.Analysis.Sobolev.weakSpace_norm_sq 1 (w j)
    have hsum (β : StrongCoupling.Analysis.Sobolev.MultiIndex 1) : Summable (fun j : I => ‖g β j‖^2) := by
      have h := (lp.memℓp (g β)).summable (show 0 < (2 : ℝ≥0∞).toReal by norm_num)
      simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using h
    have hfinite (s : Finset (StrongCoupling.Analysis.Sobolev.MultiIndex 1)) :
        Summable (fun j : I => ∑ β ∈ s, ‖g β j‖^2) := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert β s hβ ih =>
          simpa only [Finset.sum_insert hβ] using (hsum β).add ih
    have hws : Summable (fun j : I => ‖w j‖^2) := by
      simp_rw [hw]
      exact hfinite Finset.univ
    let u : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2 := ⟨w, by
      apply (memℓp_gen_iff (show 0 < (2 : ℝ≥0∞).toReal by norm_num)).mpr
      simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using hws⟩
    refine ⟨u,fun β => ?_⟩
    have hc : pekarResidualSobolevCoordinates u β = g β := by
      apply lp.ext
      funext j
      rfl
    unfold pekarResidualGraphComponent
    rw [hc,hg]
  · rintro ⟨u,hu⟩ β φ r
    rw [← hu β,← hu (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)]
    exact pekarResidualGraphComponent_weak_identity b.orthonormal u β φ r

end Spatial.Analysis

end
end
