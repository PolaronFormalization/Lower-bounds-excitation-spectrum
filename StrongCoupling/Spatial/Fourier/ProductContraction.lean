import StrongCoupling.Spatial.Fock.Amplification
import StrongCoupling.Spatial.Fourier.SymmetricWeights

/-!
# Product Contraction
-/

section

/-! WeightedGraph's literal free form in the fixed energy coordinates. Its diagonal
is the already verified physical free-energy integral, with no chosen ground energy. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace SpatialInteraction
open Spatial Spatial.Bosons Spatial.Forms

def freeFiberForm (P : Spatial.EuclideanSpace3) : Spatial.Operators.AlgebraicForm (EnergySpace P) :=
  innerₛₗ ℂ - Spatial.Operators.embeddingForm (energyEmbedding P)

theorem freeFiberForm_apply (P : Spatial.EuclideanSpace3) (w u : EnergySpace P) :
    freeFiberForm P w u = ⟪w,u⟫_ℂ - ⟪energyEmbedding P w,energyEmbedding P u⟫_ℂ := rfl

theorem freeFiberForm_hermitian (P : Spatial.EuclideanSpace3) (w u : EnergySpace P) :
    freeFiberForm P w u = star (freeFiberForm P u w) := by
  simp only [freeFiberForm_apply, star_sub, Complex.star_def, inner_conj_symm]

theorem freeFiberForm_continuous (P : Spatial.EuclideanSpace3) :
    Continuous (fun p : EnergySpace P × EnergySpace P => freeFiberForm P p.1 p.2) :=
  (continuous_fst.inner continuous_snd).sub
    (((energyEmbedding P).continuous.comp continuous_fst).inner
      ((energyEmbedding P).continuous.comp continuous_snd))

theorem freeFiberForm_shifted_norm (P : Spatial.EuclideanSpace3) (u : EnergySpace P) :
    (freeFiberForm P u u).re + ‖energyEmbedding P u‖^2 = ‖u‖^2 := by
  rw [freeFiberForm_apply, Complex.sub_re]
  have hu := norm_sq_eq_re_inner (𝕜 := ℂ) u
  have hj := norm_sq_eq_re_inner (𝕜 := ℂ) (energyEmbedding P u)
  change ‖u‖^2 = (⟪u,u⟫_ℂ).re at hu
  change ‖energyEmbedding P u‖^2 = (⟪energyEmbedding P u,energyEmbedding P u⟫_ℂ).re at hj
  linarith

theorem freeFiberForm_physical_energy (P : Spatial.EuclideanSpace3) (u : EnergySpace P) :
    (freeFiberForm P u u).re = freeEnergy P (energyEmbedding P u) := by
  have h := energyEmbedding_norm_identity P u
  have hq := freeFiberForm_shifted_norm P u
  linarith

/-- Actual free coercive data with shift one and both norm-equivalence constants one. -/
def freeFiberFormData (P : Spatial.EuclideanSpace3) : Spatial.Operators.CoerciveFormData (EnergySpace P) Spatial.Bosons.BosonicFockSpace where
  embedding := energyEmbedding P
  embedding_injective := energyEmbedding_injective P
  embedding_dense := energyEmbedding_dense P
  form := freeFiberForm P
  hermitian := freeFiberForm_hermitian P
  continuous_form := freeFiberForm_continuous P
  shift := 1
  lower := 1
  upper := 1
  lower_pos := zero_lt_one
  lower_le_upper := le_rfl
  lower_bound u := by simpa only [one_mul] using (freeFiberForm_shifted_norm P u).symm.le
  upper_bound u := by simpa only [one_mul] using (freeFiberForm_shifted_norm P u).le

/-- A weak equation in the actual physical embedding, expressed by its adjoint;
no ambient-domain norm is substituted for the energy norm. -/
theorem freeFiberForm_weak_iff (P : Spatial.EuclideanSpace3) (u : EnergySpace P) (f : Spatial.Bosons.BosonicFockSpace) :
    (∀ w, freeFiberForm P w u = ⟪energyEmbedding P w,f⟫_ℂ) ↔
      u = (energyEmbedding P).adjoint (f + energyEmbedding P u) := by
  constructor
  · intro h
    apply ext_inner_left ℂ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_right, inner_add_right]
    have hw := h w
    rw [freeFiberForm_apply] at hw
    linear_combination hw
  · intro h w
    have hw := congrArg (fun x : EnergySpace P => ⟪w,x⟫_ℂ) h
    rw [ContinuousLinearMap.adjoint_inner_right, inner_add_right] at hw
    rw [freeFiberForm_apply]
    linear_combination hw

theorem sectorEnergyEmbedding_pairing (P : Spatial.EuclideanSpace3) (n : ℕ) (u v : Spatial.Bosons.Sector n) :
    ⟪sectorEnergyEmbedding P n u,v⟫_ℂ = ⟪u,sectorEnergyEmbedding P n v⟫_ℂ := by
  rw [← (physicalSector n).inner_map_map (sectorEnergyEmbedding P n u) v,
    ← (physicalSector n).inner_map_map u (sectorEnergyEmbedding P n v), L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [sectorEnergyEmbedding_weighted_ae P n u,
    sectorEnergyEmbedding_weighted_ae P n v] with k hu hv
  rw [← hv, ← hu, inner_smul_left, inner_smul_right, Complex.conj_ofReal]

theorem energyEmbedding_pairing (P : Spatial.EuclideanSpace3) (x : EnergySpace P) (f : Spatial.Bosons.BosonicFockSpace) :
    ⟪energyEmbedding P x,f⟫_ℂ =
      ⟪x,(energyCoordinates P).symm (energyEmbedding P ((energyCoordinates P).symm f))⟫_ℂ := by
  change ⟪energyEmbedding P x,f⟫_ℂ =
    ⟪energyCoordinates P x,energyEmbedding P ((energyCoordinates P).symm f)⟫_ℂ
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  rw [energyEmbedding_apply, energyEmbedding_apply, LinearIsometryEquiv.apply_symm_apply]
  exact sectorEnergyEmbedding_pairing P n _ _

theorem energyEmbedding_adjoint_apply (P : Spatial.EuclideanSpace3) (f : Spatial.Bosons.BosonicFockSpace) :
    (energyEmbedding P).adjoint f =
      (energyCoordinates P).symm (energyEmbedding P ((energyCoordinates P).symm f)) := by
  apply ext_inner_left ℂ
  intro x
  exact ((energyEmbedding P).adjoint_inner_right x f).trans (energyEmbedding_pairing P x f)

/-- The reciprocal multiplier is the actual adjoint between the two named
Hilbert coordinate spaces. Multiplication by the weight recovers the source. -/
theorem energyEmbedding_adjoint_weighted_ae (P : Spatial.EuclideanSpace3) (f : Spatial.Bosons.BosonicFockSpace) (n : ℕ) :
    (fun k => (energyWeight P n k : ℂ) •
      physicalSector n (energyCoordinates P ((energyEmbedding P).adjoint f) n) k)
        =ᵐ[Spatial.Bosons.sectorMeasure n] physicalSector n (f n) := by
  rw [energyEmbedding_adjoint_apply, LinearIsometryEquiv.apply_symm_apply]
  have h := energyEmbedding_weighted_ae P ((energyCoordinates P).symm f) n
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  exact h

/-- The weak free equation implies the full maximal multiplication equation,
with an actual square-summable output f, on every sector including vacuum. -/
theorem freeFiberForm_weak_implies_graph (P : Spatial.EuclideanSpace3) (x : EnergySpace P) (f : Spatial.Bosons.BosonicFockSpace)
    (h : ∀ w, freeFiberForm P w x = ⟪energyEmbedding P w,f⟫_ℂ) :
    (energyEmbedding P x,f) ∈ (freeFiberOperator P).graph := by
  have hx := (freeFiberForm_weak_iff P x f).mp h
  apply (freeFiberOperator_graph_ae_iff P _ _).mpr
  intro n
  have h2 := energyEmbedding_adjoint_weighted_ae P (f + energyEmbedding P x) n
  rw [← hx] at h2
  have headd : physicalSector n ((f + energyEmbedding P x) n) =
      physicalSector n (f n) + physicalSector n (energyEmbedding P x n) := by
    change physicalSector n (f n + energyEmbedding P x n) = _
    exact map_add (physicalSector n) _ _
  rw [headd] at h2
  filter_upwards [energyEmbedding_weighted_ae P x n, h2,
    Lp.coeFn_add (physicalSector n (f n)) (physicalSector n (energyEmbedding P x n))] with k h1 h2 ha
  simp only [Pi.add_apply] at ha
  rw [ha] at h2
  simp only [smul_eq_mul] at h1 h2
  rw [← h1] at h2
  have hs : (energyWeight P n k : ℂ)^2 = 1 + (freeSymbol P n k : ℂ) := by
    calc
      _ = ((energyWeight P n k ^ 2 : ℝ) : ℂ) := (Complex.ofReal_pow _ _).symm
      _ = ((1 + freeSymbol P n k : ℝ) : ℂ) := congrArg Complex.ofReal (energyWeight_sq P n k)
      _ = _ := by rw [Complex.ofReal_add, Complex.ofReal_one]
  change (freeSymbol P n k : ℂ) * physicalSector n (energyEmbedding P x n) k = physicalSector n (f n) k
  linear_combination h2 - hs * physicalSector n (energyEmbedding P x n) k

theorem energyEmbedding_double_adjoint_ae (P : Spatial.EuclideanSpace3) (f : Spatial.Bosons.BosonicFockSpace) (n : ℕ) :
    (fun k => (1 + (freeSymbol P n k : ℂ)) *
      physicalSector n (energyEmbedding P ((energyEmbedding P).adjoint f) n) k)
        =ᵐ[Spatial.Bosons.sectorMeasure n] physicalSector n (f n) := by
  filter_upwards [energyEmbedding_weighted_ae P ((energyEmbedding P).adjoint f) n,
    energyEmbedding_adjoint_weighted_ae P f n] with k h1 h2
  simp only [smul_eq_mul] at h1 h2
  rw [← h1] at h2
  have hs : (energyWeight P n k : ℂ)^2 = 1 + (freeSymbol P n k : ℂ) := by
    calc
      _ = ((energyWeight P n k ^ 2 : ℝ) : ℂ) := (Complex.ofReal_pow _ _).symm
      _ = ((1 + freeSymbol P n k : ℝ) : ℂ) := congrArg Complex.ofReal (energyWeight_sq P n k)
      _ = _ := by rw [Complex.ofReal_add, Complex.ofReal_one]
  linear_combination h2 - hs * physicalSector n (energyEmbedding P ((energyEmbedding P).adjoint f) n) k

/-- Every vector in the maximal free graph has an actual energy-coordinate
lift. The construction uses two reciprocal weights, not a formal unbounded product. -/
theorem freeFiberOperator_graph_energyLift (P : Spatial.EuclideanSpace3) (u f : Spatial.Bosons.BosonicFockSpace)
    (h : (u,f) ∈ (freeFiberOperator P).graph) :
    energyEmbedding P ((energyEmbedding P).adjoint (f + u)) = u := by
  have hg := (freeFiberOperator_graph_ae_iff P u f).mp h
  apply lp.ext
  funext n
  apply (physicalSector n).injective
  apply Lp.ext
  have h2 := energyEmbedding_double_adjoint_ae P (f + u) n
  have headd : physicalSector n ((f + u) n) = physicalSector n (f n) + physicalSector n (u n) := by
    change physicalSector n (f n + u n) = _
    exact map_add (physicalSector n) _ _
  rw [headd] at h2
  filter_upwards [h2, hg n, Lp.coeFn_add (physicalSector n (f n)) (physicalSector n (u n))]
    with k h2 hg ha
  simp only [Pi.add_apply] at ha
  rw [ha] at h2
  simp only [smul_eq_mul] at hg
  rw [← hg] at h2
  have hc : 1 + (freeSymbol P n k : ℂ) ≠ 0 := by
    have hr : (1 + freeSymbol P n k : ℝ) ≠ 0 := ne_of_gt (by linarith [freeSymbol_nonneg P n k])
    simpa only [Complex.ofReal_add, Complex.ofReal_one] using Complex.ofReal_ne_zero.mpr hr
  apply mul_left_cancel₀ hc
  exact h2.trans (by ring)

/-- Exact two-sided identification of the physical weak graph and the maximal
multiplication graph; both quantifiers range over the full stated domains. -/
theorem freeFiberOperator_graph_weak_iff (P : Spatial.EuclideanSpace3) (u f : Spatial.Bosons.BosonicFockSpace) :
    (u,f) ∈ (freeFiberOperator P).graph ↔
      ∃ x : EnergySpace P, energyEmbedding P x = u ∧
        ∀ w, freeFiberForm P w x = ⟪energyEmbedding P w,f⟫_ℂ := by
  constructor
  · intro h
    have hx := freeFiberOperator_graph_energyLift P u f h
    refine ⟨(energyEmbedding P).adjoint (f + u),hx,?_⟩
    apply (freeFiberForm_weak_iff P _ f).mpr
    rw [hx]
  · rintro ⟨x,hx,h⟩
    have hg := freeFiberForm_weak_implies_graph P x f h
    rwa [hx] at hg

/-- The associated free operator is exactly the maximal physical multiplier,
including equality of its entire domain and action. -/
theorem freeFiberOperator_eq_formOperator (P : Spatial.EuclideanSpace3) :
    freeFiberOperator P = Spatial.Operators.formOperator (freeFiberFormData P) := by
  apply le_antisymm
  · apply LinearPMap.le_of_le_graph
    rintro ⟨u,f⟩ h
    obtain ⟨x,hx,hweak⟩ := (freeFiberOperator_graph_weak_iff P u f).mp h
    obtain ⟨hm,hv⟩ := Spatial.Operators.formOperator_domain_of_equation (freeFiberFormData P) x f hweak
    exact (Spatial.Operators.formOperator (freeFiberFormData P)).mem_graph_iff.mpr
      ⟨⟨energyEmbedding P x,hm⟩,hx,hv⟩
  · apply LinearPMap.le_of_le_graph
    intro p hp
    obtain ⟨x,hx⟩ := (Spatial.Operators.formOperator (freeFiberFormData P)).mem_graph_iff'.mp hp
    rw [← hx]
    have hweak := Spatial.Operators.formOperator_form_identity (freeFiberFormData P) x
    have hemb := Spatial.Operators.operatorFormCoordinate_embedding (freeFiberFormData P) x
    change energyEmbedding P (Spatial.Operators.operatorFormCoordinate (freeFiberFormData P) x) = (x : Spatial.Bosons.BosonicFockSpace) at hemb
    have hg := freeFiberForm_weak_implies_graph P
      (Spatial.Operators.operatorFormCoordinate (freeFiberFormData P) x)
      (Spatial.Operators.formOperator (freeFiberFormData P) x) hweak
    rwa [hemb] at hg

theorem freeFiberOperator_selfadjoint (P : Spatial.EuclideanSpace3) : Spatial.IsSelfAdjointOperator (freeFiberOperator P) := by
  rw [freeFiberOperator_eq_formOperator]
  exact Spatial.Operators.formOperator_selfadjoint (freeFiberFormData P)

end SpatialInteraction

end
end

section

/-! SmearedRestrictions's product-contraction adapters reuse the retained rectangle-density unitary. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal

namespace Spatial.Bosons
section Contraction
variable {Y E F : Type*} [MeasurableSpace Y] (μ : Measure Y)
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem contraction_natural (T : E →L[ℂ] F) (f : Lp ℂ 2 μ) (u : Lp E 2 μ) :
    T (Spatial.Bosons.contraction μ f u) = Spatial.Bosons.contraction μ f (Spatial.Bosons.amplify μ T u) := by
  change T (∫ y, (starRingEnd ℂ) (f y) • u y ∂μ) =
    ∫ y, (starRingEnd ℂ) (f y) • Spatial.Bosons.amplify μ T u y ∂μ
  rw [← T.integral_comp_comm (Spatial.Bosons.contraction_integrable μ f u)]
  apply integral_congr_ae
  filter_upwards [Spatial.Bosons.amplify_ae μ T u] with y hy
  rw [hy, map_smul]

theorem contraction_tensor (f g : Lp ℂ 2 μ) (w : E) :
    Spatial.Bosons.contraction μ f (Spatial.Bosons.tensorEmbedding μ g w) = ⟪f,g⟫_ℂ • w := by
  change (∫ y, (starRingEnd ℂ) (f y) • Spatial.Bosons.tensorEmbedding μ g w y ∂μ) = _
  calc
    _ = ∫ y, ((starRingEnd ℂ) (f y) * g y) • w ∂μ := by
      apply integral_congr_ae
      filter_upwards [Spatial.Bosons.tensorEmbedding_ae μ g w] with y hy
      rw [hy, smul_smul]
    _ = (∫ y, (starRingEnd ℂ) (f y) * g y ∂μ) • w := integral_smul_const _ _
    _ = ⟪f,g⟫_ℂ • w := by
      congr 1
      rw [L2.inner_def]
      apply integral_congr_ae
      exact Eventually.of_forall (fun y => by simp only [RCLike.inner_apply]; ring)

theorem contraction_scalar (f g : Lp ℂ 2 μ) : Spatial.Bosons.contraction μ f g = ⟪f,g⟫_ℂ := by
  change (∫ y, (starRingEnd ℂ) (f y) • g y ∂μ) = _
  rw [L2.inner_def]
  apply integral_congr_ae
  exact Eventually.of_forall (fun y => by simp only [smul_eq_mul, RCLike.inner_apply]; ring)

theorem tensorEmbedding_scalar (g : Lp ℂ 2 μ) (c : ℂ) :
    Spatial.Bosons.tensorEmbedding μ g c = c • g := by
  apply Lp.ext
  filter_upwards [Spatial.Bosons.tensorEmbedding_ae μ g c, Lp.coeFn_smul c g] with y hy hc
  rw [hy, hc]
  change g y * c = c * g y
  ring
end Contraction

section SwapContraction
variable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
  (μ : Measure Y) (ν : Measure Z) [SigmaFinite μ] [SigmaFinite ν]

theorem swapProduct_productFunction (g : Lp ℂ 2 μ) (w : Lp ℂ 2 ν) :
    Spatial.Bosons.swapProduct μ ν (Spatial.Bosons.productFunction μ ν g w) =
      Spatial.Bosons.productFunction ν μ w g := by
  have hswap : MeasurePreserving (Prod.swap : Z × Y → Y × Z) (ν.prod μ) (μ.prod ν) :=
    Measure.measurePreserving_swap
  apply Lp.ext
  filter_upwards [Spatial.Bosons.swapProduct_ae μ ν (Spatial.Bosons.productFunction μ ν g w),
    hswap.quasiMeasurePreserving.ae (Spatial.Bosons.productFunction_ae μ ν g w),
    Spatial.Bosons.productFunction_ae ν μ w g] with p hp hg hw
  rw [hp, hg, hw]
  change g p.2 * w p.1 = w p.1 * g p.2
  ring

/-- Outer contraction of the curried scalar product equals the retained spectator
contraction after exchanging coordinates. All maps act on actual L² classes. -/
theorem contraction_inverseProduct_swap (f : Lp ℂ 2 μ) (v : Lp ℂ 2 (μ.prod ν)) :
    Spatial.Bosons.contraction μ f ((Spatial.Bosons.productUnitary μ ν).symm v) =
      Spatial.Bosons.spectatorContraction ν μ f (Spatial.Bosons.swapProduct μ ν v) := by
  let U := Spatial.Bosons.productUnitary (E := ℂ) μ ν
  let A : Lp ℂ 2 (μ.prod ν) →L[ℂ] Lp ℂ 2 ν :=
    (Spatial.Bosons.contraction μ f).comp U.symm.toLinearIsometry.toContinuousLinearMap
  let B : Lp ℂ 2 (μ.prod ν) →L[ℂ] Lp ℂ 2 ν :=
    (Spatial.Bosons.spectatorContraction ν μ f).comp
      (Spatial.Bosons.swapProduct (E := ℂ) μ ν).toLinearIsometry.toContinuousLinearMap
  have hAB : A = B := by
    apply Spatial.Bosons.product_map_ext μ ν
    intro S T hS hT hSf hTf c
    rw [← Spatial.Bosons.productFunction_indicator μ ν S T hS hT hSf hTf c]
    let g := indicatorConstLp 2 hS hSf (1 : ℂ)
    let w := indicatorConstLp 2 hT hTf c
    change Spatial.Bosons.contraction μ f (U.symm (Spatial.Bosons.productFunction μ ν g w)) =
      Spatial.Bosons.spectatorContraction ν μ f (Spatial.Bosons.swapProduct μ ν (Spatial.Bosons.productFunction μ ν g w))
    have hi : U.symm (Spatial.Bosons.productFunction μ ν g w) = Spatial.Bosons.tensorEmbedding μ g w := by
      apply U.injective
      rw [LinearIsometryEquiv.apply_symm_apply, Spatial.Bosons.productUnitary_tensor]
    rw [hi, contraction_tensor, swapProduct_productFunction,
      Spatial.Bosons.spectatorContraction_productFunction, contraction_scalar, tensorEmbedding_scalar]
  exact congrArg (fun T => T v) hAB

end SwapContraction
end Spatial.Bosons

end
end
