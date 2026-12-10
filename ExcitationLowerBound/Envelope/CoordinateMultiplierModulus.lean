import ExcitationLowerBound.Tube.Partition.FiberConfigurationLaw
import StrongCoupling.Analysis.Sobolev.Embedding
import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Classical.Hessian.Operator.Generators
import StrongCoupling.Spatial.Analysis.Fourier
import StrongCoupling.Spatial.Analysis.L2Quotient
import StrongCoupling.Spatial.Analysis.RealMultiplier
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Fock.SmoothProductCore
import StrongCoupling.Spatial.Fourier.PhononMomentum
import StrongCoupling.Spatial.Fourier.RealMultiplierPhase

/-!
# Coordinate Multiplier Modulus
-/

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Joint continuity of the existing vector-valued spatial translation. -/
theorem continuous_bochner_translation :
    Continuous (fun au : Spatial.EuclideanSpace3 × Lp H 2 (volume : Measure Spatial.EuclideanSpace3) =>
      translation au.1 au.2) := by
  let family : C(Spatial.EuclideanSpace3,C(Spatial.EuclideanSpace3,Spatial.EuclideanSpace3)) :=
    ContinuousMap.curry ⟨fun ax => ax.2-ax.1,continuous_snd.sub continuous_fst⟩
  have hc : Continuous (fun au : Spatial.EuclideanSpace3 ×
      Lp H 2 (volume : Measure Spatial.EuclideanSpace3) => family au.1) :=
    family.continuous.comp continuous_fst
  exact continuous_snd.compMeasurePreservingLp hc
    (fun au => measurePreserving_sub_right volume au.1) (by norm_num)

@[simp] theorem bochner_translation_zero (u : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)) :
    translation 0 u=u := by
  apply Lp.ext
  filter_upwards [translation_ae 0 u] with x hx
  simpa only [sub_zero] using hx

theorem bochner_translation_add (a b : Spatial.EuclideanSpace3)
    (u : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)) :
    translation a (translation b u)=translation (a+b) u := by
  apply Lp.ext
  have hpull := (measurePreserving_sub_right
    (volume : Measure Spatial.EuclideanSpace3) a).quasiMeasurePreserving.ae (translation_ae b u)
  filter_upwards [translation_ae a (translation b u),hpull,translation_ae (a+b) u] with x ha hb hab
  rw [ha,hb,hab]
  congr 1
  abel

@[simp] theorem bochner_translation_neg_left (a : Spatial.EuclideanSpace3)
    (u : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)) :
    translation (-a) (translation a u)=u := by
  rw [bochner_translation_add,neg_add_cancel,bochner_translation_zero]

@[simp] theorem bochner_translation_neg_right (a : Spatial.EuclideanSpace3)
    (u : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)) :
    translation a (translation (-a) u)=u := by
  rw [bochner_translation_add,add_neg_cancel,bochner_translation_zero]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*}

/-- The actual spatial envelope is bilinear in its scalar profile and original
Fock input. This is the map used to differentiate the source product. -/
def broadEnvelopeBilinear (b : HilbertBasis J ℂ OneBoson) :
    Lp ℂ 2 (volume : Measure Spatial.EuclideanSpace3) →L[ℂ]
      BosonicFockSpace →L[ℂ] ElectronPhononSpace :=
  ({ toFun := broadEnvelopeLinear b
     map_add' := fun ξ η => by
       apply LinearMap.ext
       intro u
       apply Lp.ext
       filter_upwards [broadEnvelopeVector_ae b (ξ+η) u,broadEnvelopeVector_ae b ξ u,
         broadEnvelopeVector_ae b η u,Lp.coeFn_add ξ η,
         Lp.coeFn_add (broadEnvelopeVector b ξ u) (broadEnvelopeVector b η u)]
         with x ha hξ hη hs ht
       change broadEnvelopeVector b (ξ+η) u x =
         (broadEnvelopeVector b ξ u+broadEnvelopeVector b η u) x
       rw [ha,ht,Pi.add_apply,hξ,hη]
       change (ξ+η) x • fockTranslation b x u = ξ x • fockTranslation b x u+η x • fockTranslation b x u
       rw [show (ξ+η) x=ξ x+η x from hs,add_smul]
     map_smul' := fun c ξ => by
       apply LinearMap.ext
       intro u
       apply Lp.ext
       filter_upwards [broadEnvelopeVector_ae b (c • ξ) u,broadEnvelopeVector_ae b ξ u,
         Lp.coeFn_smul c ξ,Lp.coeFn_smul c (broadEnvelopeVector b ξ u)] with x ha hξ hs ht
       change broadEnvelopeVector b (c • ξ) u x=(c • broadEnvelopeVector b ξ u) x
       rw [ha,ht,Pi.smul_apply,hξ]
       change (c • ξ) x • fockTranslation b x u=c • (ξ x • fockTranslation b x u)
       rw [show (c • ξ) x=c*ξ x from hs,mul_smul] } :
    Lp ℂ 2 (volume : Measure Spatial.EuclideanSpace3) →ₗ[ℂ]
      BosonicFockSpace →ₗ[ℂ] ElectronPhononSpace).mkContinuous₂ 1
      (fun ξ u => by
        change ‖broadEnvelopeVector b ξ u‖ ≤ 1*‖ξ‖*‖u‖
        rw [broadEnvelopeVector_norm,one_mul])

@[simp] theorem broadEnvelopeBilinear_apply (b : HilbertBasis J ℂ OneBoson)
    (ξ : Lp ℂ 2 (volume : Measure Spatial.EuclideanSpace3)) (u : BosonicFockSpace) :
    broadEnvelopeBilinear b ξ u=broadEnvelopeVector b ξ u := rfl

/-- Electron translation of the literal envelope shifts the scalar profile
and translates all phonons by the opposite vector. -/
theorem broadEnvelopeVector_translation (b : HilbertBasis J ℂ OneBoson)
    (a : Spatial.EuclideanSpace3) (ξ : Lp ℂ 2 (volume : Measure Spatial.EuclideanSpace3))
    (u : BosonicFockSpace) :
    translation a (broadEnvelopeVector b ξ u)=
      broadEnvelopeVector b (translation a ξ) (fockTranslation b (-a) u) := by
  apply Lp.ext
  have hpull := (measurePreserving_sub_right
    (volume : Measure Spatial.EuclideanSpace3) a).quasiMeasurePreserving.ae
      (broadEnvelopeVector_ae b ξ u)
  filter_upwards [translation_ae a (broadEnvelopeVector b ξ u),hpull,
    broadEnvelopeVector_ae b (translation a ξ) (fockTranslation b (-a) u),
    translation_ae a ξ] with x ht hu hv hξ
  rw [ht,hu,hv]
  dsimp only [broadEnvelopeRepresentative]
  rw [hξ,fockTranslation_add,sub_eq_add_neg]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*}

/-- Strong derivative of the original simultaneous phonon translations,
with the original unscaled momentum and Fourier sign. -/
theorem phononTranslation_axis_hasDerivAt (b : HilbertBasis J ℂ OneBoson)
    (j : Fin 3) (u : (phononMomentum b j).domain) :
    HasDerivAt (fun t : ℝ => fockTranslation b (t • momentumAxis j) u.val)
      ((-Complex.I) • phononMomentum b j u) 0 := by
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  have he (t : ℝ) (v : BosonicFockSpace) : (t:ℂ)⁻¹ • v=t⁻¹ • v := by
    rw [← Complex.ofReal_inv]
    exact (RCLike.real_smul_eq_coe_smul (K := ℂ) (t⁻¹) v).symm
  simpa only [phononTranslationSlope,zero_add,zero_smul,fockTranslation_zero,LinearIsometryEquiv.coe_refl,id_eq,he,momentumAxis]
    using phononTranslationSlope_tendsto b j u

/-- The source envelope product rule in the original Bochner L² norm.
The scalar input is in the existing H¹ graph; no derivative of a chosen
pointwise Fock representative or additional momentum domain is assumed. -/
theorem broadEnvelopeVector_translation_hasDerivAt (b : HilbertBasis J ℂ OneBoson)
    (ξ : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (j : Fin 3) (u : (phononMomentum b j).domain) :
    HasDerivAt (fun t : ℝ => translation (-(t • momentumAxis j))
      (broadEnvelopeVector b (ξ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) u.val))
      (broadEnvelopeVector b (ξ.val (StrongCoupling.Analysis.Sobolev.firstIndex j)) u.val+
        (-Complex.I) • broadEnvelopeVector b (ξ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
          (phononMomentum b j u)) 0 := by
  have hd := StrongCoupling.Pekar.lpTranslation_sobolev_axis_hasDerivAt ξ j 0
  have hs : HasDerivAt (fun t : ℝ => -t) (-1) 0 := (hasDerivAt_id 0).neg
  have hξ : HasDerivAt (fun t : ℝ => translation (-(t • momentumAxis j))
      (ξ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))) (ξ.val (StrongCoupling.Analysis.Sobolev.firstIndex j)) 0 := by
    have hscalar : HasDerivAt (fun t : ℝ => StrongCoupling.Analysis.Sobolev.lpTranslation 2 (-(t • momentumAxis j))
        (ξ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))) (ξ.val (StrongCoupling.Analysis.Sobolev.firstIndex j)) 0 := by
      simpa only [momentumAxis,StrongCoupling.Analysis.Sobolev.axis,Function.comp_def,zero_add,zero_smul,neg_smul,neg_zero,add_zero,
        StrongCoupling.Analysis.Sobolev.lpTranslation_zero,neg_one_smul,one_smul,neg_neg] using
        hd.scomp (h := fun t : ℝ => -t) 0 hs
    have he (a : Spatial.EuclideanSpace3) (f : Spatial.OnePhonon) :
        StrongCoupling.Analysis.Sobolev.lpTranslation 2 a f=translation a f := rfl
    simpa only [he] using hscalar
  let B := (broadEnvelopeBilinear b).bilinearRestrictScalars ℝ
  have hc := B.hasFDerivAt.comp_hasDerivAt 0 hξ
  have hp := hc.clm_apply (phononTranslation_axis_hasDerivAt b j u)
  change HasDerivAt (fun t : ℝ => broadEnvelopeVector b
      (translation (-(t • momentumAxis j)) (ξ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)))
      (fockTranslation b (t • momentumAxis j) u.val))
    (broadEnvelopeVector b (ξ.val (StrongCoupling.Analysis.Sobolev.firstIndex j)) (fockTranslation b (0 • momentumAxis j) u.val)+
      broadEnvelopeVector b (translation (-(0 • momentumAxis j))
        (ξ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))) ((-Complex.I) • phononMomentum b j u)) 0 at hp
  have hfun (t : ℝ) : broadEnvelopeVector b
      (translation (-(t • momentumAxis j)) (ξ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)))
      (fockTranslation b (t • momentumAxis j) u.val)=
    translation (-(t • momentumAxis j))
      (broadEnvelopeVector b (ξ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) u.val) := by
    rw [broadEnvelopeVector_translation,neg_neg]
  have hlin (η : Lp ℂ 2 (volume : Measure Spatial.EuclideanSpace3)) (c : ℂ)
      (v : BosonicFockSpace) : broadEnvelopeVector b η (c • v)=c • broadEnvelopeVector b η v :=
    (broadEnvelopeLinear b η).map_smul c v
  simpa only [hfun,zero_smul,neg_zero,fockTranslation_zero,bochner_translation_zero,LinearIsometryEquiv.coe_refl,id_eq,hlin] using hp

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis
variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {μ : Measure X}

/-- The strong L2 limit of the literal phase quotients determines the maximal
multiplier graph, also for the original Hilbert-valued electron functions. -/
theorem hilbertPhaseSlope_graph_of_limit (m : X → ℝ) (u v : Lp H 2 μ)
    (τ : ℕ → ℝ) (hτ : Tendsto τ atTop (𝓝[≠] 0)) (f : ℕ → Lp H 2 μ)
    (hf : Tendsto f atTop (𝓝 v))
    (hrep : ∀ n, f n =ᵐ[μ] fun x => realPhaseDifferenceQuotient (τ n) (m x) • u x) :
    ∃ hu : u ∈ (realMultiplier (H := H) m μ).domain,
      v = (-Complex.I) • realMultiplier (H := H) m μ ⟨u,hu⟩ := by
  obtain ⟨σ,hσ,hlim⟩ := StrongCoupling.Analysis.Sobolev.exists_strictMono_tendsto_ae_of_tendsto_L2 hf
  have hall := ae_all_iff.mpr hrep
  have hvalue : ∀ᵐ x ∂μ, v x = (-Complex.I * (m x:ℂ)) • u x := by
    filter_upwards [hlim,hall] with x hx hax
    have hraw := hx.congr' (Eventually.of_forall (fun n => hax (σ n)))
    have hscalar := ((realPhaseDifferenceQuotient_tendsto (m x)).comp
      (hτ.comp hσ.tendsto_atTop)).smul_const (u x)
    exact tendsto_nhds_unique hraw hscalar
  have hprod : (fun x => (m x:ℂ) • u x) =ᵐ[μ] (Complex.I • v : Lp H 2 μ) := by
    filter_upwards [hvalue,Lp.coeFn_smul Complex.I v] with x hx hIx
    simp only [Pi.smul_apply] at hIx
    rw [hIx,hx,smul_smul]
    simp [← mul_assoc]
  have hu : u ∈ (realMultiplier (H := H) m μ).domain :=
    (realMultiplier_domain m u).mpr ((Lp.memLp (Complex.I • v)).ae_eq hprod.symm)
  refine ⟨hu,?_⟩
  apply Lp.ext
  filter_upwards [hvalue,realMultiplier_ae m ⟨u,hu⟩,
    Lp.coeFn_smul (-Complex.I) (realMultiplier (H := H) m μ ⟨u,hu⟩)] with x hx hmult hsmul
  simp only [Pi.smul_apply] at hsmul
  rw [hsmul,← hmult,smul_smul]
  exact hx

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem physicalPhase_negative_axis (j : Fin 3) (t : ℝ) (x : Spatial.EuclideanSpace3) :
    physicalPhase (-(t • EuclideanSpace.single j (1:ℝ))) x = realMultiplierPhaseCoefficient t (-x j) := by
  rw [← neg_smul,Spatial.Bosons.physicalPhase_coordinate]
  unfold realMultiplierPhaseCoefficient
  congr 2
  push_cast
  ring

theorem electronTranslationSlope_fourier_ae (j : Fin 3) (t : ℝ)
    (u : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)) :
    physicalFourierUnitary ((t:ℂ)⁻¹ • (translation (-(t • EuclideanSpace.single j (1:ℝ))) u-u))
      =ᵐ[volume] fun x => realPhaseDifferenceQuotient t (-x j) • physicalFourierUnitary u x := by
  rw [map_smul,map_sub,physicalFourier_translation]
  filter_upwards [Lp.coeFn_smul (t:ℂ)⁻¹
    (modulation (-(t • EuclideanSpace.single j (1:ℝ))) (physicalFourierUnitary u)-physicalFourierUnitary u),
    Lp.coeFn_sub (modulation (-(t • EuclideanSpace.single j (1:ℝ))) (physicalFourierUnitary u)) (physicalFourierUnitary u),
    modulation_ae (-(t • EuclideanSpace.single j (1:ℝ))) (physicalFourierUnitary u)] with x hs hd hp
  simp only [Pi.smul_apply] at hs
  simp only [Pi.sub_apply] at hd
  rw [hs,hd,hp,physicalPhase_negative_axis]
  change (t:ℂ)⁻¹ • (realMultiplierPhaseCoefficient t (-x j) • physicalFourierUnitary u x-
    physicalFourierUnitary u x) =
    ((t:ℂ)⁻¹ * (realMultiplierPhaseCoefficient t (-x j)-1)) • physicalFourierUnitary u x
  rw [mul_smul,sub_smul,one_smul]

theorem electronTranslationSlope_fourier_graph (j : Fin 3)
    (u v : Lp H 2 (volume : Measure Spatial.EuclideanSpace3))
    (hv : Tendsto (fun t : ℝ => (t:ℂ)⁻¹ •
      (translation (-(t • EuclideanSpace.single j (1:ℝ))) u-u)) (𝓝[≠] 0) (𝓝 v)) :
    ∃ hu : physicalFourierUnitary u ∈
        (realMultiplier (H := H) (fun x : Spatial.EuclideanSpace3 => -x j) volume).domain,
      physicalFourierUnitary v = (-Complex.I) •
        realMultiplier (fun x : Spatial.EuclideanSpace3 => -x j) volume ⟨physicalFourierUnitary u,hu⟩ := by
  let τ : ℕ → ℝ := fun n => 1/(n+1:ℝ)
  have hτ₀ : Tendsto τ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hτ : Tendsto τ atTop (𝓝[≠] 0) := by
    change Tendsto τ atTop (𝓝 (0:ℝ) ⊓ principal ({0}ᶜ : Set ℝ))
    apply tendsto_inf.mpr
    refine ⟨hτ₀,tendsto_principal.mpr (Eventually.of_forall ?_)⟩
    intro n
    change τ n ≠ 0
    exact ne_of_gt (by dsimp [τ]; positivity)
  apply hilbertPhaseSlope_graph_of_limit (fun x : Spatial.EuclideanSpace3 => -x j)
    (physicalFourierUnitary u) (physicalFourierUnitary v) τ hτ
    (fun n => physicalFourierUnitary ((τ n:ℂ)⁻¹ •
      (translation (-(τ n • EuclideanSpace.single j (1:ℝ))) u-u)))
  · exact (physicalFourierUnitary.continuous.tendsto v).comp (hv.comp hτ)
  · intro n
    exact electronTranslationSlope_fourier_ae j (τ n) u

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem electronTranslationSlope_fourier_product (j : Fin 3)
    (u w : Lp H 2 (volume : Measure Spatial.EuclideanSpace3))
    (hv : Tendsto (fun t : ℝ => (t:ℂ)⁻¹ •
      (translation (-(t • EuclideanSpace.single j (1:ℝ))) u-u)) (𝓝[≠] 0) (𝓝 ((-Complex.I) • w))) :
    (fun p : Spatial.EuclideanSpace3 => (-p j:ℂ) • physicalFourierUnitary u p) =ᵐ[volume]
      physicalFourierUnitary w := by
  obtain ⟨hFu,hgraph⟩ := electronTranslationSlope_fourier_graph (H := H) j u ((-Complex.I) • w) hv
  have he : physicalFourierUnitary w =
      realMultiplier (H := H) (fun p : Spatial.EuclideanSpace3 => -p j) volume
        ⟨physicalFourierUnitary u,hFu⟩ := by
    have hcancel := congrArg (fun z : Lp H 2 (volume : Measure Spatial.EuclideanSpace3) => Complex.I • z) hgraph
    simpa only [map_smul,smul_smul,neg_mul,mul_neg,Complex.I_mul_I,neg_neg,one_smul] using hcancel
  rw [he]
  simpa only [Complex.ofReal_neg] using realMultiplier_ae (H := H)
    (fun p : Spatial.EuclideanSpace3 => -p j) ⟨physicalFourierUnitary u,hFu⟩

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

theorem freeFourierRepresentation_coordinate_full (u : ElectronPhononSpace) (n : ℕ) :
    freeFourierRepresentation u n =
      bochnerCoordinate volume Sector n (physicalFourierUnitary u) := by
  change physicalFourierUnitary (electronBosonUnitary.symm u n) = _
  rw [bochnerUnitary_symm_coordinate]
  exact smoothProduct_fourier_postcomp (lp.evalCLM ℂ Sector 2 n) u

theorem physicalSectorMultiplier_graph_of_fullFourier (m : Spatial.EuclideanSpace3 → ℝ)
    (u v : ElectronPhononSpace)
    (h : (physicalFourierUnitary u,physicalFourierUnitary v) ∈
      (realMultiplier (H := BosonicFockSpace) m volume).graph) :
    (u,v) ∈ (physicalSectorMultiplier (fun _ => m)).graph := by
  apply (representationTransport_graph freeFourierRepresentation (fourierSectorMultiplier (fun _ => m)) (u,v)).mpr
  apply (operatorSum_graph_iff ElectronSector
    (fun _ => realMultiplier (H := Sector _) m volume) _ _).mpr
  intro n
  apply (realMultiplier_graph_ae volume m _ _).mpr
  rw [freeFourierRepresentation_coordinate_full,freeFourierRepresentation_coordinate_full]
  have hm := (realMultiplier_graph_ae volume m _ _).mp h
  filter_upwards [hm,bochnerCoordinate_ae volume Sector (physicalFourierUnitary u),
    bochnerCoordinate_ae volume Sector (physicalFourierUnitary v)] with x hx hU hV
  rw [hU n,hV n]
  exact congrArg (fun z : BosonicFockSpace => z n) hx

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Analysis
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem coordinateMultiplier_modulus_graph (u : Lp H 2 (volume : Measure Spatial.EuclideanSpace3))
    (w : Fin 3 → Lp H 2 (volume : Measure Spatial.EuclideanSpace3))
    (hw : ∀ j, (fun p : Spatial.EuclideanSpace3 => (-p j:ℂ) • u p) =ᵐ[volume] w j) :
    ∃ hu : u ∈ (realMultiplier (H := H) (fun p : Spatial.EuclideanSpace3 => ‖p‖) volume).domain,
      ‖realMultiplier (fun p : Spatial.EuclideanSpace3 => ‖p‖) volume ⟨u,hu⟩‖^2 =
        ∑ j : Fin 3, ‖w j‖^2 := by
  have hi : Integrable (fun p => ∑ j : Fin 3, ‖w j p‖^2) volume :=
    integrable_finsetSum Finset.univ (fun j _ => (Lp.memLp (w j)).integrable_norm_pow (p := 2) (by norm_num))
  have he : (fun p : Spatial.EuclideanSpace3 => ‖(‖p‖:ℂ) • u p‖^2) =ᵐ[volume]
      (fun p => ∑ j : Fin 3, ‖w j p‖^2) := by
    filter_upwards [ae_all_iff.mpr hw] with p hp
    simp_rw [← hp,norm_smul,mul_pow,norm_neg,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    rw [← Finset.sum_mul,← EuclideanSpace.real_norm_sq_eq]
  have hu : u ∈ (realMultiplier (H := H) (fun p : Spatial.EuclideanSpace3 => ‖p‖) volume).domain := by
    apply (realMultiplier_domain _ u).mpr
    apply (memLp_two_iff_integrable_sq_norm
      ((Complex.continuous_ofReal.measurable.comp continuous_norm.measurable).aestronglyMeasurable.smul
        (Lp.memLp u).aestronglyMeasurable)).mpr
    exact hi.congr he.symm
  refine ⟨hu,?_⟩
  rw [l2_norm_sq (𝕜 := ℂ)]
  calc
    _ = ∫ p, ∑ j : Fin 3, ‖w j p‖^2 ∂volume := by
      apply integral_congr_ae
      filter_upwards [realMultiplier_ae (fun p : Spatial.EuclideanSpace3 => ‖p‖) ⟨u,hu⟩,he] with p hp heq
      rw [← hp]
      exact heq
    _ = ∑ j : Fin 3, ∫ p, ‖w j p‖^2 ∂volume :=
      integral_finsetSum Finset.univ (fun j _ => (Lp.memLp (w j)).integrable_norm_pow (p := 2) (by norm_num))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      exact (l2_norm_sq (𝕜 := ℂ) (w j)).symm

end Spatial.Analysis

end
end
