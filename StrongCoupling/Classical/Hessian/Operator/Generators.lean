module

public import StrongCoupling.Analysis.Sobolev.DerivativeMaps
public import StrongCoupling.Analysis.Sobolev.FirstOrderFourier
public import StrongCoupling.Classical.Minimizers.Centered

/-!
# Phase and translation derivatives in H¹
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2 StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter
namespace StrongCoupling.Pekar

def orbitAction (y : ℝ × ℝ³) (u : WeakSpace 1) :
    WeakSpace 1 :=
  Complex.exp ((y.1 : ℂ) * Complex.I) • translate 1 y.2 u

theorem continuous_orbitAction_orbit (u : WeakSpace 1) :
    Continuous (fun y : ℝ × ℝ³ => orbitAction y u) := by
  unfold orbitAction
  have hphase : Continuous (fun y : ℝ × ℝ³ =>
      Complex.exp ((y.1 : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)
  exact hphase.smul ((continuous_translate_orbit 1 u).comp continuous_snd)

theorem orbitAction_norm (y : ℝ × ℝ³)
    (u : WeakSpace 1) : ‖orbitAction y u‖ = ‖u‖ := by
  unfold orbitAction
  rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul,
    translate_norm]

theorem orbitAction_energy (y : ℝ × ℝ³)
    (u : WeakSpace 1) :
    electronEnergy (orbitAction y u) = electronEnergy u := by
  unfold orbitAction
  rw [electronEnergy_unit_smul _ (Complex.norm_exp_ofReal_mul_I _),
    electronEnergy_translate]

end StrongCoupling.Pekar

end

section

open scoped Topology
namespace StrongCoupling.Pekar

/-- The exact phase-coordinate derivative at every orbit parameter. -/
theorem orbitAction_phase_hasDerivAt (u : WeakSpace 1)
    (a : ℝ³) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => orbitAction (t, a) u)
      (orbitAction (θ, a) (Complex.I • u)) θ := by
  have hp := scalarLinePhase_hasDerivAt (-1) θ
  have hfun : scalarLinePhase (-1) =
      (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) := by
    funext t
    simp only [scalarLinePhase, neg_neg, one_mul]
  rw [hfun] at hp
  have hphase : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
      (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) θ := by
    simpa only [phaseLineCoefficient, neg_neg, one_mul,
      Complex.ofReal_one] using hp
  have hd := hphase.smul_const (translate 1 a u)
  change HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I) • translate 1 a u)
    (orbitAction (θ, a) (Complex.I • u)) θ
  convert hd using 1
  unfold orbitAction
  rw [(translate 1 a).map_smul, smul_smul]

/-- The phase generator v₀=iψ for the single chosen centered graph. -/
theorem centeredMinimizer_phase_hasDerivAt :
    HasDerivAt (fun t : ℝ => orbitAction (t, 0) centeredMinimizer)
      (Complex.I • centeredMinimizer) 0 := by
  simpa only [orbitAction, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    one_smul, translate_zero] using
      orbitAction_phase_hasDerivAt centeredMinimizer 0 0

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
namespace StrongCoupling.Pekar

private lemma phaseAt_eq_modulation (u : L²₃) (x : ℝ³) :
    phaseAt u x = modulation x u := by
  apply Lp.ext
  filter_upwards [phaseAt_ae u x, modulation_ae x u] with k hk hl
  rw [hk, hl]
  change fourierPhase k x * u k = fourierPhase x k * u k
  have he : fourierPhase k x = fourierPhase x k := by
    unfold fourierPhase
    rw [real_inner_comm x k]
  rw [he]

lemma physicalFourier_lpTranslation_eq_phaseAt (a : ℝ³) (u : L²₃) :
    (physicalFourier ℝ³ ℂ) (lpTranslation 2 a u) = phaseAt ((physicalFourier ℝ³ ℂ) u) a := by
  change (physicalFourier ℝ³ ℂ) (translation a u) = _
  rw [physicalFourier_translation, phaseAt_eq_modulation]

private lemma orbit_first_fourier_coefficient (u : WeakSpace 1) (j : Fin 3)
    (hj : MemLp (fun k => (k j : ℂ) * (physicalFourier ℝ³ ℂ)
      (u.val (MultiIndex.zero 1)) k) 2 (volume : Measure ℝ³)) :
    phaseAxisCoefficient ((physicalFourier ℝ³ ℂ) (u.val (MultiIndex.zero 1))) j hj =
      (physicalFourier ℝ³ ℂ) (-u.val (firstIndex j)) := by
  have hfirst (k : ℝ³) :
      fourierMonomial (firstIndex j) k = Complex.I * (k j : ℂ) := by
    classical
    simp [fourierMonomial, firstIndex_apply]
  have hneg : (physicalFourier ℝ³ ℂ) (-u.val (firstIndex j)) =
      -(physicalFourier ℝ³ ℂ) (u.val (firstIndex j)) :=
    (physicalFourier ℝ³ ℂ).toLinearIsometry.map_neg _
  rw [hneg]
  apply Lp.ext
  filter_upwards [phaseAxisCoefficient_ae ((physicalFourier ℝ³ ℂ)
      (u.val (MultiIndex.zero 1))) j hj,
    Lp.coeFn_neg ((physicalFourier ℝ³ ℂ) (u.val (firstIndex j))),
    weakSpace_fourier_ae u (firstIndex j)] with k hc hn hf
  change (-(physicalFourier ℝ³ ℂ) (u.val (firstIndex j))) k =
    -(physicalFourier ℝ³ ℂ) (u.val (firstIndex j)) k at hn
  have hf' : (physicalFourier ℝ³ ℂ) (u.val (firstIndex j)) k =
      (Complex.I * (k j : ℂ)) * (physicalFourier ℝ³ ℂ) (u.val (MultiIndex.zero 1)) k := by
    simpa only [hfirst] using hf
  rw [hc, hn, hf']
  unfold phaseAxisCoefficientRep phaseLineCoefficient
  simp only [Complex.ofReal_neg]
  ring

/-- Translation in the +e_j parameter direction has derivative −∂_j u.
The derivative is in L² and uses the weak coordinate. -/
theorem lpTranslation_sobolev_axis_hasDerivAt (u : WeakSpace 1)
    (j : Fin 3) (a : ℝ³) :
    HasDerivAt (fun t : ℝ => lpTranslation 2 (a + t • axis j)
      (u.val (MultiIndex.zero 1)))
      (-lpTranslation 2 a (u.val (firstIndex j))) 0 := by
  let U := u.val (MultiIndex.zero 1)
  have hj : MemLp (fun k => (k j : ℂ) * (physicalFourier ℝ³ ℂ) U k) 2
      (volume : Measure ℝ³) := by
    simpa only [coordinateMonomial_firstIndex] using
      memLp_coordinateMoment_of_graph u (firstIndex j)
  have hd := phaseAt_axis_hasDerivAt ((physicalFourier ℝ³ ℂ) U) j hj a
  let L : L²₃ →L[ℝ] L²₃ :=
    ((physicalFourier ℝ³ ℂ).symm.toLinearIsometry.toContinuousLinearMap).restrictScalars ℝ
  have h := L.hasFDerivAt.comp_hasDerivAt 0 hd
  have hfun : (fun t : ℝ => L (phaseAt ((physicalFourier ℝ³ ℂ) U) (a + t • axis j))) =
      fun t => lpTranslation 2 (a + t • axis j) U := by
    funext t
    change (physicalFourier ℝ³ ℂ).symm (phaseAt ((physicalFourier ℝ³ ℂ) U)
      (a + t • axis j)) = _
    rw [← physicalFourier_lpTranslation_eq_phaseAt]
    exact (physicalFourier ℝ³ ℂ).symm_apply_apply _
  have hval : L (phaseAt (phaseAxisCoefficient ((physicalFourier ℝ³ ℂ) U) j hj) a) =
      -lpTranslation 2 a (u.val (firstIndex j)) := by
    rw [orbit_first_fourier_coefficient u j hj]
    change (physicalFourier ℝ³ ℂ).symm
      (phaseAt ((physicalFourier ℝ³ ℂ) (-u.val (firstIndex j))) a) = _
    rw [← physicalFourier_lpTranslation_eq_phaseAt, (physicalFourier ℝ³ ℂ).symm_apply_apply]
    exact (lpTranslation 2 a).map_neg _
  change HasDerivAt (fun t : ℝ => L (phaseAt ((physicalFourier ℝ³ ℂ) U)
    (a + t • axis j))) (L (phaseAt (phaseAxisCoefficient ((physicalFourier ℝ³ ℂ) U) j hj) a)) 0 at h
  rw [hfun, hval] at h
  exact h

end StrongCoupling.Pekar

end

section

open scoped InnerProductSpace
namespace StrongCoupling.Pekar

/-- The value and first coordinates of an H² graph in the H¹ graph. -/
def secondOrderValue (g : WeakSpace 2) : WeakSpace 1 :=
  firstOrderOfWeakDerivatives (g.val (MultiIndex.zero 2))
    (fun j => g.val (secondOrderFirstIndex j))
    (fun j φ => weakSpace_adjacent_identity g
      (MultiIndex.zero 2) j (by
        simp [MultiIndex.degree, MultiIndex.zero]) φ)

@[simp] lemma secondOrderValue_zero (g : WeakSpace 2) :
    (secondOrderValue g).val (MultiIndex.zero 1) =
      g.val (MultiIndex.zero 2) := firstOrderCoordinates_zero _ _

@[simp] lemma secondOrderValue_first (g : WeakSpace 2) (j : Fin 3) :
    (secondOrderValue g).val (firstIndex j) =
      g.val (secondOrderFirstIndex j) := firstOrderCoordinates_first _ _ _

private lemma orderTwo_second_comm (j k : Fin 3) :
    (secondOrderFirstIndex j).increment k (by simp) =
      (secondOrderFirstIndex k).increment j (by simp) := by
  apply Subtype.ext
  funext i
  change (0 + (if i = j then 1 else 0)) + (if i = k then 1 else 0) =
    (0 + (if i = k then 1 else 0)) + (if i = j then 1 else 0)
  omega

/-- Translation of an H² vector is differentiable in the H¹ norm,
with the negative first weak derivative as spatial generator. -/
theorem secondOrder_translation_axis_hasDerivAt (g : WeakSpace 2)
    (j : Fin 3) (a : ℝ³) :
    HasDerivAt (fun t : ℝ => translate 1 (a + t • axis j)
      (secondOrderValue g))
      (-translate 1 a (secondOrderDerivative g j)) 0 := by
  apply sobolev_hasDerivAt_of_coordinates
  intro β
  obtain ⟨o, rfl⟩ := firstOrderIndexEquiv.surjective β
  cases o with
  | none =>
    change HasDerivAt (fun t : ℝ => lpTranslation 2 (a + t • axis j)
      ((secondOrderValue g).val (MultiIndex.zero 1)))
      (-lpTranslation 2 a ((secondOrderDerivative g j).val
        (MultiIndex.zero 1))) 0
    simpa only [secondOrderValue_zero, secondOrderValue_first,
      secondOrderDerivative_zero] using
      lpTranslation_sobolev_axis_hasDerivAt (secondOrderValue g) j a
  | some k =>
    change HasDerivAt (fun t : ℝ => lpTranslation 2 (a + t • axis j)
      ((secondOrderValue g).val (firstIndex k)))
      (-lpTranslation 2 a ((secondOrderDerivative g j).val
        (firstIndex k))) 0
    simpa only [secondOrderValue_first, secondOrderDerivative_zero,
      secondOrderDerivative_first, orderTwo_second_comm j k] using
      lpTranslation_sobolev_axis_hasDerivAt (secondOrderDerivative g k) j a

/-- Higher Sobolev regularity gives the three spatial derivatives in H¹. -/
theorem exists_centeredMinimizer_spatial_generators :
    ∃ d : Fin 3 → WeakSpace 1,
      (∀ j, (d j).val (MultiIndex.zero 1) =
        -centeredMinimizer.val (firstIndex j)) ∧
      ∀ j a, HasDerivAt (fun t : ℝ => translate 1
        (a + t • axis j) centeredMinimizer)
        (translate 1 a (d j)) 0 := by
  obtain ⟨g, hg⟩ := exists_complex_minimizer_all_sobolev
    centeredMinimizer centeredMinimizer_mass centeredMinimizer_energy 2
  have hv : secondOrderValue g = centeredMinimizer := by
    apply weakSpace_zeroth_injective 1
    simpa only [secondOrderValue_zero] using hg
  refine ⟨fun j => -secondOrderDerivative g j, ?_, ?_⟩
  · intro j
    change -(secondOrderDerivative g j).val (MultiIndex.zero 1) = _
    rw [secondOrderDerivative_zero]
    have hfirst := congrArg (fun v : WeakSpace 1 => v.val (firstIndex j)) hv
    rw [secondOrderValue_first] at hfirst
    rw [hfirst]
  · intro j a
    have hd := secondOrder_translation_axis_hasDerivAt g j a
    rw [hv] at hd
    simpa only [(translate 1 a).map_neg] using hd

end StrongCoupling.Pekar

end

section

open scoped Topology InnerProductSpace
namespace StrongCoupling.Pekar

/-- The H¹ derivative of the translated minimizer in a coordinate direction. -/
def orbitSpatialGenerator (j : Fin 3) : WeakSpace 1 :=
  Classical.choose exists_centeredMinimizer_spatial_generators j

lemma orbitSpatialGenerator_zeroth (j : Fin 3) :
    (orbitSpatialGenerator j).val (MultiIndex.zero 1) =
      -centeredMinimizer.val (firstIndex j) :=
  (Classical.choose_spec exists_centeredMinimizer_spatial_generators).1 j

/-- The index `none` represents phase variation and `some j` represents translation in
direction j. -/
def orbitGenerator : Option (Fin 3) → WeakSpace 1
  | none => Complex.I • centeredMinimizer
  | some j => orbitSpatialGenerator j

theorem orbitGenerator_phase_hasDerivAt (θ : ℝ) (a : ℝ³) :
    HasDerivAt (fun t : ℝ => orbitAction (t, a) centeredMinimizer)
      (orbitAction (θ, a) (orbitGenerator none)) θ :=
  orbitAction_phase_hasDerivAt centeredMinimizer a θ

theorem orbitGenerator_spatial_hasDerivAt (j : Fin 3)
    (θ : ℝ) (a : ℝ³) :
    HasDerivAt (fun t : ℝ => orbitAction
      (θ, a + t • axis j) centeredMinimizer)
      (orbitAction (θ, a) (orbitGenerator (some j))) 0 := by
  have hd := (Classical.choose_spec
    exists_centeredMinimizer_spatial_generators).2 j a
  have h := hd.const_smul (Complex.exp ((θ : ℂ) * Complex.I))
  change HasDerivAt (fun t : ℝ => Complex.exp ((θ : ℂ) * Complex.I) •
    translate 1 (a + t • axis j) centeredMinimizer)
    (Complex.exp ((θ : ℂ) * Complex.I) •
      translate 1 a (orbitSpatialGenerator j)) 0
  exact h

/-- These graph-valued derivative fields are continuous on the full
phase/translation parameter space. -/
theorem continuous_orbitGenerator_orbit (j : Option (Fin 3)) :
    Continuous (fun y : ℝ × ℝ³ =>
      orbitAction y (orbitGenerator j)) :=
  continuous_orbitAction_orbit (orbitGenerator j)

/-- The phase generator has the exact unit L² norm of the normalized ψ. -/
lemma orbitGenerator_phase_norm_sq :
    ‖(orbitGenerator none).val (MultiIndex.zero 1)‖ ^ 2 = 1 := by
  change ‖Complex.I • centeredMinimizer.val (MultiIndex.zero 1)‖ ^ 2 = 1
  rw [norm_smul, Complex.norm_I, one_mul]
  exact centeredMinimizer_mass

end StrongCoupling.Pekar

end
