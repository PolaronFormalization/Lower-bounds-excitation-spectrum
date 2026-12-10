module

public import StrongCoupling.Analysis.Sobolev.Translation
public import StrongCoupling.Analysis.Sobolev.Mollifier
public import StrongCoupling.Analysis.Sobolev.Identities

/-!
# Mollification on the weak graph

Smoothing commutes with weak derivatives, by integration of translations in the
Hilbert graph.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

open MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace
namespace StrongCoupling.Analysis.Sobolev

/-- A coordinate projection from the closed Sobolev graph is a bounded linear map. -/
def coordinate (m : ℕ) (β : MultiIndex m) :
    WeakSpace m →L[ℂ] L²₃ :=
  (PiLp.proj 2 (fun _ : MultiIndex m => L²₃) β).comp
    (weakGraph m).subtypeL

@[simp] lemma coordinate_apply (m : ℕ) (β : MultiIndex m)
    (g : WeakSpace m) : coordinate m β g = g.val β := rfl

/-- Mollification is a Bochner integral in the complete weak-derivative graph. -/
def mollify (m : ℕ) (ε : ℝ) (hε : 0 < ε) (g : WeakSpace m) :
    WeakSpace m :=
  ∫ a, mollifierLp ε hε a • translate m a g

lemma integrable_mollify (m : ℕ) (ε : ℝ) (hε : 0 < ε)
    (g : WeakSpace m) :
    Integrable (fun a => mollifierLp ε hε a • translate m a g) volume := by
  apply ((L1.integrable_coeFn (mollifierLp ε hε)).norm.mul_const ‖g‖).mono'
    ((Lp.stronglyMeasurable (mollifierLp ε hε)).smul
      (continuous_translate_orbit m g).stronglyMeasurable).aestronglyMeasurable
  exact Eventually.of_forall (fun a => by
    change ‖mollifierLp ε hε a • translate m a g‖ ≤
      ‖mollifierLp ε hε a‖ * ‖g‖
    rw [norm_smul, translate_norm])

lemma mollify_norm_le (m : ℕ) (ε : ℝ) (hε : 0 < ε)
    (g : WeakSpace m) : ‖mollify m ε hε g‖ ≤ ‖g‖ := by
  calc
    ‖mollify m ε hε g‖ ≤
        ∫ a, ‖mollifierLp ε hε a • translate m a g‖ :=
      norm_integral_le_integral_norm _
    _ = ‖mollifierLp ε hε‖ * ‖g‖ := by
      simp only [norm_smul, translate_norm]
      rw [integral_mul_const, ← L1.norm_eq_integral_norm]
    _ = ‖g‖ := by rw [mollifierLp_norm, one_mul]

/-- Projection onto each derivative coordinate commutes with the graph-valued integral. -/
lemma mollify_coordinate (m : ℕ) (ε : ℝ) (hε : 0 < ε)
    (g : WeakSpace m) (β : MultiIndex m) :
    (mollify m ε hε g).val β = mollifiedLp 2 ε hε (g.val β) := by
  change coordinate m β (mollify m ε hε g) = _
  calc
    _ = ∫ a, coordinate m β (mollifierLp ε hε a • translate m a g) :=
      ((coordinate m β).integral_comp_comm
        (integrable_mollify m ε hε g)).symm
    _ = mollifiedLp 2 ε hε (g.val β) := by
      change (∫ a, coordinate m β
        (mollifierLp ε hε a • translate m a g)) =
        ∫ a, mollifierLp ε hε a • lpTranslation 2 a (g.val β)
      apply integral_congr_ae
      exact Eventually.of_forall (fun a => by
        change coordinate m β
          (mollifierLp ε hε a • translate m a g) =
          mollifierLp ε hε a • lpTranslation 2 a (g.val β)
        rw [map_smul]; rfl)

lemma mollify_sub_eq_integral (m : ℕ) (ε : ℝ) (hε : 0 < ε)
    (g : WeakSpace m) :
    mollify m ε hε g - g =
      ∫ a, mollifierLp ε hε a • (translate m a g - g) := by
  have hi := integrable_mollify m ε hε g
  have hc := (L1.integrable_coeFn (mollifierLp ε hε)).smul_const g
  have hmass : (∫ a, mollifierLp ε hε a • g) = g := by
    rw [integral_smul_const, mollifierLp_integral, one_smul]
  calc
    mollify m ε hε g - g =
        (∫ a, mollifierLp ε hε a • translate m a g) -
          (∫ a, mollifierLp ε hε a • g) := by rw [hmass]; rfl
    _ = ∫ a, (mollifierLp ε hε a • translate m a g - mollifierLp ε hε a • g) :=
      (integral_sub hi hc).symm
    _ = _ := by simp only [smul_sub]

/-- The fixed kernel's positivity, support, and mass apply in the graph norm itself. -/
lemma mollify_sub_norm_le (m : ℕ) (ε : ℝ) (hε : 0 < ε)
    (g : WeakSpace m) (δ : ℝ)
    (hb : ∀ a : ℝ³, ‖a‖ ≤ ε → ‖translate m a g - g‖ ≤ δ) :
    ‖mollify m ε hε g - g‖ ≤ δ := by
  rw [mollify_sub_eq_integral]
  calc
    ‖∫ a, mollifierLp ε hε a • (translate m a g - g)‖ ≤
        ∫ a, spatialMollifier ε a * δ := by
      apply norm_integral_le_of_norm_le ((spatialMollifier_integrable ε hε).mul_const δ)
      filter_upwards [mollifierLp_ae ε hε] with a ha
      rw [norm_smul, ha, Complex.norm_real,
        Real.norm_of_nonneg (spatialMollifier_nonneg hε a)]
      by_cases hz : spatialMollifier ε a = 0
      · simp only [hz, zero_mul, le_refl]
      · have hs := spatialMollifier_support hε (subset_tsupport _ hz)
        have hn : ‖a‖ ≤ ε := by simpa only [Metric.mem_closedBall, dist_zero_right] using hs
        exact mul_le_mul_of_nonneg_left (hb a hn) (spatialMollifier_nonneg hε a)
    _ = δ := by rw [integral_mul_const, spatialMollifier_integral hε, one_mul]

lemma translate_local_norm_sub_bound (m : ℕ) (g : WeakSpace m)
    (δ : ℝ) (hδ : 0 < δ) : ∃ η : ℝ, 0 < η ∧ ∀ a : ℝ³,
      ‖a‖ ≤ η → ‖translate m a g - g‖ ≤ δ := by
  have ht := continuous_translate_orbit m g
  have hT : Tendsto (fun a : ℝ³ => translate m a g)
      (𝓝 (0 : ℝ³)) (𝓝 g) := by
    simpa only [ContinuousAt, translate_zero] using (ht.continuousAt (x := 0))
  have hn : {a : ℝ³ | dist (translate m a g) g < δ} ∈
      𝓝 (0 : ℝ³) := hT.eventually (Metric.ball_mem_nhds g hδ)
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨r / 2, half_pos hr, ?_⟩
  intro a ha
  have hm : a ∈ Metric.ball (0 : ℝ³) r := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith only [ha, hr]
  have he : dist (translate m a g) g < δ := hb hm
  exact (show ‖translate m a g - g‖ < δ from by
    simpa only [dist_eq_norm] using he).le

/-- The same fixed mollifier approximates all weak derivative coordinates simultaneously,
because approximation takes place in the represented Sobolev graph norm. -/
lemma mollify_approximates (m : ℕ) (g : WeakSpace m) :
    ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧
      ∀ ε : ℝ, ∀ hε : 0 < ε, ε ≤ η → ‖mollify m ε hε g - g‖ ≤ δ := by
  intro δ hδ
  obtain ⟨η, hη, hb⟩ := translate_local_norm_sub_bound m g δ hδ
  exact ⟨η, hη, fun ε hε hεη =>
    mollify_sub_norm_le m ε hε g δ (fun a ha => hb a (ha.trans hεη))⟩

end StrongCoupling.Analysis.Sobolev

open MeasureTheory
namespace StrongCoupling.Analysis.Sobolev

lemma ofTest_zeroth (m : ℕ) (φ : Test) :
    (ofTest m φ).val (MultiIndex.zero m) =
      Test.toLp 2 φ := by
  change Test.toLp 2 (testDerivative (MultiIndex.zero m) φ) = _
  rw [testDerivative_zero]

/-- The ordinary smooth convolution and graph-valued convolution agree as
Sobolev vectors, by the already proved uniqueness of weak derivatives. -/
lemma compactMollification_toSobolev (m : ℕ) (ε : ℝ) (hε : 0 < ε)
    (g : WeakSpace m) (v : ℝ³ → ℂ)
    (hv : Integrable v volume) (hc : HasCompactSupport v)
    (hrep : g.val (MultiIndex.zero m) =ᵐ[volume] v) :
    ofTest m (compactMollification ε hε v hv hc) =
      mollify m ε hε g := by
  have h2 : MemLp v 2 volume := (Lp.memLp (g.val (MultiIndex.zero m))).ae_eq hrep
  have hclass : h2.toLp v = g.val (MultiIndex.zero m) := by
    apply Lp.ext
    exact h2.coeFn_toLp.trans hrep.symm
  apply weakSpace_zeroth_injective m
  dsimp only
  rw [ofTest_zeroth, mollify_coordinate,
    compactMollification_toLp 2 (by norm_num) ε hε v hv hc h2, hclass]

/-- A compactly supported representative admits compact smooth
approximants in graph norm, at an arbitrarily small positive mollifier scale. -/
theorem exists_compactMollification_sobolev_approximation (m : ℕ)
    (g : WeakSpace m) (v : ℝ³ → ℂ)
    (hv : Integrable v volume) (hc : HasCompactSupport v)
    (hrep : g.val (MultiIndex.zero m) =ᵐ[volume] v)
    (δ r : ℝ) (hδ : 0 < δ) (hr : 0 < r) :
    ∃ ε : ℝ, ∃ hε : 0 < ε, ε < r ∧
      ‖ofTest m (compactMollification ε hε v hv hc) - g‖ ≤ δ := by
  obtain ⟨η, hη, hbound⟩ := mollify_approximates m g δ hδ
  let ε := min η (r / 2)
  have hε : 0 < ε := lt_min hη (half_pos hr)
  refine ⟨ε, hε, (min_le_right _ _).trans_lt (half_lt_self hr), ?_⟩
  rw [compactMollification_toSobolev m ε hε g v hv hc hrep]
  exact hbound ε hε (min_le_left _ _)

end StrongCoupling.Analysis.Sobolev
