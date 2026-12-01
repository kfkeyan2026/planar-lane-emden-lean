import PaperGreenDifferentiation
import PaperSourceIntegrals

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter MeasureTheory PlanarPDE
open PlanarPDE.NormalizedBoundary PlanarPDE.CommonConcentration
open scoped Topology ENNReal
namespace PlanarArxiv.Concentration

theorem integral_finite_atomic {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure X) (F : Finset X) (c : X → ℝ) (hc : ∀ a ∈ F, 0 ≤ c a)
    (hμ : μ=∑ a ∈ F, ENNReal.ofReal (c a) • Measure.dirac a) (f : X → E) :
    (∫ x, f x ∂μ)=∑ a ∈ F, c a • f a := by
  classical
  rw [hμ,integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro a ha
    rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (hc a ha)]
  · intro a _
    exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

def scaledCutoffPotential (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    (χ w : Plane → ℝ) (b t : ℝ) (x : Plane) : ℝ :=
    t*(∫ y in D.region, χ y*Perron.green D hg x y*(w y)^b)

theorem scaled_cutoff_integral (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    (χ : Plane → ℝ) {w : Plane → ℝ} (hw : ContinuousOn w (closure D.region))
    (hpos : ∀ y ∈ D.region, 0 < w y) {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) (x : Plane) :
    (∫ y : closure D.region, χ y*Perron.green D hg x y
      ∂(Real.toNNReal t • domainPowerClosureFinite D w hw b hb : Measure (closure D.region))) =
      scaledCutoffPotential D hg χ w b t x := by
  rw [scaled_domain_power_integral D hw hpos hb ht (fun y => χ y*Perron.green D hg x y)]
  simp only [scaledCutoffPotential,smul_eq_mul]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun y => mul_comm _ _

/-- The localized actual density potentials converge in C¹ to the finite
Green sum. The source weights may still vanish at some allowed centers. -/
theorem actual_cutoff_green_C1 (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    {S : Set Plane} (hSc : IsCompact S) (hSv : Convex ℝ S) (hS : S ⊆ D.region)
    (χ : Plane → ℝ) (hχ : Continuous χ) (hs : tsupport χ ⊆ D.region)
    (hsep : Disjoint S (tsupport χ))
    (w : ℕ → Plane → ℝ) (hw : ∀ n, ContinuousOn (w n) (closure D.region))
    (hpos : ∀ n, ∀ y ∈ D.region, 0 < w n y)
    (b t : ℕ → ℝ) (hb : ∀ n, 0 < b n) (ht : ∀ n, 0 ≤ t n)
    (μ : FiniteMeasure (closure D.region))
    (hweak : Tendsto (fun n => Real.toNNReal (t n) •
      domainPowerClosureFinite D (w n) (hw n) (b n) (hb n)) atTop (𝓝 μ))
    (F : Finset (closure D.region)) (c : closure D.region → ℝ)
    (hc : ∀ a ∈ F, 0 ≤ c a)
    (hμ : (μ : Measure (closure D.region))=∑ a ∈ F, ENNReal.ofReal (c a) • Measure.dirac a)
    (hχF : ∀ a ∈ F, χ a=1) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ interior S,
      |scaledCutoffPotential D hg χ (w n) (b n) (t n) x-
        ∑ a ∈ F, c a*Perron.green D hg x a|+
      ‖fderiv ℝ (scaledCutoffPotential D hg χ (w n) (b n) (t n)) x-
        fderiv ℝ (fun z => ∑ a ∈ F, c a*Perron.green D hg z a) x‖ < ε := by
  have hn (n : ℕ) : (fun x => ∫ y : closure D.region, χ y*Perron.green D hg x y
      ∂(Real.toNNReal (t n) • domainPowerClosureFinite D (w n) (hw n) (b n) (hb n) :
        Measure (closure D.region)))=scaledCutoffPotential D hg χ (w n) (b n) (t n) :=
    funext fun x => scaled_cutoff_integral D hg χ (hw n) (hpos n) (hb n) (ht n) x
  have hm : (fun x => ∫ y : closure D.region, χ y*Perron.green D hg x y
      ∂(μ : Measure (closure D.region)))=(fun x => ∑ a ∈ F, c a*Perron.green D hg x a) := by
    funext x
    rw [integral_finite_atomic _ F c hc hμ]
    apply Finset.sum_congr rfl
    intro a ha
    rw [hχF a ha,one_mul,smul_eq_mul]
  have h := cutoff_green_integrals_C1_uniform D hg hSc hSv hS χ hχ hs hsep hweak
  intro ε hε
  filter_upwards [h ε hε] with n hnx x hx
  have hpoint := hnx x hx
  simp only [FiniteMeasure.toMeasure_smul] at hpoint
  rw [hn n,hm] at hpoint
  simpa only [congrFun (hn n) x,congrFun hm x] using hpoint

end PlanarArxiv.Concentration
