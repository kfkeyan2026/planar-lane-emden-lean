import PaperClosureGreenKernel
import PaperAtomicGreenConvergence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory PlanarPDE
open PlanarPDE.NormalizedBoundary PlanarPDE.CommonConcentration
open scoped Topology ENNReal
namespace PlanarArxiv.Concentration

/-- The actual source densities give convergence of localized potentials on
closed-domain compact sets, including the original boundary. -/
theorem actual_cutoff_green_C0_closure (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    {S : Set Plane} (hSc : IsCompact S) (hS : S ⊆ closure D.region)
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
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ S,
      |scaledCutoffPotential D hg χ (w n) (b n) (t n) x-
        ∑ a ∈ F, c a*Perron.green D hg x a| < ε := by
  have hm (x : Plane) : (∫ y : closure D.region, χ y*Perron.green D hg x y
      ∂(μ : Measure (closure D.region)))=∑ a ∈ F, c a*Perron.green D hg x a := by
    rw [integral_finite_atomic _ F c hc hμ]
    apply Finset.sum_congr rfl
    intro a ha
    rw [hχF a ha,one_mul,smul_eq_mul]
  have h := closure_cutoff_green_weak_uniform D hg hSc hS χ hχ hs hsep hweak
  intro ε hε
  filter_upwards [h ε hε] with n hn x hx
  have hx' := hn x hx
  simp only [FiniteMeasure.toMeasure_smul] at hx'
  rwa [scaled_cutoff_integral D hg χ (hw n) (hpos n) (hb n) (ht n) x,hm x] at hx'

end PlanarArxiv.Concentration
