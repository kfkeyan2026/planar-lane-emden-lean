import CommonConcentrationNonDirac
import CommonConcentrationDiracTails

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace PlanarPDE.CommonConcentration
open NormalizedBoundary

/-- Physical-ball version of the genuine non-Dirac compactness alternative.
The bounded local masses are the literal normalized power integrals on Ω. -/
theorem normalized_power_nondirac_physical_cover (D : Domain)
    (w : ℕ → Plane → ℝ)
    (hw : ∀ n, ContinuousOn (w n) (closure D.region))
    (hpos : ∀ n, ∀ x ∈ D.region, 0 < w n x)
    (b : ℕ → ℝ) (hb : ∀ n, 0 < b n)
    {μ : ProbabilityMeasure (closure D.region)}
    (hweak : Tendsto (fun n => domainPowerClosureProbability D (w n) (hw n) (hpos n) (b n) (hb n))
      atTop (𝓝 μ))
    (hμ : ∀ a : closure D.region, μ ≠ diracProba a) :
    ∃ F : Finset (closure D.region), F.Nonempty ∧ ∃ ρ : closure D.region → ℝ,
      (∀ a, 0 < ρ a) ∧
      (∀ x ∈ closure D.region, ∃ a ∈ F, x ∈ ball (a : Plane) (ρ a)) ∧
      ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ᶠ n in atTop, ∀ a ∈ F,
        (∫x in D.region ∩ ball (a : Plane) (2*ρ a),(w n x)^(b n)) /
          (∫x in D.region,(w n x)^(b n)) ≤ α := by
  let : CompactSpace (closure D.region) := isCompact_iff_compactSpace.mp D.compact
  let : Nonempty (closure D.region) := D.nonempty.closure.to_subtype
  obtain ⟨F,hF,ρ,hρ,hcover,α,hα,hα1,hevent⟩ := nondirac_finite_ball_cover hweak hμ
  refine ⟨F,hF,ρ,hρ,?_,α,hα,hα1,?_⟩
  · intro x hx
    exact hcover ⟨x,hx⟩
  · filter_upwards [hevent] with n hn
    intro a ha
    rw [inter_comm D.region (ball (a : Plane) (2*ρ a)),
      ←domain_power_closure_probability_real_ball D (hw n) (hpos n) (hb n) a (2*ρ a)]
    have hmono := ENNReal.toReal_mono
      (measure_ne_top (domainPowerClosureProbability D (w n) (hw n) (hpos n) (b n) (hb n) :
        Measure (closure D.region)) (closedBall a (2*ρ a)))
      (measure_mono (ball_subset_closedBall (x := a) (ε := 2*ρ a)))
    exact hmono.trans (hn a ha)

end PlanarPDE.CommonConcentration
