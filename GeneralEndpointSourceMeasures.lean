import AllPathSourceRobinProbabilityTests
import CommonConcentrationScaledMeasures

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarPDE.GeneralEndpointSource
open CommonConcentration AllPathSourceRobin NormalizedBoundary

/-- Actual probability concentration and a true scaled mass limit imply
the literal unnormalized Lebesgue test-integral limit on the same path. -/
theorem scaled_source_test_limit (D : Domain)
    (w : ℕ→Plane→ℝ) (hw : ∀n,ContinuousOn (w n) (closure D.region))
    (hpos : ∀n,∀x∈D.region,0<w n x) (b : ℕ→ℝ) (hb : ∀n,0<b n)
    (P : ℕ→ℝ) {L : ℝ} (a : closure D.region)
    (hmass : Tendsto (fun n=>P n*(∫x in D.region,(w n x)^(b n))) atTop (𝓝 L))
    (hweak : Tendsto (fun n=>domainPowerClosureProbability D (w n) (hw n) (hpos n) (b n) (hb n))
      atTop (𝓝 (diracProba a))) :
    ∀ψ : Plane→ℝ,ContinuousOn ψ (closure D.region) →
      Tendsto (fun n=>P n*(∫x in D.region,ψ x*(w n x)^(b n)))
        atTop (𝓝 (L*ψ a)) := by
  intro ψ hψ
  have ht := domain_power_probability_dirac_tests D w hw hpos b hb a hweak ψ hψ
  have hh := hmass.mul ht
  convert! hh using 1
  funext n
  have hm : (∫x in D.region,(w n x)^(b n))≠0 :=
    (domain_positive_power_integral_pos D (hw n) (hpos n) (hb n)).ne'
  have he : (∫y in D.region,ψ y*((w n y)^(b n)/(∫x in D.region,(w n x)^(b n))))=
      (∫y in D.region,ψ y*(w n y)^(b n))/(∫x in D.region,(w n x)^(b n)) := by
    simp_rw [← mul_div_assoc]
    exact integral_div _ _
  rw [he]
  field_simp

end PlanarPDE.GeneralEndpointSource
