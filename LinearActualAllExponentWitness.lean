import LinearFiniteC4AllExponent
import LinearHigherWitnessNative
import LinearActualW2Lower

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace RadialPower.LinearInverse
open ProjectedLinear ProjectionBoundaryRegularity ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The original specified H2 first witness receives genuine all-exponent
second derivatives from the same continuous-data Poisson equation. -/
theorem finite_C4_continuous_poisson_secondAtExponent {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω,C4GraphBoundaryAt Ω x)
    {f u : E → ℝ} (hf : ContinuousOn f (closure Ω))
    (hu : ProjectionWeak.IsH01Poisson Ω f u) (huc : ContinuousOn u (closure Ω))
    (w : DeGiorgi.MemW1pWitness 2 u Ω) {r : ℝ} (hr : 1 < r) :
    SecondWitnessAtExponent (ENNReal.ofReal r) w := by
  have h2 := finite_C4_poisson_global_H2 hΩ hb hgraph
    (continuousOn_closure_memLp_any hΩ hb hf 2) hu
  exact secondWitnessAtExponent_of_native (by simpa using ENNReal.ofReal_le_ofReal hr.le)
    hΩ w (fun i => h2.gradient_memW12 hΩ w i)
    (finite_C4_continuous_poisson_global_W2_all hΩ hb hgraph hf hu huc hr)

namespace ActualLinearBackground
variable {N : ℕ} {Ω : Set E} {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀ x ∈ frontier Ω,C4GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m : ℝ}
    {K : Set (Fin N → E)}

theorem solution_secondAtExponent
    (d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hnear : ∀ᶠ s in 𝓝 (0 : ℝ),χ s=1)
    {f g u v : E → ℝ} {c : Fin N × Fin 2 → ℝ}
    (hf : ContinuousOn f (closure Ω)) (hg : ContinuousOn g (closure Ω))
    (hs : d.Solution χ f g u v c)
    (wu : DeGiorgi.MemW1pWitness 2 u Ω) (wv : DeGiorgi.MemW1pWitness 2 v Ω)
    {r : ℝ} (hr : 1 < r) :
    SecondWitnessAtExponent (ENNReal.ofReal r) wu ∧ SecondWitnessAtExponent (ENNReal.ofReal r) wv := by
  obtain ⟨hF,hG⟩ := d.solution_sources_continuous hχ hnear hf hg hs
  exact ⟨finite_C4_continuous_poisson_secondAtExponent hΩ hb hgraph hF hs.hPu hs.hu wu hr,
    finite_C4_continuous_poisson_secondAtExponent hΩ hb hgraph hG hs.hPv hs.hv wv hr⟩

end ActualLinearBackground
end RadialPower.LinearInverse
