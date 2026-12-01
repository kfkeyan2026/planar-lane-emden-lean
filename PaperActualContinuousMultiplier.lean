import PaperActualC1LinearData
import PaperActualSameMultiplierBound
import LinearPairSupremum

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
open scoped NNReal
noncomputable section
open Set Filter Metric MeasureTheory RadialShooting
open scoped Topology BigOperators
namespace PlanarArxiv.Construction
open RadialPower RadialPower.LinearInverse
open PlanarPDE.NormalizedBoundary
open Matching Geometric ProjectionCell MatchingGreen ProjectionWeak Residual ProjectedLinear
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Every continuous-forcing solution on the supplied actual branch obeys
the multiplier estimate, with its genuine pair supremum and no assumed
bound on that solution. The constants precede the entire background. -/
theorem actual_continuous_multiplier_bound {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l r ρ H Cg Cr σ η:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l r) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm : 2 < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr)
    {K:Set (Fin N→E)}
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0<σ) (hη:0<η) (hη1:η<1) (hηm : η < m-2)
    {χ:ℝ→ℝ} (hχ:ContDiff ℝ 2 χ) (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hχb:∀s,|χ s|≤1) (hcut:∀s,3*ρ ≤ s → χ s=0) :
    ∃P C:ℝ,0<P ∧ 0<C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,
      P≤d.p → ∀f g u v:E→ℝ,∀c:Fin N×Fin 2→ℝ,
      ContinuousOn f (closure Ω) → ContinuousOn g (closure Ω) →
      d.Solution χ f g u v c →
      let δ:=fun i=>Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1))
      (∑j,|c j|)≤C*(starGauge Ω (residualWeight σ δ d.ξ) f+
        starGauge Ω (residualWeight σ δ d.ξ) g+
        (Real.exp (-(d.p*concentrationRate d.κ)))^η*pairSupremum Ω u v) := by
  obtain ⟨P,C,hP,hC,hMain⟩:=uniform_actual_same_projection_multiplier_bound (N:=N)
    hΩ hb hgraph hJ hk₀ hk hm hρ hH hCg hCr hσ hη hη1 hηm hχ hnear hχb hcut
  refine ⟨P,C,hP,hC,?_⟩
  intro d hdp f g u v c hf hg hs
  have hM:=continuous_pair_supremum hb hs.hu hs.hv
  exact (hMain d.p d.κ hdp d.hκ).2.2 d.hp d.hq d.ξ d.z d.hz d.RU d.RV
    d.hspec d.hmatch (hinside d.ξ d.hξ) (hsep d.ξ d.hξ) d.herr d.hrem
    u v f g c hs.hPu hs.hPv hf hg (pairSupremum Ω u v) hM.2.1 hM.2.2.1

end PlanarArxiv.Construction
