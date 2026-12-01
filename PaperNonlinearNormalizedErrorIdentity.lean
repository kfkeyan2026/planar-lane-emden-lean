import PaperNonlinearNormalizedErrorJets
import PaperResidualActualNormalization

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open scoped NNReal
open Set Filter Metric InnerProductSpace RadialShooting
open scoped Topology ContDiff BigOperators
namespace PlanarArxiv.Construction.ActualLinearBackground
open NonlinearFixedPoint Residual ProjectedLinear ProjectionCell ProjectionSpatial Geometric Matching
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem actual_localBackgroundRemainder_normalized {N:ℕ} {Ω:Set E}
    {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω} {hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x}
    {k₀ k₁ ρ H Cg Cr m:ℝ} {K:Set (Fin N→E)}
    (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K) (i:Fin N) (x:E) :
    let L:=d.p*concentrationRate d.κ+(d.z i).1
    let A:=amplitudeU d.p (d.κ*d.p) L
    let B:=amplitudeV d.p (d.κ*d.p) L
    (d.κ*d.p/A)*d.localBackgroundRemainderU i x=
      actualNormalizedU hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RU i x ∧
    (d.p/B)*d.localBackgroundRemainderV i x=
      actualNormalizedV hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RV i x := by
  dsimp only
  have hs := actual_matched_sum_identity hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z
    d.RU d.RV d.hmatch i x
  have hu := congrFun (d.sum_eq_cell_add_localBackgroundRemainder i).1 x
  have hv := congrFun (d.sum_eq_cell_add_localBackgroundRemainder i).2 x
  have helper (q A S U err R W:ℝ) (hq:0<q) (hA:0<A)
      (hs:S=U+(A/q)*err+R) (hw:S=U+W) : (q/A)*W=err+(q/A)*R := by
    have he:W=(A/q)*err+R := by linarith
    rw [he]
    field_simp
  constructor
  · exact helper (d.κ*d.p)
      (amplitudeU d.p (d.κ*d.p) (d.p*concentrationRate d.κ+(d.z i).1))
      _ _ _ _ _ (by linarith [d.hq]) (Real.exp_pos _) hs.1 hu
  · exact helper d.p
      (amplitudeV d.p (d.κ*d.p) (d.p*concentrationRate d.κ+(d.z i).1))
      _ _ _ _ _ (by linarith [d.hp]) (Real.exp_pos _) hs.2 hv

end PlanarArxiv.Construction.ActualLinearBackground
