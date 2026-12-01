import PaperNonlinearNormalizedErrorJets
import PaperResidualActualNormalization
import PaperReducedActualProjectionGramDecay

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open scoped NNReal
open Set Filter Metric RadialShooting
open scoped Topology ContDiff BigOperators
namespace PlanarArxiv.Construction
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Geometric Matching
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem actual_local_background_normalized_identity {N:ℕ} {Ω:Set E}
    {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
    {hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m:ℝ}
    {K:Set (Fin N→E)}
    (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K) (i:Fin N) (x:E) :
    let L:=d.p*concentrationRate d.κ+(d.z i).1
    (d.κ*d.p/amplitudeU d.p (d.κ*d.p) L)*d.localBackgroundRemainderU i x=
      actualNormalizedU hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RU i x ∧
    (d.p/amplitudeV d.p (d.κ*d.p) L)*d.localBackgroundRemainderV i x=
      actualNormalizedV hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RV i x := by
  dsimp only
  have he:=actual_matched_sum_identity hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RU d.RV d.hmatch i x
  have hbU:=congrFun (d.sum_eq_cell_add_localBackgroundRemainder i).1 x
  have hbV:=congrFun (d.sum_eq_cell_add_localBackgroundRemainder i).2 x
  have heU:=he.1
  have heV:=he.2
  change d.sumU x=_ at heU
  change d.sumV x=_ at heV
  have hu:d.localBackgroundRemainderU i x=
      (amplitudeU d.p (d.κ*d.p) (d.p*concentrationRate d.κ+(d.z i).1)/(d.κ*d.p))*
      actualErrorU hΩ hb hgraph d.p d.κ d.ξ d.z i x+
      localRemainderU hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RU i x := by linarith
  have hv:d.localBackgroundRemainderV i x=
      (amplitudeV d.p (d.κ*d.p) (d.p*concentrationRate d.κ+(d.z i).1)/d.p)*
      actualErrorV hΩ hb hgraph d.p d.κ d.ξ d.z i x+
      localRemainderV hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RV i x := by
    linarith
  have hp:d.p≠0:=by linarith [d.hp]
  have hq:d.κ*d.p≠0:=by linarith [d.hq]
  have hk:d.κ≠0:=(mul_ne_zero_iff.mp hq).1
  constructor
  · rw [hu]
    dsimp [actualNormalizedU,normalizedPerturbation]
    field_simp [hp,hq,hk,Real.exp_ne_zero,amplitudeU]
  · rw [hv]
    dsimp [actualNormalizedV,normalizedPerturbation]
    field_simp [hp,hq,hk,Real.exp_ne_zero,amplitudeV]

theorem actual_normalized_background_value_bound {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ ρ H Cg Cr m:ℝ}
    (hk₀:0<k₀) (hk:k₀≤k₁) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr)
    {K:Set (Fin N→E)} :
    ∃C:ℝ,0<C ∧ ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,
      2≤d.p→2≤d.κ*d.p→∀i x,x∈ball (d.ξ i) (3*ρ)→
      let L:=d.p*concentrationRate d.κ+(d.z i).1
      |(d.κ*d.p/amplitudeU d.p (d.κ*d.p) L)*d.localBackgroundRemainderU i x|+
      |(d.p/amplitudeV d.p (d.κ*d.p) L)*d.localBackgroundRemainderV i x|≤
        C*(‖x-d.ξ i‖+(Real.exp (-(d.p*concentrationRate d.κ)))^(m-2)) := by
  obtain ⟨C,hC,hbound⟩:=uniform_actual_normalized_bounds hΩ hb hgraph hk₀ hk hH hCg hCr
  refine ⟨2*C,by positivity,?_⟩
  intro d hp hq i x hx L
  have hh:=hbound d.p d.κ hp hq d.hκ d.hp d.hq d.ξ d.z d.RU d.RV i (d.hz i).1 x (m-2)
    (d.herr i x hx) (d.hrem i x hx)
  have he:=actual_local_background_normalized_identity d i x
  dsimp only at he
  dsimp only [L]
  rw [he.1,he.2]
  linarith

end PlanarArxiv.Construction
