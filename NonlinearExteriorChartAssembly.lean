import NonlinearActualExteriorOrientedHolder
import NonlinearExteriorChartReturn

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace RadialPower.NonlinearFixedPoint
open LinearInverse Residual Residual.Spatial ProjectedLinear ProjectionCell Matching Geometric
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
  ProjectionBoundaryRegularity ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HP" => ProjectionBoundaryRegularity.UpperHalfPlane

/-- A true geometry chart and its constructed nested cutoffs turn the actual
same-branch exterior estimate into physical closure jets. Separation at ONE
target point proves separation on the full outer source support. -/
theorem actual_nonlinear_exterior_chart_jets {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {k₀ k₁ m l u ρ H Cg Cr σ η M Cc r : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2+σ < m) (hρ : 0 < ρ) (hH : 0 ≤ H) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr)
    {K : Set (Fin N→E)} (hK : IsCompact K)
    (hinside : ∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep : ∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0 < σ) (hσ2 : σ ≤ 2) (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m-2-σ)
    {χ : ℝ→ℝ} (hχb : ∀s,|χ s| ≤ 1) (hχ : ContDiff ℝ 2 χ)
    (hnear : ∀ᶠs in 𝓝 (0:ℝ),χ s=1) (hM : 0 < M) (hCc : 0 ≤ Cc) (hr : 0 < r)
    {x:E} (a:ExteriorLocalChart Ω x (r/4)) (F:ExteriorChartCutoffs a)
    {q:ℝ} (hq:2 < q) :
    ∃P C:ℝ,0 < P ∧ 0 < C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p→
      ∀z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),∀c:Fin N×Fin 2→ℝ,
      let ε:=(Real.exp (-(d.p*concentrationRate d.κ)))^η
      let G:=-d.closedResidual+closedNonlinearPair hb d.p (d.κ*d.p) d.hp d.hq d.closedV d.closedU z
      d.Solution χ (closedDatumExtension G.1) (closedDatumExtension G.2)
        (closedDatumExtension z.1) (closedDatumExtension z.2) c→
      ‖z‖ ≤ M*ε→(∑j,|c j|) ≤ Cc*ε/d.p→
      ∀y∈a.patch,(∀i,r ≤ ‖y-d.ξ i‖)→
      (ContDiffOn ℝ 2 (closedDatumExtension z.1:E→ℝ) (closure Ω∩a.patch) ∧
        ContDiffOn ℝ 2 (closedDatumExtension z.2:E→ℝ) (closure Ω∩a.patch)) ∧
      (∀w∈closure Ω∩a.patch,∀n:ℕ,n ≤ 2→
        ‖iteratedFDerivWithin ℝ n (closedDatumExtension z.1:E→ℝ) (closure Ω) w‖+
        ‖iteratedFDerivWithin ℝ n (closedDatumExtension z.2:E→ℝ) (closure Ω) w‖ ≤ C*ε) ∧
      ∀w∈closure Ω∩a.patch,∀w'∈closure Ω∩a.patch,∀n:ℕ,n ≤ 2→
        ‖iteratedFDerivWithin ℝ n (closedDatumExtension z.1:E→ℝ) (closure Ω) w-
          iteratedFDerivWithin ℝ n (closedDatumExtension z.1:E→ℝ) (closure Ω) w'‖+
        ‖iteratedFDerivWithin ℝ n (closedDatumExtension z.2:E→ℝ) (closure Ω) w-
          iteratedFDerivWithin ℝ n (closedDatumExtension z.2:E→ℝ) (closure Ω) w'‖ ≤
          C*ε*dist w w'^(1-2/q):=by
  obtain ⟨hD,hDS,hDH,hsupp,hone,hζone,hdom⟩:=F.energy_cutoff_geometry
  obtain ⟨hDc,hDcS,hDcH,hsc,h01,h12,hg0,hθone,hdomc⟩:=F.three_cutoff_geometry
  obtain ⟨P,B,hP,hB,hHolder⟩:=actual_nonlinear_exterior_oriented_holder
    hΩ hb hgraph hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep hσ hσ2 hη hη1 hηm
    hχb hχ hnear hM hCc (show 0 < r/2 by positivity) a.e a.a a.hτ a.hcτ
    (F.smooth 1) (F.compact 1) ((F.smooth 0).of_le (by norm_num)) (F.compact 0)
    F.ζsmooth F.ζcompact hD hDS hDH hsupp hone hζone hdom
    (fun i=>F.smooth (i.val+2)) (fun i=>F.compact (i.val+2))
    hDc hDcS hDcH hsc h01 h12 hg0 hdomc hq a.hc (by have :=a.hR; positivity) hθone
  obtain ⟨C,hC,hReturn⟩:=a.closed_jets_return_uniform hq
  refine ⟨P,2*C*B,hP,by positivity,?_⟩
  intro d hp z c ε G hsol hz hc y hy hfar
  have hfarζ:∀w∈((Rigid.chart a.e a.a)⁻¹'Ω)∩tsupport F.ζ,
      ∀i,r/2 ≤ ‖Rigid.chart a.e a.a w-d.ξ i‖:=by
    intro w hw i
    have hh:=F.outer_support_far (show 0 < r/4 by positivity) hy hfar w hw.2 i
    have he:r-2*(r/4)=r/2:=by ring
    rwa [he] at hh
  obtain ⟨hu,hv⟩:=hHolder d hp hfarζ z c hsol hz hc
  have hε:0 ≤ ε:=Real.rpow_nonneg (Real.exp_pos _).le _
  have hBN:0 ≤ B*ε:=mul_nonneg hB.le hε
  have hU:=hReturn (closedDatumExtension z.1) (B*ε) hBN hu
  have hV:=hReturn (closedDatumExtension z.2) (B*ε) hBN hv
  refine ⟨⟨hU.1,hV.1⟩,?_,?_⟩
  · intro w hw n hn
    have h1:=hU.2.1 w hw n hn
    have h2:=hV.2.1 w hw n hn
    nlinarith only [h1,h2]
  · intro w hw w' hw' n hn
    have h1:=hU.2.2 w hw w' hw' n hn
    have h2:=hV.2.2 w hw w' hw' n hn
    nlinarith only [h1,h2]

end RadialPower.NonlinearFixedPoint
