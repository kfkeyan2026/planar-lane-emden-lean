import NonlinearExteriorCellSourceW22

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators
namespace RadialPower.NonlinearFixedPoint
open LinearInverse Residual Residual.Spatial ProjectedLinear ProjectionCell ProjectionSpatial
  Geometric Matching MatchingGreen ProjectionWeak ProjectionBoundaryRegularity
  ProjectionBoundaryRegularity.ClassicalBridge ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HP" => ProjectionBoundaryRegularity.UpperHalfPlane

theorem actual_exterior_cell_source_pullback_w22 {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {k₀ k₁ m l u ρ H Cg Cr r:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2 < m) (hρ:0 < ρ) (hH:0 ≤ H) (hr:0 < r)
    {K:Set (Fin N→E)} (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    {ηg:E→ℝ} (hηg:ContDiff ℝ 2 ηg) (hcηg:HasCompactSupport ηg)
    {Φ:E→E} (hΦ:ContDiff ℝ 2 Φ) :
    ∃P C:ℝ,0 < P ∧ 0 < C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p→
      let f:=fun x:E=>∑j:Fin N,exteriorCutoff (d.ξ j) r hr x*
        (max (matchedCellV d.p d.κ d.hp d.hq d.ξ d.z j x) 0)^d.p
      let g:=fun x:E=>∑j:Fin N,exteriorCutoff (d.ξ j) r hr x*
        (max (matchedCellU d.p d.κ d.hp d.hq d.ξ d.z j x) 0)^(d.κ*d.p)
      let B:=C*(Real.exp (-(d.p*concentrationRate d.κ)))^(m-2)/d.p
      HasActualW22Bound (fun x=>ηg x*f (Φ x)) HP B ∧
      HasActualW22Bound (fun x=>ηg x*g (Φ x)) HP B ∧
      (∀x:E,ηg x=1→(∀j,r ≤ ‖Φ x-d.ξ j‖)→
        ηg x*f (Φ x)=
          (∑j,(max (matchedCellV d.p d.κ d.hp d.hq d.ξ d.z j (Φ x)) 0)^d.p) ∧
        ηg x*g (Φ x)=
          (∑j,(max (matchedCellU d.p d.κ d.hp d.hq d.ξ d.z j (Φ x)) 0)^(d.κ*d.p))) := by
  obtain ⟨P,A,hP,hA,hsrc⟩ := actual_exterior_cell_source_lifting hΩ hb
    ((hcηg.image hΦ.continuous).isBounded) hgraph hJ hk₀ hk hm hρ hH hr hinside
  obtain ⟨L,hL,hbound⟩ := compact_cutoff_pullback_actual_w22 hηg hcηg hΦ
  have hHP:IsOpen HP := isOpen_lt continuous_const (by fun_prop)
  refine ⟨P,L*A,hP,mul_pos hL hA,?_⟩
  intro d hp f g B
  obtain ⟨hf,hg,he,hjets⟩ := hsrc d hp
  let a:=A*(Real.exp (-(d.p*concentrationRate d.κ)))^(m-2)/d.p
  have ha:0 ≤ a := by
    have hp0:0 < d.p := by linarith [d.hp]
    dsimp [a]; positivity
  have hfB:=hbound f hf a ha
    (fun x hx n hn=>(le_add_of_nonneg_right (norm_nonneg _)).trans (hjets x hx n hn)) HP hHP
  have hgB:=hbound g hg a ha
    (fun x hx n hn=>(le_add_of_nonneg_left (norm_nonneg _)).trans (hjets x hx n hn)) HP hHP
  have heq:L*a=B := by dsimp [a,B]; ring
  rw [heq] at hfB hgB
  refine ⟨hfB,hgB,?_⟩
  intro x hx hfar
  simpa only [hx,one_mul] using he (Φ x) hfar

end RadialPower.NonlinearFixedPoint
