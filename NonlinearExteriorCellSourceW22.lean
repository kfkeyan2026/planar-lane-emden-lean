import NonlinearExteriorCellSourceJets
import NonlinearSpatialW22Algebra
import ProjectionPullbackSourceNorm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators
namespace RadialPower.Residual.Spatial
open ProjectionBoundaryRegularity ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem compact_cutoff_pullback_actual_w22
    {η : E→ℝ} (hη : ContDiff ℝ 2 η) (hcη : HasCompactSupport η)
    {Φ : E→E} (hΦ : ContDiff ℝ 2 Φ) :
    ∃C : ℝ,0 < C ∧ ∀f:E→ℝ,ContDiff ℝ 2 f→∀A:ℝ,0 ≤ A→
      (∀x∈Φ '' tsupport η,∀n:ℕ,n ≤ 2→‖iteratedFDeriv ℝ n f x‖ ≤ A)→
      ∀Ω:Set E,IsOpen Ω→HasActualW22Bound (fun x=>η x*f (Φ x)) Ω (C*A) := by
  obtain ⟨C,hC,hbound⟩ := compact_cutoff_pullback_uniform_w22Size_le hη hcη hΦ
  refine ⟨C,hC,?_⟩
  intro f hf A hA hj Ω hΩ
  obtain ⟨w,hwd⟩ := compactC2_memW2 hΩ (hη.mul (hf.comp hΦ)) hcη.mul_right
  let wd:=fun j=>(hwd j).someWitness
  exact ⟨w,wd,hbound f hf A hA hj Ω hΩ w wd⟩

end RadialPower.Residual.Spatial
namespace RadialPower.NonlinearFixedPoint
open LinearInverse Residual Residual.Spatial ProjectedLinear ProjectionCell ProjectionSpatial
  Geometric Matching MatchingGreen ProjectionWeak ProjectionBoundaryRegularity
  ProjectionBoundaryRegularity.ClassicalBridge ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HP" => ProjectionBoundaryRegularity.UpperHalfPlane

/-- Actual exterior matched-cell sources have genuine whole-half-plane W22
replacements after a fixed cutoff and graph pullback, with their original
epsilon^(m-2)/p factor. The equality on the uncut far region is literal. -/
theorem actual_exterior_cell_source_graph_w22 {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {k₀ k₁ m l u ρ H Cg Cr r:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2 < m) (hρ:0 < ρ) (hH:0 ≤ H) (hr:0 < r)
    {K:Set (Fin N→E)} (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    {ηg:E→ℝ} (hηg:ContDiff ℝ 2 ηg) (hcηg:HasCompactSupport ηg)
    {τ:ℝ→ℝ} (hτ:ContDiff ℝ 2 τ) :
    ∃P C:ℝ,0 < P ∧ 0 < C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p→
      let f:=fun x:E=>∑j:Fin N,exteriorCutoff (d.ξ j) r hr x*
        (max (matchedCellV d.p d.κ d.hp d.hq d.ξ d.z j x) 0)^d.p
      let g:=fun x:E=>∑j:Fin N,exteriorCutoff (d.ξ j) r hr x*
        (max (matchedCellU d.p d.κ d.hp d.hq d.ξ d.z j x) 0)^(d.κ*d.p)
      let B:=C*(Real.exp (-(d.p*concentrationRate d.κ)))^(m-2)/d.p
      HasActualW22Bound (fun x=>ηg x*f (euclideanGraphLift τ x)) HP B ∧
      HasActualW22Bound (fun x=>ηg x*g (euclideanGraphLift τ x)) HP B ∧
      (∀x:E,ηg x=1→(∀j,r ≤ ‖euclideanGraphLift τ x-d.ξ j‖)→
        ηg x*f (euclideanGraphLift τ x)=
          (∑j,(max (matchedCellV d.p d.κ d.hp d.hq d.ξ d.z j (euclideanGraphLift τ x)) 0)^d.p) ∧
        ηg x*g (euclideanGraphLift τ x)=
          (∑j,(max (matchedCellU d.p d.κ d.hp d.hq d.ξ d.z j (euclideanGraphLift τ x)) 0)^(d.κ*d.p))) := by
  have hΦ:=euclideanGraphLift_contDiff hτ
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
  simpa only [hx,one_mul] using he (euclideanGraphLift τ x) hfar

end RadialPower.NonlinearFixedPoint
