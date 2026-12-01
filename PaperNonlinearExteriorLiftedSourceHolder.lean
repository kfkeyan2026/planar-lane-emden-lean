import PaperNonlinearExteriorCellSourceJets
import PaperNonlinearExteriorMultiplierJets
import PaperConstructionSourceHolder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric
open PlanarPDE.NormalizedBoundary
open DifferentialGeometry.Analysis.Schauder
open RadialPower RadialPower.NonlinearFixedPoint
open scoped Topology ContDiff BigOperators NNReal
namespace PlanarArxiv.Construction
open LinearInverse Residual ProjectedLinear ProjectionCell ProjectionSpatial
  Geometric Matching MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Exterior cell sources extend to genuine bounded Holder data on the
original closure, with uniform small norm and unchanged physical far values. -/
theorem actual_exterior_cell_source_holder {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α:ℝ≥0} (hα1:α≤1) {k₀ k₁ m l u ρ H Cg Cr r:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀≤k₁)
    (hm : 2 < m) (hρ:0<ρ) (hH:0≤H) (hr:0<r)
    {K:Set (Fin N→E)} (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω) :
    ∃P C:ℝ,0<P ∧ 0<C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P≤d.p →
      ∃F G:BoundedHolderSpace (X:=closure Ω) (F:=ℝ) α,
        ‖F‖+‖G‖≤C*(Real.exp (-(d.p*concentrationRate d.κ)))^(m-2)/d.p ∧
        ∀x:closure Ω,(∀i,r≤‖(x:E)-d.ξ i‖) →
          F x=∑i,(max (matchedCellV d.p d.κ d.hp d.hq d.ξ d.z i x) 0)^d.p ∧
          G x=∑i,(max (matchedCellU d.p d.κ d.hp d.hq d.ξ d.z i x) 0)^(d.κ*d.p) := by
  obtain ⟨R,_hR,hball⟩ := hb.isCompact_closure.isBounded.subset_closedBall_lt 0 (0:E)
  obtain ⟨P,C,hP,hC,hjets⟩ := actual_exterior_cell_source_lifting
    (S:=closedBall (0:E) R) hΩ hb (isBounded_closedBall) hgraph
    hJ hk₀ hk hm hρ hH hr hinside
  refine ⟨P,8*C,hP,by positivity,?_⟩
  intro d hp
  obtain ⟨hf,hg,he,hj⟩ := hjets d hp
  let f:=fun x:E=>∑i:Fin N,exteriorCutoff (d.ξ i) r hr x*
    (max (matchedCellV d.p d.κ d.hp d.hq d.ξ d.z i x) 0)^d.p
  let g:=fun x:E=>∑i:Fin N,exteriorCutoff (d.ξ i) r hr x*
    (max (matchedCellU d.p d.κ d.hp d.hq d.ξ d.z i x) 0)^(d.κ*d.p)
  let B:=C*(Real.exp (-(d.p*concentrationRate d.κ)))^(m-2)/d.p
  have hB:0≤B := by have hp0:0<d.p:=zero_lt_one.trans d.hp; dsimp [B]; positivity
  have h0 x (hx:x∈closedBall (0:E) R) : ‖f x‖+‖g x‖≤B := by
    simpa only [norm_iteratedFDeriv_zero] using hj x hx 0 (by omega)
  have h1 x (hx:x∈closedBall (0:E) R) : ‖fderiv ℝ f x‖+‖fderiv ℝ g x‖≤B := by
    simpa only [norm_iteratedFDeriv_one] using hj x hx 1 (by omega)
  obtain ⟨F,hF,hFn⟩ := holder_restriction_of_C1_ball hball hα1
    (hf.of_le (by norm_num)) hB
    (fun x hx=>(le_add_of_nonneg_right (norm_nonneg _)).trans (h0 x hx))
    (fun x hx=>(le_add_of_nonneg_right (norm_nonneg _)).trans (h1 x hx))
  obtain ⟨G,hG,hGn⟩ := holder_restriction_of_C1_ball hball hα1
    (hg.of_le (by norm_num)) hB
    (fun x hx=>(le_add_of_nonneg_left (norm_nonneg _)).trans (h0 x hx))
    (fun x hx=>(le_add_of_nonneg_left (norm_nonneg _)).trans (h1 x hx))
  refine ⟨F,G,?_,?_⟩
  · calc
      _ ≤ 4*B+4*B := add_le_add hFn hGn
      _ = _ := by dsimp [B]; ring
  · intro x hx
    rw [hF x,hG x]
    exact he x hx

/-- The same actual shared multiplier source extends to Holder data with
norm proportional to the literal sum of the absolute multipliers. -/
theorem actual_exterior_multiplier_holder {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α:ℝ≥0} (hα1:α≤1) {k₀ k₁ m ρ H Cg Cr r:ℝ}
    (hk₀:0 < k₀) (hk:k₀≤k₁) (hρ:0<ρ) (hH:0≤H)
    {K:Set (Fin N→E)} (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    {χ:ℝ→ℝ} (hχ:ContDiff ℝ 2 χ) (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hr:0<r) :
    ∃P C:ℝ,0<P ∧ 0<C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P≤d.p →
      ∀c:Fin N×Fin 2→ℝ,∃W:BoundedHolderSpace (X:=closure Ω) (F:=ℝ) α,
        ‖W‖≤C*(∑j,|c j|) ∧
        ∀x:closure Ω,(∀i,r≤‖(x:E)-d.ξ i‖) → W x=∑j,c j*d.testingWeight χ j x := by
  obtain ⟨R,_hR,hball⟩ := hb.isCompact_closure.isBounded.subset_closedBall_lt 0 (0:E)
  obtain ⟨C,hC,hjets⟩ := exterior_multiplier_jets_uniform
    (S:=closedBall (0:E) R) hb isBounded_closedBall hχ hnear hr
  obtain ⟨P,hP,hscale⟩ := actual_matching_scales_le_one hk₀ hk hH
  refine ⟨P,4*C,hP,by positivity,?_⟩
  intro d hp c
  let δ:=fun i:Fin N=>Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1))
  have hδ:∀i,0<δ i:=fun _=>Real.exp_pos _
  have hd1:∀i,δ i≤1:=fun i=>hscale d.p d.κ (d.z i).1 hp d.hκ (d.hz i).1
  have hξ:∀i,d.ξ i∈Ω:=fun i=>hinside d.ξ d.hξ i (mem_ball_self (by positivity))
  obtain ⟨hw,hj,he⟩ := hjets δ hδ hd1 d.ξ hξ c
  let w:=fun x:E=>∑j:Fin N×Fin 2,c j*exteriorTestingKernel χ r hr j.2 (δ j.1) (x-d.ξ j.1)
  let B:=C*(∑j,|c j|)
  have hB:0≤B:=by dsimp [B]; positivity
  obtain ⟨W,hW,hWn⟩ := holder_restriction_of_C1_ball hball hα1
    (hw.of_le (by norm_num)) hB
    (fun x hx=>by simpa only [norm_iteratedFDeriv_zero] using hj x hx 0 (by omega))
    (fun x hx=>by simpa only [norm_iteratedFDeriv_one] using hj x hx 1 (by omega))
  refine ⟨W,?_,?_⟩
  · exact hWn.trans_eq (by dsimp [B]; ring)
  · intro x hx
    rw [hW x]
    exact he x hx

end PlanarArxiv.Construction
