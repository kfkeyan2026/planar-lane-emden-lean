import PaperNonlinearBackgroundHarmonicBound
import NonlinearHarmonicTranslatedJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint
open scoped NNReal
open Set Filter Metric MeasureTheory InnerProductSpace RadialShooting
open scoped Topology ContDiff BigOperators
namespace PlanarArxiv.Construction.ActualLinearBackground
open NonlinearFixedPoint Residual ProjectedLinear ProjectionCell ProjectionSpatial Geometric Matching
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {N:ℕ} {Ω:Set E} {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
    {hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m:ℝ}
    {K:Set (Fin N→E)}

/-- The actual harmonic offset has uniformly O(1/p) true derivatives through
order two. Only the original background assumptions enter this theorem. -/
theorem uniform_harmonic_offsets_jets {l u:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm : 2 < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) :
    ∃P C:ℝ,0<P ∧ 0<C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P≤d.p→
      ∀i x,x∈closedBall (d.ξ i) (ρ/2)→
        ContDiffAt ℝ 2 d.harmonicOffsetU x ∧ ContDiffAt ℝ 2 d.harmonicOffsetV x ∧
        ∀n:ℕ,n≤2→‖iteratedFDeriv ℝ n d.harmonicOffsetU x‖+
          ‖iteratedFDeriv ℝ n d.harmonicOffsetV x‖≤C/d.p := by
  obtain ⟨P,C,hP,hC,hbnd⟩ := uniform_harmonic_offsets_bound hJ hk₀ hk hm hρ hH hCg hCr hinside hsep
  obtain ⟨D,hD,hjets⟩ := physical_harmonic_uniform_two_jet_bound (R:=2*ρ) (by positivity)
  refine ⟨P,2*D*C,hP,by positivity,?_⟩
  intro d hp i x hx
  have hin : ball (d.ξ i) (2*ρ)⊆Ω := fun y hy=>
    (hinside d.ξ d.hξ i) (ball_subset_ball (by linarith) hy)
  have hM : 0≤C/d.p := div_nonneg hC.le (by linarith [d.hp])
  have hU := hjets (d.ξ i) d.harmonicOffsetU (C/d.p) hM
    (fun y hy=>d.harmonic_offsets.1 y (hin hy))
    (fun y hy=>(le_add_of_nonneg_right (abs_nonneg (d.harmonicOffsetV y))).trans (hbnd d hp i y hy))
    x (by simpa only [show 2*ρ/4=ρ/2 by ring] using hx)
  have hV := hjets (d.ξ i) d.harmonicOffsetV (C/d.p) hM
    (fun y hy=>d.harmonic_offsets.2 y (hin hy))
    (fun y hy=>(le_add_of_nonneg_left (abs_nonneg (d.harmonicOffsetU y))).trans (hbnd d hp i y hy))
    x (by simpa only [show 2*ρ/4=ρ/2 by ring] using hx)
  refine ⟨hU.1,hV.1,?_⟩
  intro n hn
  calc
    _ ≤ D*(C/d.p)+D*(C/d.p) := add_le_add (hU.2 n hn) (hV.2 n hn)
    _ = _ := by ring

end PlanarArxiv.Construction.ActualLinearBackground
