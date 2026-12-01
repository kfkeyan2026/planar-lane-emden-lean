import PaperNonlinearOtherBubbleSources
import NonlinearBoundedJetSobolev

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open scoped NNReal
open Set Filter Metric MeasureTheory InnerProductSpace RadialShooting
open scoped Topology ContDiff ENNReal BigOperators
namespace PlanarArxiv.Construction
open LinearInverse Residual Residual.Spatial ProjectedLinear ProjectionCell ProjectionSpatial Geometric Matching
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem uniform_actual_other_bubble_source_w22 {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l u ρ H Cg Cr R:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm : 2 < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr)
    {K:Set (Fin N→E)}
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hR:0<R) :
    ∃P C:ℝ,0<P ∧ 0<C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P≤d.p→∀i,
      let δ:=Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1))
      let ε:=Real.exp (-(d.p*concentrationRate d.κ))
      let f:=fun y:E=>δ^2*∑j∈Finset.univ.erase i,
        (max (matchedCellV d.p d.κ d.hp d.hq d.ξ d.z j (d.ξ i+δ•y)) 0)^d.p
      let g:=fun y:E=>δ^2*∑j∈Finset.univ.erase i,
        (max (matchedCellU d.p d.κ d.hp d.hq d.ξ d.z j (d.ξ i+δ•y)) 0)^(d.κ*d.p)
      ∃wf:DeGiorgi.MemW1pWitness 2 f (ball (0:E) (2*R)),
      ∃wfd:∀j:Fin 2,DeGiorgi.MemW1pWitness 2 (fun x=>wf.weakGrad x j) (ball (0:E) (2*R)),
      ∃wg:DeGiorgi.MemW1pWitness 2 g (ball (0:E) (2*R)),
      ∃wgd:∀j:Fin 2,DeGiorgi.MemW1pWitness 2 (fun x=>wg.weakGrad x j) (ball (0:E) (2*R)),
        w22Size wf wfd+w22Size wg wgd≤C*ε^(m-2) := by
  obtain ⟨P,D,hP,hD,hjets⟩ := uniform_actual_other_bubble_source_jets hΩ hb hgraph
    hJ hk₀ hk hm hρ hH hCg hCr hinside hsep hR
  let V:=(volume (ball (0:E) (2*R))).toReal^(1/2:ℝ)
  have hV:0≤V := Real.rpow_nonneg ENNReal.toReal_nonneg _
  refine ⟨P,18*D*V+1,hP,by positivity,?_⟩
  intro d hp i δ ε f g
  obtain ⟨hf,hg,hbnd⟩ := hjets d hp i
  have heps:0≤ε^(m-2) := (Real.rpow_pos_of_pos (Real.exp_pos _) _).le
  have hA:0≤D*ε^(m-2) := mul_nonneg hD.le heps
  have hbF : ∀x∈ball (0:E) (2*R),∀n:ℕ,n≤2→‖iteratedFDeriv ℝ n f x‖≤D*ε^(m-2) := by
    intro x hx n hn
    exact (le_add_of_nonneg_right (norm_nonneg (iteratedFDeriv ℝ n g x))).trans
      (hbnd x (ball_subset_closedBall hx) n hn)
  have hbG : ∀x∈ball (0:E) (2*R),∀n:ℕ,n≤2→‖iteratedFDeriv ℝ n g x‖≤D*ε^(m-2) := by
    intro x hx n hn
    exact (le_add_of_nonneg_left (norm_nonneg (iteratedFDeriv ℝ n f x))).trans
      (hbnd x (ball_subset_closedBall hx) n hn)
  obtain ⟨wf,wfd,hfN⟩ := bounded_two_jets_w22 isOpen_ball isBounded_ball hf hA hbF
  obtain ⟨wg,wgd,hgN⟩ := bounded_two_jets_w22 isOpen_ball isBounded_ball hg hA hbG
  refine ⟨wf,wfd,wg,wgd,?_⟩
  change w22Size wf wfd≤9*(D*ε^(m-2))*V at hfN
  change w22Size wg wgd≤9*(D*ε^(m-2))*V at hgN
  nlinarith only [hfN,hgN,heps]

end PlanarArxiv.Construction
