import RefinedActualWeightedCircleJet
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperRefinedWeightedCircleJet
import PaperRefinedExactCoefficientRegularity

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ReducedEquations
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching MatchingGreen Geometric ProjectionCell LinearInverse ReducedC1
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem weightedForceCircleJet_contDiffAt_of_geometry {N:ℕ} {Ω:Set E}
    [CompactSpace (closure Ω)] (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) {ρ:ℝ} (hρ:0<ρ)
    (a b:(Fin N→E)→Fin N→ℝ) (ξ:Fin N→E)
    (ha:∀j,ContDiffAt ℝ 1 (fun β=>a β j) ξ)
    (hb':∀j,ContDiffAt ℝ 1 (fun β=>b β j) ξ)
    (hinside:∀j,ball (ξ j) (4*ρ)⊆Ω)
    (hsep:∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (i:Fin N) (θ:ℝ) :
    ContDiffAt ℝ 1 (fun w:(Fin N→E)×ℝ=>weightedForceCircleJet hΩ hb hg ρ a b i w.1 w.2)
      (ξ,θ) := by
  have hpoint:ξ i+(3*ρ) • circleNormal θ∈ball (ξ i) (4*ρ):=by
    simp only [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      circleNormal_norm,mul_one,abs_of_pos (by positivity : 0<3*ρ)]
    linarith
  apply weightedForceCircleJet_contDiffAt hΩ hb hg hholder hα₀ hα₀1 ρ a b i ξ θ ha hb'
    (fun j=>hinside j (mem_ball_self (by positivity))) (hinside i hpoint)
  intro j
  by_cases hij:i=j
  · subst j
    intro he
    have hz:(3*ρ) • circleNormal θ=0:=add_left_cancel (he.trans (add_zero _).symm)
    have hn:=congrArg norm hz
    simp only [norm_smul,Real.norm_eq_abs,circleNormal_norm,mul_one,norm_zero,
      abs_of_pos (by positivity : 0<3*ρ)] at hn
    linarith
  · intro he
    exact Set.disjoint_left.mp (hsep i j hij) hpoint (he.symm ▸ mem_ball_self (by positivity))

/-- The literal exact finite-p weighted full circle jet is genuinely C1
from the matching germ, without a target weighted regularity assumption. -/
theorem actual_weighted_force_circle_jet_C1 {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ:ℝ} (hJ:ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀:0<k₀) (hk:k₀≤k₁) (hρ:0<ρ)
    {K:Set (Fin N→E)} (hK:IsCompact K) (hsub:K⊆admissibleConfigurations N Ω)
    (hinside:∀ξ∈K,∀j,ball (ξ j) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) :
    ∃P:ℝ,1<P ∧ ∀p κ:ℝ,P≤p→κ∈Icc k₀ k₁→∀hp:1<p,∀hq:1<κ*p,
    ∀z:(Fin N→E)→Fin N→ℝ×ℝ,∀ξ∈K,
    (∀ᶠβ in 𝓝 ξ,‖z β-leadingConfiguration κ (canonicalRobin hΩ hb hg)
      (fun x q=>canonicalGreen hΩ hb hg (x,q)) β‖≤1 ∧
      matchingSystem p κ (canonicalRobin hΩ hb hg)
        (fun x q=>canonicalGreen hΩ hb hg (x,q)) β (z β)=0)→
    ∀i:Fin N,∀θ:ℝ,
    let a:=fun β j=>exactOuterAlpha p κ (z β j).1 (z β j).2 hp hq
    let b:=fun β j=>exactOuterBeta p κ (z β j).1 (z β j).2 hp hq
    ContDiffAt ℝ 1 (fun w:(Fin N→E)×ℝ=>weightedForceCircleJet hΩ hb hg ρ a b i w.1 w.2)
      (ξ,θ) := by
  let :CompactSpace (closure Ω):=isCompact_iff_compactSpace.mp hb.isCompact_closure
  obtain ⟨P,B,b,hP,_hB,_hb,hreg⟩:=uniform_actual_exact_coefficient_regular_bounds
    hΩ hb hg hJ hk₀ hk hK hsub
  refine ⟨P,hP,?_⟩
  intro p κ hpP hκ hp hq z ξ hξ hnear i θ a b'
  exact weightedForceCircleJet_contDiffAt_of_geometry hΩ hb hg hholder hα₀ hα₀1 hρ a b' ξ
    (fun j=>(hreg p κ hpP hκ hp hq z ξ hξ hnear j).1)
    (fun j=>(hreg p κ hpP hκ hp hq z ξ hξ hnear j).2.1)
    (hinside ξ hξ) (hsep ξ hξ) i θ

end PlanarArxiv.Construction
