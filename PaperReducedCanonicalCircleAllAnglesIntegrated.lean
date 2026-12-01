import ReducedCanonicalCircleAllAnglesIntegrated
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperReducedCanonicalCircleCoefficientBoundsIntegrated
import PaperReducedCanonicalIndividualCircleJetsIntegrated
import Mathlib.Algebra.Field.Periodic

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ReducedEquations
open scoped NNReal
namespace PlanarArxiv.Construction
open MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge ReducedC1
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem circleNormal_angle_representative (θ:ℝ) :
    ∃s∈Icc (-Real.pi) Real.pi,circleNormal θ=circleNormal s := by
  have hperiod : Function.Periodic circleNormal (2*Real.pi) := by
    intro θ
    simp only [circleNormal,Real.cos_add_two_pi,Real.sin_add_two_pi]
  obtain ⟨s,hs,he⟩ := hperiod.exists_mem_Ico Real.two_pi_pos θ (-Real.pi)
  exact ⟨s,⟨hs.1,by linarith [hs.2]⟩,he⟩

/-- Periodicity extends the genuine compact-angle leading-jet bound to
every angle. Parameter derivatives agree by true derivative uniqueness. -/
theorem canonicalCircleGradientPair_uniform_all_angles
    {N:ℕ} {Ω:Set E} [CompactSpace (closure Ω)]
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) {ρ:ℝ} (hρ:0<ρ)
    {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    {B:ℝ} (hB:0≤B) :
    ∃C:ℝ,0<C ∧ ∀cu cv:ℝ,|cu|+|cv|≤B → ∀i:Fin N,∀ξ∈K,∀θ:ℝ,
      ‖canonicalCircleGradientPair hΩ hb hg ρ cu cv i ξ θ‖+
        ‖movingParameterDerivative
          (fun z:(Fin N→E)×ℝ=>canonicalCircleGradientPair hΩ hb hg ρ cu cv i z.1 z.2)
          (ξ,θ)‖≤C := by
  obtain ⟨C,hC,hbound⟩ := canonicalCircleGradientPair_uniform_bounded_coefficients
    hΩ hb hg hholder hα₀ hα₀1 hρ hK hinside hsep hB
  refine ⟨C,hC,?_⟩
  intro cu cv hcc i ξ hξ θ
  obtain ⟨s,hs,he⟩ := circleNormal_angle_representative θ
  let F := fun z:(Fin N→E)×ℝ=>canonicalCircleGradientPair hΩ hb hg ρ cu cv i z.1 z.2
  have heF : (fun β=>F (β,θ))=(fun β=>F (β,s)) := by
    funext β
    simp only [F,canonicalCircleGradientPair,he]
  have hd := (canonicalCircleGradientPair_parameter_jets hΩ hb hg hholder hα₀ hα₀1 hρ cu cv hinside hsep i).2.2
  have heD : movingParameterDerivative F (ξ,θ)=movingParameterDerivative F (ξ,s) := by
    have hh := hd ξ hξ θ
    change HasFDerivAt (fun β=>F (β,θ)) _ ξ at hh
    rw [heF] at hh
    exact hh.unique (hd ξ hξ s)
  change ‖F (ξ,θ)‖+‖movingParameterDerivative F (ξ,θ)‖≤C
  rw [congrFun heF ξ,heD]
  exact hbound cu cv hcc i ξ hξ s hs

theorem canonicalIndividualCirclePair_uniform_all_angles
    {N:ℕ} {Ω:Set E} [CompactSpace (closure Ω)]
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) {ρ:ℝ} (hρ:0<ρ)
    {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) :
    ∃C:ℝ,0<C ∧ ∀i j:Fin N,∀ξ∈K,∀θ:ℝ,
      let F:(Fin N→E)×ℝ→ℝ×E := fun z=>canonicalIndividualCirclePair hΩ hb hg ρ i j z.1 z.2
      let D := movingParameterDerivative F (ξ,θ)
      |(F (ξ,θ)).1|+‖(F (ξ,θ)).2‖+
        ‖(ContinuousLinearMap.fst ℝ ℝ E).comp D‖+
        ‖(ContinuousLinearMap.snd ℝ ℝ E).comp D‖ ≤ C := by
  obtain ⟨C,hC,hbound⟩ := canonicalIndividualCirclePair_uniform_jets hΩ hb hg hholder hα₀ hα₀1 hρ hK hinside hsep
  refine ⟨C,hC,?_⟩
  intro i j ξ hξ θ F D
  obtain ⟨s,hs,he⟩ := circleNormal_angle_representative θ
  have heF : (fun β=>F (β,θ))=(fun β=>F (β,s)) := by
    funext β
    simp only [F,canonicalIndividualCirclePair,he]
  have hd := (canonicalIndividualCirclePair_parameter_jets hΩ hb hg hholder hα₀ hα₀1 hρ hinside hsep i j).2.2
  have heD : D=movingParameterDerivative F (ξ,s) := by
    have hh := hd ξ hξ θ
    change HasFDerivAt (fun β=>F (β,θ)) D ξ at hh
    rw [heF] at hh
    exact hh.unique (hd ξ hξ s)
  rw [congrFun heF ξ,heD]
  exact hbound i j ξ hξ s hs

end PlanarArxiv.Construction
