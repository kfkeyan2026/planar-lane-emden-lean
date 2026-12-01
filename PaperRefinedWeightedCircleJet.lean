import RefinedWeightedCircleJet
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperRefinedWeightedGreenPole
import RefinedForcePairAssembly
import PaperReducedCanonicalIndividualCircleJetsIntegrated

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
open MatchingGreen ReducedC1 ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

def weightedForceCircleJet {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x) (ρ:ℝ)
    (a b:(Fin N→E)→Fin N→ℝ) (i:Fin N) (ξ:Fin N→E) (θ:ℝ) : ForceCircleJet:=
  actualForceCircleJet (fun β:Fin N→E=>β i) (3*ρ)
    (fun β x=>canonicalWeightedGreenSum hΩ hb hg β (a β) x)
    (fun β x=>canonicalWeightedGreenSum hΩ hb hg β (b β) x) ξ θ

theorem weightedForceCircleJet_eq_repack {N:ℕ} {Ω:Set E}
    [CompactSpace (closure Ω)] (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x) (ρ:ℝ)
    (a b:(Fin N→E)→Fin N→ℝ) (i:Fin N) (ξ:Fin N→E) (θ:ℝ)
    (hξ:∀j,ξ j∈Ω) (hx:ξ i+(3*ρ) • circleNormal θ∈Ω)
    (hne:∀j,ξ i+(3*ρ) • circleNormal θ≠ξ j) :
    weightedForceCircleJet hΩ hb hg ρ a b i ξ θ=
      forcePairRepack ((∑j,a ξ j • canonicalIndividualCirclePair hΩ hb hg ρ i j ξ θ),
        (∑j,b ξ j • canonicalIndividualCirclePair hΩ hb hg ρ i j ξ θ)) := by
  let x:=ξ i+(3*ρ) • circleNormal θ
  let G:=fun j y=>canonicalGreen hΩ hb hg (y,ξ j)
  have hopen:IsOpen {w:E×E|w.1∈Ω ∧ w.2∈Ω ∧ w.1≠w.2}:=
    (hΩ.preimage continuous_fst).inter ((hΩ.preimage continuous_snd).inter
      (isOpen_ne_fun continuous_fst continuous_snd))
  have hG:∀j,DifferentiableAt ℝ (G j) x:=by
    intro j
    have hh:DifferentiableAt ℝ (canonicalGreen hΩ hb hg) (x,ξ j):=
      ((canonicalGreen_contDiffOn_one hΩ hb hg).contDiffAt
        (hopen.mem_nhds ⟨hx,hξ j,hne j⟩)).differentiableAt (by norm_num)
    have hJ:DifferentiableAt ℝ (fun y:E=>(y,ξ j)) x:=
      differentiableAt_id.prodMk (differentiableAt_const (ξ j))
    exact hh.comp x hJ
  change _=forcePairRepack ((∑j,a ξ j • (G j x,DeGiorgi.smoothGradField (G j) x)),
    (∑j,b ξ j • (G j x,DeGiorgi.smoothGradField (G j) x)))
  rw [weighted_scalar_gradient_pair_sum G (a ξ) x hG,
    weighted_scalar_gradient_pair_sum G (b ξ) x hG]
  rfl

/-- Genuine joint center/angle regularity of the literal weighted fields,
transferred through an open geometric neighborhood, including boundary K points. -/
theorem weightedForceCircleJet_contDiffAt {N:ℕ} {Ω:Set E}
    [CompactSpace (closure Ω)] (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) (ρ:ℝ)
    (a b:(Fin N→E)→Fin N→ℝ) (i:Fin N) (ξ:Fin N→E) (θ:ℝ)
    (ha:∀j,ContDiffAt ℝ 1 (fun β=>a β j) ξ)
    (hb':∀j,ContDiffAt ℝ 1 (fun β=>b β j) ξ)
    (hξ:∀j,ξ j∈Ω) (hx:ξ i+(3*ρ) • circleNormal θ∈Ω)
    (hne:∀j,ξ i+(3*ρ) • circleNormal θ≠ξ j) :
    ContDiffAt ℝ 1 (fun w:(Fin N→E)×ℝ=>weightedForceCircleJet hΩ hb hg ρ a b i w.1 w.2)
      (ξ,θ) := by
  classical
  let X:=fun w:(Fin N→E)×ℝ=>w.1 i+(3*ρ) • circleNormal w.2
  let F:=fun w:(Fin N→E)×ℝ=>forcePairRepack
    ((∑j,a w.1 j • canonicalIndividualCirclePair hΩ hb hg ρ i j w.1 w.2),
     (∑j,b w.1 j • canonicalIndividualCirclePair hΩ hb hg ρ i j w.1 w.2))
  have hU:ContDiffAt ℝ 1 (fun w:(Fin N→E)×ℝ=>
      ∑j,a w.1 j • canonicalIndividualCirclePair hΩ hb hg ρ i j w.1 w.2) (ξ,θ):=by
    apply ContDiffAt.sum
    intro j _
    exact ((ha j).comp (ξ,θ) contDiffAt_fst).smul
      (canonicalIndividualCirclePair_contDiffAt hΩ hb hg hholder hα₀ hα₀1 ρ i j ξ θ (hξ j) hx (hne j))
  have hV:ContDiffAt ℝ 1 (fun w:(Fin N→E)×ℝ=>
      ∑j,b w.1 j • canonicalIndividualCirclePair hΩ hb hg ρ i j w.1 w.2) (ξ,θ):=by
    apply ContDiffAt.sum
    intro j _
    exact ((hb' j).comp (ξ,θ) contDiffAt_fst).smul
      (canonicalIndividualCirclePair_contDiffAt hΩ hb hg hholder hα₀ hα₀1 ρ i j ξ θ (hξ j) hx (hne j))
  have hF:ContDiffAt ℝ 1 F (ξ,θ):=forcePairRepack.contDiff.contDiffAt.comp (ξ,θ) (hU.prodMk hV)
  have hX:Continuous X:=((continuous_apply i).comp continuous_fst).add
    ((circleNormal_contDiff.continuous.comp continuous_snd).const_smul (3*ρ))
  have hnear:∀ᶠw in 𝓝 (ξ,θ),∀j,w.1 j∈Ω ∧ X w∈Ω ∧ X w≠w.1 j:=by
    apply Filter.eventually_all.mpr
    intro j
    have hj:Continuous (fun w:(Fin N→E)×ℝ=>w.1 j):=(continuous_apply j).comp continuous_fst
    exact ((hj.continuousAt (x:=(ξ,θ))).eventually (hΩ.mem_nhds (hξ j))).and
      (((hX.continuousAt (x:=(ξ,θ))).eventually (hΩ.mem_nhds hx)).and
        (((hX.prodMk hj).continuousAt (x:=(ξ,θ))).eventually
          ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds (hne j))))
  apply hF.congr_of_eventuallyEq
  filter_upwards [hnear] with w hw
  exact weightedForceCircleJet_eq_repack hΩ hb hg ρ a b i w.1 w.2
    (fun j=>(hw j).1) (hw i).2.1 (fun j=>(hw j).2.2)

end PlanarArxiv.Construction
