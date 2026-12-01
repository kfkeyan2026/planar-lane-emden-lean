import RefinedInteractionKernels
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperRefinedWeightedGreenC1

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ReducedEquations
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

def canonicalOffDiagonalGradient {N:ℕ} {Ω:Set E} (hΩ:IsOpen Ω)
    (hb:Bornology.IsBounded Ω) (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (ξ:Fin N→E) (i j:Fin N) : E :=
  DeGiorgi.smoothGradField (fun x=>canonicalGreen hΩ hb hg (x,ξ j)) (ξ i)

def canonicalRefinedInteractionTerm {N:ℕ} {Ω:Set E} (hΩ:IsOpen Ω)
    (hb:Bornology.IsBounded Ω) (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (ξ:Fin N→E) (i:Fin N) : E :=
  ∑j∈Finset.univ.erase i,
    (configurationPhi (canonicalRobin hΩ hb hg) (fun x q=>canonicalGreen hΩ hb hg (x,q)) ξ j-
      configurationPhi (canonicalRobin hΩ hb hg) (fun x q=>canonicalGreen hΩ hb hg (x,q)) ξ i) •
        canonicalOffDiagonalGradient hΩ hb hg ξ i j

theorem canonicalOffDiagonalGradient_contDiffAt {N:ℕ} {Ω:Set E}
    [CompactSpace (closure Ω)] (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) {ξ:Fin N→E}
    (hξ:ξ∈admissibleConfigurations N Ω) {i j:Fin N} (hij:i≠j) :
    ContDiffAt ℝ 1 (fun β=>canonicalOffDiagonalGradient hΩ hb hg β i j) ξ := by
  have hm : (ξ j,ξ i)∈greenGradientDomain Ω := ⟨hξ.1 j,hξ.1 i,hξ.2 i j hij⟩
  exact ((canonicalGreen_smoothGradField_joint_contDiffOn_one hΩ hb hg hholder hα₀ hα₀1).contDiffAt
    ((greenGradientDomain_isOpen hΩ).mem_nhds hm)).comp (f:=fun β:Fin N→E=>(β j,β i)) ξ
      ((contDiff_apply ℝ E j).contDiffAt.prodMk (contDiff_apply ℝ E i).contDiffAt)

/-- True compact bounds for the individual off-diagonal kernels and their
full configuration derivatives, derived from the canonical Green C1 map. -/
theorem canonicalOffDiagonalGradient_uniform_first_jet {N:ℕ} {Ω:Set E}
    [CompactSpace (closure Ω)] (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {K:Set (Fin N→E)} (hK:IsCompact K) (hsub:K⊆admissibleConfigurations N Ω) :
    ∃B:ℝ,0<B ∧ ∀i j:Fin N,i≠j→∀ξ∈K,
      ‖canonicalOffDiagonalGradient hΩ hb hg ξ i j‖+
        ‖fderiv ℝ (fun β=>canonicalOffDiagonalGradient hΩ hb hg β i j) ξ‖≤B := by
  classical
  let T:Type := {ij:Fin N×Fin N // ij.1≠ij.2}
  have hi (ij:T) : ∃B:ℝ,0<B ∧ ∀ξ∈K,
      ‖canonicalOffDiagonalGradient hΩ hb hg ξ ij.1.1 ij.1.2‖+
        ‖fderiv ℝ (fun β=>canonicalOffDiagonalGradient hΩ hb hg β ij.1.1 ij.1.2) ξ‖≤B := by
    let F:=fun β=>canonicalOffDiagonalGradient hΩ hb hg β ij.1.1 ij.1.2
    have hc:∀ξ∈K,ContDiffAt ℝ 1 F ξ := fun ξ hξ=>
      canonicalOffDiagonalGradient_contDiffAt hΩ hb hg hholder hα₀ hα₀1 (hsub hξ) ij.2
    have hn:ContinuousOn (fun ξ=>‖F ξ‖+‖fderiv ℝ F ξ‖) K := by
      intro ξ hξ
      exact ((hc ξ hξ).continuousAt.norm.add
        ((hc ξ hξ).continuousAt_fderiv (by norm_num)).norm).continuousWithinAt
    obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hn
    refine ⟨1+|B|,by positivity,?_⟩
    intro ξ hξ
    have hh:=hB ξ hξ
    rw [Real.norm_eq_abs,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] at hh
    exact hh.trans (by linarith [le_abs_self B])
  choose C hC hbound using hi
  refine ⟨1+∑ij:T,C ij,add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg (fun ij _=>(hC ij).le)),?_⟩
  intro i j hij ξ hξ
  have hh:=hbound ⟨(i,j),hij⟩ ξ hξ
  have hs:C ⟨(i,j),hij⟩≤∑ij:T,C ij :=
    Finset.single_le_sum (fun ij _=>(hC ij).le) (Finset.mem_univ _)
  exact hh.trans (by linarith)

theorem canonical_interaction_gradient_explicit {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x) {ξ:Fin N→E}
    (hξ:ξ∈admissibleConfigurations N Ω) (i:Fin N) :
    canonicalInteractionGradient hΩ hb hg ξ i =
      DeGiorgi.smoothGradField (canonicalRobin hΩ hb hg) (ξ i)-
        ∑j∈Finset.univ.erase i,(2:ℝ) • canonicalOffDiagonalGradient hΩ hb hg ξ i j := by
  have hinj:Function.Injective ξ := fun i j he=>by
    by_contra hne
    exact hξ.2 i j hne he
  have he : canonicalWeightedLocalRegularPart hΩ hb hg ξ (fun _=>1) i =
      canonicalLocalRegularPart hΩ hb hg ξ i := by
    funext x
    simp only [canonicalWeightedLocalRegularPart,canonicalLocalRegularPart,neg_mul,one_mul]
  have hh := canonicalWeightedLocalRegularPart_gradient hΩ hb hg ξ hξ.1 hinj (fun _=>1) i
  rw [he] at hh
  rw [actual_canonical_interaction_gradient hΩ hb hg ξ hξ.1 hinj i,hh,
    canonicalRobin_smoothGrad_eq_twice_regular hΩ hb hg (hξ.1 i)]
  simp only [one_smul,canonicalOffDiagonalGradient]
  rw [←Finset.smul_sum]
  module

theorem canonicalConfigurationPhi_contDiffAt {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x) {ξ:Fin N→E}
    (hξ:ξ∈admissibleConfigurations N Ω) (i:Fin N) :
    ContDiffAt ℝ 1 (fun β=>configurationPhi (canonicalRobin hΩ hb hg)
      (fun x q=>canonicalGreen hΩ hb hg (x,q)) β i) ξ := by
  apply configurationPhi_contDiffAt
  · intro j
    exact (canonicalRobin_contDiffOn_one hΩ hb hg).contDiffAt (hΩ.mem_nhds (hξ.1 j))
  · intro j k hjk
    have hopen:IsOpen {z:E×E|z.1∈Ω ∧ z.2∈Ω ∧ z.1≠z.2} :=
      (hΩ.preimage continuous_fst).inter ((hΩ.preimage continuous_snd).inter
        (isOpen_ne_fun continuous_fst continuous_snd))
    exact (canonicalGreen_contDiffOn_one hΩ hb hg).contDiffAt
      (hopen.mem_nhds ⟨hξ.1 j,hξ.1 k,hξ.2 j k hjk⟩)

theorem canonicalRefinedInteractionTerm_contDiffAt {N:ℕ} {Ω:Set E}
    [CompactSpace (closure Ω)] (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) {ξ:Fin N→E}
    (hξ:ξ∈admissibleConfigurations N Ω) (i:Fin N) :
    ContDiffAt ℝ 1 (fun β=>canonicalRefinedInteractionTerm hΩ hb hg β i) ξ := by
  apply ContDiffAt.sum
  intro j hj
  exact ((canonicalConfigurationPhi_contDiffAt hΩ hb hg hξ j).sub
    (canonicalConfigurationPhi_contDiffAt hΩ hb hg hξ i)).smul
      (canonicalOffDiagonalGradient_contDiffAt hΩ hb hg hholder hα₀ hα₀1 hξ (Finset.ne_of_mem_erase hj).symm)

end PlanarArxiv.Construction
