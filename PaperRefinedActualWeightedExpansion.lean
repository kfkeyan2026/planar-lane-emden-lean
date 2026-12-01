import RefinedActualWeightedExpansion
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperRefinedActualNormalization
import PaperRefinedInteractionKernels
import RefinedWeightedFirstJet

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter
open scoped Topology ContDiff BigOperators
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ReducedEquations
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching Matching.C1Algebra MatchingGreen ProjectionCell Geometric
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The exact weighted reduced field has the manuscript's genuine C1
expansion of order p^-2. Every scalar coefficient and every Green mixed
derivative comes from the actual canonical objects. -/
theorem uniform_actual_weighted_reduced_expansion {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u:ℝ} (hJ:ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀:0<k₀) (hk:k₀≤k₁)
    {K:Set (Fin N→E)} (hK:IsCompact K) (hsub:K⊆admissibleConfigurations N Ω) :
    ∃P C:ℝ,1<P ∧ 0<C ∧ ∀p κ:ℝ,P≤p→κ∈Icc k₀ k₁→∀hp:1<p,∀hq:1<κ*p,
      ∀z:(Fin N→E)→Fin N→ℝ×ℝ,∀ξ∈K,
      (∀ᶠ β in 𝓝 ξ,‖z β-leadingConfiguration κ (canonicalRobin hΩ hb hg)
        (fun x q=>canonicalGreen hΩ hb hg (x,q)) β‖≤1 ∧
        matchingSystem p κ (canonicalRobin hΩ hb hg)
          (fun x q=>canonicalGreen hΩ hb hg (x,q)) β (z β)=0)→∀i,
      let α:=fun β j=>exactOuterAlpha p κ (z β j).1 (z β j).2 hp hq
      let β:=fun y j=>exactOuterBeta p κ (z y j).1 (z y j).2 hp hq
      let H:=fun y=>canonicalWeightedReducedField hΩ hb hg y (α y) (β y) i-
        canonicalInteractionGradient hΩ hb hg y i+
        (4*Real.pi*(1+1/κ)/p) • canonicalRefinedInteractionTerm hΩ hb hg y i
      ContDiffAt ℝ 1 H ξ ∧ ‖H ξ‖+‖fderiv ℝ H ξ‖≤C/p^2 := by
  classical
  let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hb.isCompact_closure
  obtain ⟨P₁,A,hP₁,hA,hrat⟩ :=
    uniform_actual_exact_coefficient_ratio_expansion hΩ hb hg hJ hk₀ hk hK hsub
  obtain ⟨P₂,B,b,_hP₂,_hB,hbpos,hreg⟩ :=
    uniform_actual_exact_coefficient_regular_bounds hΩ hb hg hJ hk₀ hk hK hsub
  obtain ⟨M,hM,hkernel⟩ := canonicalOffDiagonalGradient_uniform_first_jet hΩ hb hg hholder hα₀ hα₀1 hK hsub
  refine ⟨max P₁ P₂,6*(N:ℝ)*A*M+1,hP₁.trans_le (le_max_left _ _),by positivity,?_⟩
  intro p κ hpP hκ hp hq z ξ hξ hnear i α β H
  have hr := hrat p κ ((le_max_left _ _).trans hpP) hκ hp hq z ξ hξ hnear
  have hc := hreg p κ ((le_max_right _ _).trans hpP) hκ hp hq z ξ hξ hnear
  let d := fun y j=>configurationPhi (canonicalRobin hΩ hb hg)
    (fun x q=>canonicalGreen hΩ hb hg (x,q)) y j-
    configurationPhi (canonicalRobin hΩ hb hg) (fun x q=>canonicalGreen hΩ hb hg (x,q)) y i
  let e := fun j y=>(α y j/α y i-1-4*Real.pi/(κ*p)*d y j)+
    (β y j/β y i-1-4*Real.pi/p*d y j)
  let G := fun j y=>canonicalOffDiagonalGradient hΩ hb hg y i j
  let S := Finset.univ.erase i
  have he j : BoundAt (e j) ξ (2*A/p^2) := by
    have hh := boundAt_add (hr i j).1 (hr i j).2
    convert hh using 1
    ring
  have hGc j (hj:j∈S) : ContDiffAt ℝ 1 (G j) ξ :=
    canonicalOffDiagonalGradient_contDiffAt hΩ hb hg hholder hα₀ hα₀1 (hsub hξ) (Finset.ne_of_mem_erase hj).symm
  have hGnorm j (hj:j∈S) : ‖G j ξ‖+‖fderiv ℝ (G j) ξ‖≤M :=
    hkernel i j (Finset.ne_of_mem_erase hj).symm ξ hξ
  have hsum := finite_smul_first_jet_bound S e G ξ (fun j _=>he j)
    (fun j hj=>(hGc j hj).differentiableAt (by norm_num))
    (fun j hj=>(le_add_of_nonneg_right (norm_nonneg _)).trans (hGnorm j hj))
    (fun j hj=>(le_add_of_nonneg_left (norm_nonneg _)).trans (hGnorm j hj))
  have hα : ContDiffAt ℝ 1 α ξ := contDiffAt_pi.mpr (fun j=>(hc j).1)
  have hβ : ContDiffAt ℝ 1 β ξ := contDiffAt_pi.mpr (fun j=>(hc j).2.1)
  have hαi : α ξ i≠0 := (hbpos.trans_le (hc i).2.2.1).ne'
  have hβi : β ξ i≠0 := (hbpos.trans_le (hc i).2.2.2.1).ne'
  have hec j : ContDiffAt ℝ 1 (e j) ξ := by
    have hd := (canonicalConfigurationPhi_contDiffAt hΩ hb hg (hsub hξ) j).sub
      (canonicalConfigurationPhi_contDiffAt hΩ hb hg (hsub hξ) i)
    exact ((((contDiffAt_pi.mp hα) j).div ((contDiffAt_pi.mp hα) i) hαi).sub
      contDiffAt_const |>.sub (contDiffAt_const.mul hd)).add
      ((((contDiffAt_pi.mp hβ) j).div ((contDiffAt_pi.mp hβ) i) hβi).sub
        contDiffAt_const |>.sub (contDiffAt_const.mul hd))
  have hsumc : ContDiffAt ℝ 1 (fun y=>-(∑j∈S,e j y • G j y)) ξ :=
    (ContDiffAt.sum (fun j hj=>(hec j).smul (hGc j hj))).neg
  have hident : H =ᶠ[𝓝 ξ] (fun y=>-(∑j∈S,e j y • G j y)) := by
    filter_upwards [(admissibleConfigurations_isOpen hΩ).mem_nhds (hsub hξ)] with y hy
    dsimp only [H]
    rw [canonical_interaction_gradient_explicit hΩ hb hg hy i]
    have hscalar : 4*Real.pi*(1+1/κ)/p=4*Real.pi/(κ*p)+4*Real.pi/p := by ring
    rw [hscalar]
    exact weighted_reduced_expansion_identity S _ (fun j=>α y j/α y i)
      (fun j=>β y j/β y i) (d y) (fun j=>G j y) _ _
  refine ⟨hsumc.congr_of_eventuallyEq hident,?_⟩
  have hneg : fderiv ℝ (fun y=>-(∑j∈S,e j y • G j y)) ξ =
      -fderiv ℝ (fun y=>∑j∈S,e j y • G j y) ξ := by
    convert! hsum.1.hasFDerivAt.neg.fderiv using 1
  rw [hident.eq_of_nhds,hident.fderiv_eq,hneg,norm_neg,norm_neg]
  have hcard : (S.card:ℝ)≤N := by
    have hh:S.card≤N:=by simpa only [S,Finset.card_univ,Fintype.card_fin] using
      (Finset.card_le_card (Finset.erase_subset i (Finset.univ:Finset (Fin N))))
    exact_mod_cast hh
  calc
    _ ≤ 3*(S.card:ℝ)*(2*A/p^2)*M := hsum.2
    _ ≤ 3*(N:ℝ)*(2*A/p^2)*M := by gcongr
    _ = (6*(N:ℝ)*A*M)/p^2 := by ring
    _ ≤ (6*(N:ℝ)*A*M+1)/p^2 := by gcongr; linarith

end PlanarArxiv.Construction
