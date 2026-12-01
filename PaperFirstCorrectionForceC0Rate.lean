import FirstCorrectionForceC0Rate
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperRefinedInteractionKernels
import UniqueReducedZeroC1Stability

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped Topology ContDiff
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ReducedEquations
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching MatchingGreen ReducedC1 ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem canonicalRefinedInteractionTerm_uniform_bound {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {K:Set (Fin N→E)} (hK:IsCompact K) (hsub:K⊆admissibleConfigurations N Ω) :
    ∃M:ℝ,0<M ∧ ∀ξ∈K,‖canonicalRefinedInteractionTerm hΩ hb hg ξ‖≤M := by
  let :CompactSpace (closure Ω):=isCompact_iff_compactSpace.mp hb.isCompact_closure
  have hc:ContinuousOn (canonicalRefinedInteractionTerm hΩ hb hg) K:=by
    intro ξ hξ
    exact (contDiffAt_pi.mpr (fun i=>canonicalRefinedInteractionTerm_contDiffAt
      hΩ hb hg hholder hα₀ hα₀1 (hsub hξ) i)).continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩:=hK.exists_bound_of_continuousOn hc
  refine ⟨1+|M|,by positivity,?_⟩
  intro ξ hξ
  exact (hM ξ hξ).trans (by linarith [le_abs_self M])

/-- The actual refined C1 remainder gives a uniform O(1/p) C0
approximation, suitable for selecting zeros of that same force family. -/
theorem refined_configuration_expansion_C0_rate {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {K:Set (Fin N→E)} (hK:IsCompact K) (hsub:K⊆admissibleConfigurations N Ω)
    {k₀ C:ℝ} (hk₀:0<k₀) (hC:0<C) :
    ∃D:ℝ,0<D ∧ ∀p κ:ℝ,1<p→k₀≤κ→∀F:(Fin N→E)→Fin N→E,
      let R:=fun ξ i=>F ξ i-canonicalInteractionGradient hΩ hb hg ξ i+
        (4*Real.pi*(1+1/κ)/p) • canonicalRefinedInteractionTerm hΩ hb hg ξ i
      (∀ξ∈K,ContDiffAt ℝ 1 R ξ)→configurationC1Error K R 0≤C/p^2→
      ∀ξ∈K,‖F ξ-canonicalInteractionGradient hΩ hb hg ξ‖≤D/p := by
  obtain ⟨M,hM,hbound⟩:=canonicalRefinedInteractionTerm_uniform_bound hΩ hb hg hholder hα₀ hα₀1 hK hsub
  let D:=C+4*Real.pi*(1+1/k₀)*M
  refine ⟨D,by dsimp [D]; positivity,?_⟩
  intro p κ hp hκ F R hR herr ξ hξ
  have hp0:0<p:=zero_lt_one.trans hp
  have hk:0<κ:=hk₀.trans_le hκ
  have hc:0≤4*Real.pi*(1+1/κ)/p:=by positivity
  have hs:4*Real.pi*(1+1/κ)/p≤4*Real.pi*(1+1/k₀)/p:=by
    gcongr
  have hpoint:‖R ξ‖≤C/p^2:=by
    have hh:=(configurationC1Error_pointwise (G:=0) hK hR (fun _ _=>contDiffAt_const) hξ).1
    simpa only [Pi.zero_apply,sub_zero] using hh.trans herr
  have hid:F ξ-canonicalInteractionGradient hΩ hb hg ξ=
      R ξ-(4*Real.pi*(1+1/κ)/p) • canonicalRefinedInteractionTerm hΩ hb hg ξ:=by
    funext i
    dsimp only [R,Pi.sub_apply,Pi.smul_apply]
    abel
  have hpsq:p≤p^2:=by nlinarith
  calc
    _ = ‖R ξ-(4*Real.pi*(1+1/κ)/p) • canonicalRefinedInteractionTerm hΩ hb hg ξ‖:=by rw [hid]
    _ ≤ ‖R ξ‖+‖(4*Real.pi*(1+1/κ)/p) • canonicalRefinedInteractionTerm hΩ hb hg ξ‖:=norm_sub_le _ _
    _ = ‖R ξ‖+(4*Real.pi*(1+1/κ)/p)*‖canonicalRefinedInteractionTerm hΩ hb hg ξ‖:=by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hc]
    _ ≤ C/p^2+(4*Real.pi*(1+1/k₀)/p)*M:=
      add_le_add hpoint (mul_le_mul hs (hbound ξ hξ) (norm_nonneg _) (by positivity))
    _ ≤ C/p+(4*Real.pi*(1+1/k₀)/p)*M:=
      add_le_add_left (div_le_div_of_nonneg_left hC.le hp0 hpsq) _
    _ = D/p:=by dsimp [D]; ring

end PlanarArxiv.Construction
