import FiniteExpansionCentralCorrector

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting

theorem entirePairFamily_shift_hasDerivAt (family : ∀ s, Solution s)
    {s : ℝ} (hs : s ∈ finiteMassParameters family) {κ : ℝ} (hκ : 0 < κ)
    {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt (fun τ => ((family (s+τ)).u r,(family (s+τ)).v r))
      ((family s).realPairEvaluation hs r ((family s).ratioCentralDerivative hs κ 0)) 0 := by
  have hc : ContDiffAt ℝ 1 (fun τ => (family s).ratioSquaredBranch hs κ (0,τ)) 0 :=
    ((family s).ratioSquaredBranch_contDiffAt hs 1 κ).comp
      (f := fun τ : ℝ => ((0:ℝ),τ)) 0 (contDiffAt_const.prodMk contDiffAt_id)
  have hd : HasDerivAt (fun τ => (family s).ratioSquaredBranch hs κ (0,τ))
      ((family s).ratioCentralDerivative hs κ 0) 0 :=
    (hc.differentiableAt (by norm_num)).hasDerivAt
  have he : (fun τ => (family s).realPairEvaluation hs r
        ((family s).ratioSquaredBranch hs κ (0,τ))+((family s).u r,(family s).v r))
      =ᶠ[𝓝 0] (fun τ => ((family (s+τ)).u r,(family (s+τ)).v r)) := by
    filter_upwards [shiftedRatioBranch_zero_matches_entire_family family hs hκ] with τ hτ
    exact hτ r hr
  exact ((((family s).realPairEvaluation hs r).hasFDerivAt.comp_hasDerivAt 0 hd).add_const
    ((family s).u r,(family s).v r)).congr_of_eventuallyEq he.symm

theorem entirePairFamily_hasDerivAt_from_ratioBranch (family : ∀ s, Solution s)
    {s : ℝ} (hs : s ∈ finiteMassParameters family) {κ : ℝ} (hκ : 0 < κ)
    {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt (fun σ => ((family σ).u r,(family σ).v r))
      ((family s).realPairEvaluation hs r ((family s).ratioCentralDerivative hs κ 0)) s := by
  have hshift : HasDerivAt (fun τ => ((family (s+τ)).u r,(family (s+τ)).v r))
      ((family s).realPairEvaluation hs r ((family s).ratioCentralDerivative hs κ 0)) (s-s) := by
    simpa only [sub_self] using entirePairFamily_shift_hasDerivAt family hs hκ hr
  have hh := hshift.comp_sub_const s s
  convert! hh using 1
  funext σ
  have he : s+(σ-s)=σ := by ring
  rw [he]

end RadialShooting

#print axioms RadialShooting.entirePairFamily_shift_hasDerivAt
#print axioms RadialShooting.entirePairFamily_hasDerivAt_from_ratioBranch
