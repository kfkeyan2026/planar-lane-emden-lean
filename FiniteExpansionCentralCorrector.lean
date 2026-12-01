import FiniteExpansionCorrectorGerm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting

theorem correctorPairFamily_shift_hasDerivAt (family : ∀ s, Solution s)
    {s : ℝ} (hs : s ∈ finiteMassParameters family) {κ : ℝ} (hκ : 0 < κ)
    {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt (fun τ => correctorPairFamily family κ (s+τ) r)
      ((family s).realPairEvaluation hs r ((family s).ratioCentralCoefficient hs κ)) 0 := by
  have he : (fun τ => (family s).realPairEvaluation hs r ((family s).shiftedRatioCoefficient hs κ τ))
      =ᶠ[𝓝 0] (fun τ => correctorPairFamily family κ (s+τ) r) := by
    filter_upwards [shiftedRatioCoefficient_matches_corrector_family family hs hκ] with τ hτ
    exact hτ r hr
  exact (((family s).realPairEvaluation hs r).hasFDerivAt.comp_hasDerivAt 0
    ((family s).shiftedRatioCoefficient_hasDerivAt hs κ)).congr_of_eventuallyEq he.symm

theorem correctorPairFamily_shift_contDiffAt (family : ∀ s, Solution s)
    {s : ℝ} (hs : s ∈ finiteMassParameters family) {κ : ℝ} (hκ : 0 < κ)
    {r : ℝ} (hr : 0 ≤ r) (N : ℕ) :
    ContDiffAt ℝ N (fun τ => correctorPairFamily family κ (s+τ) r) 0 := by
  have he : (fun τ => (family s).realPairEvaluation hs r ((family s).shiftedRatioCoefficient hs κ τ))
      =ᶠ[𝓝 0] (fun τ => correctorPairFamily family κ (s+τ) r) := by
    filter_upwards [shiftedRatioCoefficient_matches_corrector_family family hs hκ] with τ hτ
    exact hτ r hr
  exact (((family s).realPairEvaluation hs r).contDiff.contDiffAt.comp 0
    ((family s).shiftedRatioCoefficient_contDiffAt hs κ N)).congr_of_eventuallyEq he.symm

theorem correctorPairFamily_hasDerivAt (family : ∀ s, Solution s)
    {s : ℝ} (hs : s ∈ finiteMassParameters family) {κ : ℝ} (hκ : 0 < κ)
    {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt (fun σ => correctorPairFamily family κ σ r)
      ((family s).realPairEvaluation hs r ((family s).ratioCentralCoefficient hs κ)) s := by
  have hshift := correctorPairFamily_shift_hasDerivAt family hs hκ hr
  have hshift' : HasDerivAt (fun τ => correctorPairFamily family κ (s+τ) r)
      ((family s).realPairEvaluation hs r ((family s).ratioCentralCoefficient hs κ)) (s-s) := by
    simpa only [sub_self] using hshift
  have hh := hshift'.comp_sub_const s s
  convert! hh using 1
  simp

theorem correctorPairFamily_contDiffAt (family : ∀ s, Solution s)
    {s : ℝ} (hs : s ∈ finiteMassParameters family) {κ : ℝ} (hκ : 0 < κ)
    {r : ℝ} (hr : 0 ≤ r) (N : ℕ) :
    ContDiffAt ℝ N (fun σ => correctorPairFamily family κ σ r) s := by
  have hc : ContDiffAt ℝ N (fun τ => correctorPairFamily family κ (s+τ) r) (s-s) := by
    simpa only [sub_self] using correctorPairFamily_shift_contDiffAt family hs hκ hr N
  have hh := hc.comp
    (f := fun σ : ℝ => σ-s) s (contDiffAt_id.sub contDiffAt_const)
  convert! hh using 1
  simp [Function.comp_def]

end RadialShooting

#print axioms RadialShooting.correctorPairFamily_hasDerivAt
#print axioms RadialShooting.correctorPairFamily_contDiffAt
