import FiniteExpansionCentralMomentGerm

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting

theorem Solution.shiftedRatioMomentCoefficient_contDiffAt {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (κ : ℝ) (N : ℕ) :
    ContDiffAt ℝ N (sol.shiftedRatioMomentCoefficient hs κ) 0 :=
  RadialPower.half_second_parameter_coefficient_contDiffAt N
    (sol.ratioBranchMoments_contDiffAt hs (N+2) κ)

theorem Solution.shiftedRatioMomentCoefficient_hasDerivAt {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (κ : ℝ) :
    HasDerivAt (sol.shiftedRatioMomentCoefficient hs κ) (sol.ratioMomentCentralCoefficient hs κ) 0 :=
  RadialPower.half_second_parameter_coefficient_hasDerivAt
    (sol.ratioBranchMoments_contDiffAt hs 3 κ)

theorem correctorMomentFamily_shift_hasDerivAt (family : ∀ s, Solution s)
    {s : ℝ} (hs : s ∈ finiteMassParameters family) {κ : ℝ} (hκ : 0 < κ) :
    HasDerivAt (fun τ => correctorMomentFamily family κ (s+τ))
      ((family s).ratioMomentCentralCoefficient hs κ) 0 := by
  have he : (family s).shiftedRatioMomentCoefficient hs κ =ᶠ[𝓝 0]
      (fun τ => correctorMomentFamily family κ (s+τ)) := by
    filter_upwards [shiftedRatioMoments_first_jet_matches_family family hs hκ] with τ hτ
    exact hτ.2
  exact ((family s).shiftedRatioMomentCoefficient_hasDerivAt hs κ).congr_of_eventuallyEq he.symm

theorem correctorMomentFamily_hasDerivAt (family : ∀ s, Solution s)
    {s : ℝ} (hs : s ∈ finiteMassParameters family) {κ : ℝ} (hκ : 0 < κ) :
    HasDerivAt (correctorMomentFamily family κ)
      ((family s).ratioMomentCentralCoefficient hs κ) s := by
  have hshift : HasDerivAt (fun τ => correctorMomentFamily family κ (s+τ))
      ((family s).ratioMomentCentralCoefficient hs κ) (s-s) := by
    simpa only [sub_self] using correctorMomentFamily_shift_hasDerivAt family hs hκ
  convert! hshift.comp_sub_const s s using 1
  simp

theorem correctorMomentFamily_contDiffAt (family : ∀ s, Solution s)
    {s : ℝ} (hs : s ∈ finiteMassParameters family) {κ : ℝ} (hκ : 0 < κ) (N : ℕ) :
    ContDiffAt ℝ N (correctorMomentFamily family κ) s := by
  have he : (family s).shiftedRatioMomentCoefficient hs κ =ᶠ[𝓝 0]
      (fun τ => correctorMomentFamily family κ (s+τ)) := by
    filter_upwards [shiftedRatioMoments_first_jet_matches_family family hs hκ] with τ hτ
    exact hτ.2
  have hc : ContDiffAt ℝ N (fun τ => correctorMomentFamily family κ (s+τ)) (s-s) := by
    simpa only [sub_self] using
      ((family s).shiftedRatioMomentCoefficient_contDiffAt hs κ N).congr_of_eventuallyEq he.symm
  have hh := hc.comp (f := fun σ : ℝ => σ-s) s (contDiffAt_id.sub contDiffAt_const)
  convert! hh using 1
  simp [Function.comp_def]

theorem entireMomentFamily_shift_hasDerivAt (family : ∀ s, Solution s)
    {s : ℝ} (hs : s ∈ finiteMassParameters family) {κ : ℝ} (hκ : 0 < κ) :
    HasDerivAt (fun τ => (family (s+τ)).entireMomentTuple)
      ((family s).ratioMomentCentralDerivative hs κ 0) 0 := by
  have hc : ContDiffAt ℝ 1 (fun τ => (family s).ratioBranchMoments hs κ (0,τ)) 0 :=
    ((family s).ratioBranchMoments_contDiffAt hs 1 κ).comp
      (f := fun τ : ℝ => ((0:ℝ),τ)) 0 (contDiffAt_const.prodMk contDiffAt_id)
  have hd : HasDerivAt (fun τ => (family s).ratioBranchMoments hs κ (0,τ))
      ((family s).ratioMomentCentralDerivative hs κ 0) 0 :=
    (hc.differentiableAt (by norm_num)).hasDerivAt
  have he : (fun τ => (family s).ratioBranchMoments hs κ (0,τ)) =ᶠ[𝓝 0]
      (fun τ => (family (s+τ)).entireMomentTuple) := by
    filter_upwards [shiftedRatioMoments_first_jet_matches_family family hs hκ] with τ hτ
    exact hτ.1
  exact hd.congr_of_eventuallyEq he.symm

theorem entireMomentFamily_hasDerivAt (family : ∀ s, Solution s)
    {s : ℝ} (hs : s ∈ finiteMassParameters family) {κ : ℝ} (hκ : 0 < κ) :
    HasDerivAt (fun σ => (family σ).entireMomentTuple)
      ((family s).ratioMomentCentralDerivative hs κ 0) s := by
  have hshift : HasDerivAt (fun τ => (family (s+τ)).entireMomentTuple)
      ((family s).ratioMomentCentralDerivative hs κ 0) (s-s) := by
    simpa only [sub_self] using entireMomentFamily_shift_hasDerivAt family hs hκ
  convert! hshift.comp_sub_const s s using 1
  funext σ
  have he : s+(σ-s)=σ := by ring
  rw [he]

theorem entireMomentFamily_contDiffAt (family : ∀ s, Solution s)
    {s : ℝ} (hs : s ∈ finiteMassParameters family) {κ : ℝ} (hκ : 0 < κ) (N : ℕ) :
    ContDiffAt ℝ N (fun σ => (family σ).entireMomentTuple) s := by
  have hc : ContDiffAt ℝ N (fun τ => (family s).ratioBranchMoments hs κ (0,τ)) 0 :=
    ((family s).ratioBranchMoments_contDiffAt hs N κ).comp
      (f := fun τ : ℝ => ((0:ℝ),τ)) 0 (contDiffAt_const.prodMk contDiffAt_id)
  have he : (fun τ => (family s).ratioBranchMoments hs κ (0,τ)) =ᶠ[𝓝 0]
      (fun τ => (family (s+τ)).entireMomentTuple) := by
    filter_upwards [shiftedRatioMoments_first_jet_matches_family family hs hκ] with τ hτ
    exact hτ.1
  have hc' : ContDiffAt ℝ N (fun τ => (family (s+τ)).entireMomentTuple) (s-s) := by
    simpa only [sub_self] using hc.congr_of_eventuallyEq he.symm
  have hh := hc'.comp (f := fun σ : ℝ => σ-s) s (contDiffAt_id.sub contDiffAt_const)
  convert! hh using 1
  funext σ
  have heq : s+(σ-s)=σ := by ring
  exact congrArg (fun t => (family t).entireMomentTuple) heq.symm

end RadialShooting

#print axioms RadialShooting.correctorMomentFamily_hasDerivAt
#print axioms RadialShooting.correctorMomentFamily_contDiffAt
#print axioms RadialShooting.entireMomentFamily_hasDerivAt
#print axioms RadialShooting.entireMomentFamily_contDiffAt
