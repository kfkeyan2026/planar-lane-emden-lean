import FiniteExpansionMomentJointGerm
import FiniteExpansionJointCoefficientCalculus

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter PlanarRadial RadialPower
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting

theorem correctorMomentFamily_joint_contDiffAt (family : ∀ s, Solution s)
    {s : ℝ} (hs : s ∈ finiteMassParameters family) {κ : ℝ} (hκ : 0 < κ) (N : ℕ) :
    ContDiffAt ℝ N (fun p : ℝ×ℝ => correctorMomentFamily family p.1 p.2) (κ,s) := by
  let γ : ℝ×(ℝ×ℝ) → (ℝ×ℝ)×ℝ := fun z => ((z.1,z.2.1),z.2.2)
  have hγ : ContDiffAt ℝ (N+2) γ 0 :=
    (contDiffAt_fst.prodMk contDiffAt_snd.fst).prodMk contDiffAt_snd.snd
  have hF : ContDiffAt ℝ (N+2) (fun z => (family s).centeredRatioMoments hs κ (γ z)) 0 := by
    have hh := (family s).centeredRatioMoments_contDiffAt hs hκ (N+2)
    have hγ0 : γ 0=0 := rfl
    rw [←hγ0] at hh
    exact hh.comp 0 hγ
  have hc := half_second_aux_parameter_contDiffAt N hF
  have he : (fun p : ℝ×ℝ => (family s).shiftedRatioMomentCoefficient hs (κ+p.1) p.2)
      =ᶠ[𝓝 0] (fun p => correctorMomentFamily family (κ+p.1) (s+p.2)) := by
    filter_upwards [shiftedRatioMoments_joint_first_jet_matches_family family hs hκ] with p hp
    exact hp.2
  have hc' : ContDiffAt ℝ N (fun p : ℝ×ℝ => correctorMomentFamily family (κ+p.1) (s+p.2)) 0 :=
    hc.congr_of_eventuallyEq he.symm
  have hzero : ((κ-κ),(s-s))=(0:ℝ×ℝ) := by simp
  rw [←hzero] at hc'
  have hh := hc'.comp (f := fun p : ℝ×ℝ => (p.1-κ,p.2-s)) (κ,s)
    ((contDiffAt_fst.sub contDiffAt_const).prodMk (contDiffAt_snd.sub contDiffAt_const))
  convert! hh using 1
  first | rfl | (funext p; simp)

/-- Literal central derivatives are identified on a joint ratio/shift
neighborhood, not merely separately for each ratio. -/
theorem shiftedRatioMoments_joint_central_jet_matches_family
    (family : ∀ s, Solution s) {s : ℝ}
    (hs : s ∈ finiteMassParameters family) {κ₀ : ℝ} (hκ₀ : 0 < κ₀) :
    ∀ᶠ p : ℝ×ℝ in 𝓝 0,
      deriv (fun σ => (family σ).entireMomentTuple) (s+p.2)=
        lastParameterPartial ((family s).centeredRatioMoments hs κ₀) ((0,p.1),p.2) ∧
      deriv (correctorMomentFamily family (κ₀+p.1)) (s+p.2)=
        (1/2:ℝ) • iteratedDeriv 2 (fun t =>
          lastParameterPartial ((family s).centeredRatioMoments hs κ₀) ((t,p.1),p.2)) 0 := by
  have ht : Tendsto (fun p : ℝ×ℝ => (((0:ℝ),p.1),p.2)) (𝓝 0) (𝓝 0) :=
    (continuousAt_const.prodMk continuousAt_fst).prodMk continuousAt_snd
  have hc := ht.eventually
    (((family s).centeredRatioMoments_contDiffAt hs hκ₀ 3).eventually (by simp))
  filter_upwards [hc,eventually_eventually_nhds.mpr
    (shiftedRatioMoments_joint_first_jet_matches_family family hs hκ₀)] with p hp hpgerm
  have hline : Tendsto (fun τ : ℝ => (p.1,τ)) (𝓝 p.2) (𝓝 p) :=
    continuousAt_const.prodMk continuousAt_id
  have hvalue : (fun τ => (family s).ratioBranchMoments hs (κ₀+p.1) (0,τ))
      =ᶠ[𝓝 p.2] (fun τ => (family (s+τ)).entireMomentTuple) := by
    filter_upwards [hline.eventually hpgerm] with τ hτ
    exact hτ.1
  have hcoeff : (fun τ => (family s).shiftedRatioMomentCoefficient hs (κ₀+p.1) τ)
      =ᶠ[𝓝 p.2] (fun τ => correctorMomentFamily family (κ₀+p.1) (s+τ)) := by
    filter_upwards [hline.eventually hpgerm] with τ hτ
    exact hτ.2
  have hslice : ContDiffAt ℝ 3 ((family s).ratioBranchMoments hs (κ₀+p.1)) (0,p.2) :=
    hp.comp (f := fun z : ℝ×ℝ => ((z.1,p.1),z.2)) (0,p.2)
      ((contDiffAt_fst.prodMk contDiffAt_const).prodMk contDiffAt_snd)
  have hcd := half_second_parameter_coefficient_hasDerivAt_point hslice
  have hcd' := hcd.congr_of_eventuallyEq hcoeff.symm
  constructor
  · have hh := hvalue.deriv_eq
    have hshift := deriv_comp_const_add (fun σ => (family σ).entireMomentTuple) s p.2
    exact hshift.symm.trans hh.symm
  · have hh := hcd'.deriv
    rw [deriv_comp_const_add] at hh
    exact hh

end RadialShooting

#print axioms RadialShooting.correctorMomentFamily_joint_contDiffAt
#print axioms RadialShooting.shiftedRatioMoments_joint_central_jet_matches_family
