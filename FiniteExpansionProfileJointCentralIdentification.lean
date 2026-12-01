import FiniteExpansionProfileJointGerm
import FiniteExpansionJointCoefficientCalculus

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
open Set Filter PlanarRadial RadialPower
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting

/-- Actual entire and corrector initial-value derivatives on one joint
ratio/initial-shift neighborhood, simultaneously at all radii. -/
theorem shiftedRatioBranch_joint_central_hasDerivAt
    (family : ∀ s, Solution s) {s : ℝ}
    (hs : s ∈ finiteMassParameters family) {κ₀ : ℝ} (hκ₀ : 0 < κ₀) :
    ∀ᶠ p : ℝ×ℝ in 𝓝 0, ∀ r ≥ 0,
      HasDerivAt (fun σ => ((family σ).u r,(family σ).v r))
        ((family s).realPairEvaluation hs r
          (lastParameterPartial ((family s).centeredRatioBranch hs κ₀) ((0,p.1),p.2))) (s+p.2) ∧
      HasDerivAt (fun σ => correctorPairFamily family (κ₀+p.1) σ r)
        ((family s).realPairEvaluation hs r ((1/2:ℝ) • iteratedDeriv 2 (fun t =>
          lastParameterPartial ((family s).centeredRatioBranch hs κ₀) ((t,p.1),p.2)) 0)) (s+p.2) := by
  have ht : Tendsto (fun p : ℝ×ℝ => (((0:ℝ),p.1),p.2)) (𝓝 0) (𝓝 0) :=
    (continuousAt_const.prodMk continuousAt_fst).prodMk continuousAt_snd
  have hc := ht.eventually
    (((family s).centeredRatioBranch_contDiffAt hs hκ₀ 3).eventually (by simp))
  filter_upwards [hc,eventually_eventually_nhds.mpr
    (shiftedRatioBranch_joint_first_jet_matches_family family hs hκ₀)] with p hp hpgerm
  intro r hr
  let A := (family s).realPairEvaluation hs r
  have hline : Tendsto (fun τ : ℝ => (p.1,τ)) (𝓝 p.2) (𝓝 p) :=
    continuousAt_const.prodMk continuousAt_id
  have hvalue : (fun τ => A ((family s).ratioSquaredBranch hs (κ₀+p.1) (0,τ))+
        ((family s).u r,(family s).v r))
      =ᶠ[𝓝 p.2] (fun τ => ((family (s+τ)).u r,(family (s+τ)).v r)) := by
    filter_upwards [hline.eventually hpgerm] with τ hτ
    exact (hτ r hr).1
  have hcoeff : (fun τ => A ((family s).shiftedRatioCoefficient hs (κ₀+p.1) τ))
      =ᶠ[𝓝 p.2] (fun τ => correctorPairFamily family (κ₀+p.1) (s+τ) r) := by
    filter_upwards [hline.eventually hpgerm] with τ hτ
    exact (hτ r hr).2
  have hslice : ContDiffAt ℝ 3 ((family s).ratioSquaredBranch hs (κ₀+p.1)) (0,p.2) :=
    hp.comp (f := fun z : ℝ×ℝ => ((z.1,p.1),z.2)) (0,p.2)
      ((contDiffAt_fst.prodMk contDiffAt_const).prodMk contDiffAt_snd)
  have hv : ContDiffAt ℝ 3 (fun τ => (family s).ratioSquaredBranch hs (κ₀+p.1) (0,τ)) p.2 :=
    hslice.comp (f := fun τ : ℝ => ((0:ℝ),τ)) p.2
      (contDiffAt_const.prodMk contDiffAt_id)
  have hdv := (hv.differentiableAt (by norm_num)).hasDerivAt
  have hdv' := ((A.hasFDerivAt.comp_hasDerivAt p.2 hdv).add_const
    ((family s).u r,(family s).v r)).congr_of_eventuallyEq hvalue.symm
  have hdc := half_second_parameter_coefficient_hasDerivAt_point hslice
  have hdc' := (A.hasFDerivAt.comp_hasDerivAt p.2 hdc).congr_of_eventuallyEq hcoeff.symm
  have hpoint : s+p.2-s=p.2 := by ring
  constructor
  · rw [←hpoint] at hdv'
    convert! hdv'.comp_sub_const (s+p.2) s using 1
    · funext σ
      rw [show s+(σ-s)=σ by ring]
    · simp only [hpoint,A,lastParameterPartial,Solution.centeredRatioBranch]
  · rw [←hpoint] at hdc'
    convert! hdc'.comp_sub_const (s+p.2) s using 1
    · funext σ
      rw [show s+(σ-s)=σ by ring]
    · simp only [hpoint,A,lastParameterPartial,Solution.centeredRatioBranch]

theorem shiftedRatioBranch_joint_central_jet_matches_family
    (family : ∀ s, Solution s) {s : ℝ}
    (hs : s ∈ finiteMassParameters family) {κ₀ : ℝ} (hκ₀ : 0 < κ₀) :
    ∀ᶠ p : ℝ×ℝ in 𝓝 0, ∀ r ≥ 0,
      deriv (fun σ => ((family σ).u r,(family σ).v r)) (s+p.2)=
        (family s).realPairEvaluation hs r
          (lastParameterPartial ((family s).centeredRatioBranch hs κ₀) ((0,p.1),p.2)) ∧
      deriv (fun σ => correctorPairFamily family (κ₀+p.1) σ r) (s+p.2)=
        (family s).realPairEvaluation hs r ((1/2:ℝ) • iteratedDeriv 2 (fun t =>
          lastParameterPartial ((family s).centeredRatioBranch hs κ₀) ((t,p.1),p.2)) 0) := by
  filter_upwards [shiftedRatioBranch_joint_central_hasDerivAt family hs hκ₀] with p hp
  exact fun r hr => ⟨(hp r hr).1.deriv,(hp r hr).2.deriv⟩

end RadialShooting

#print axioms RadialShooting.shiftedRatioBranch_joint_central_hasDerivAt
#print axioms RadialShooting.shiftedRatioBranch_joint_central_jet_matches_family
