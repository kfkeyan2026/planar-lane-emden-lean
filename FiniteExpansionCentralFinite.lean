import FiniteExpansionCentralEntire

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter PlanarRadial RadialShooting
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

theorem finitePairFamily_hasDerivAt_from_ratioBranch (family : ∀ s, RadialShooting.Solution s)
    {s : ℝ} (hs : s ∈ finiteMassParameters family) {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ ∈ Ioc 0 δ,
      ∀ powerFamily : ∀ σ, PowerSolution (1/ρ) (κ/ρ) σ, ∀ r ≥ 0,
      HasDerivAt (fun σ => ((powerFamily σ).u r,(powerFamily σ).v r))
        ((family s).realPairEvaluation hs r ((family s).ratioCentralDerivative hs κ (Real.sqrt ρ))) s := by
  change FiniteMass (family s) at hs
  obtain ⟨δ,hδ,hmatch⟩ := ratioBranch_matches_power_family family hs hκ
  have hroot : Tendsto (fun ρ : ℝ => (Real.sqrt ρ,(0:ℝ))) (𝓝 0) (𝓝 0) := by
    convert! (Real.continuous_sqrt.continuousAt.prodMk continuousAt_const :
      ContinuousAt (fun ρ : ℝ => (Real.sqrt ρ,(0:ℝ))) 0).tendsto using 1
    simp
    rfl
  have hregular := hroot.eventually (((family s).ratioSquaredBranch_contDiffAt hs 1 κ).eventually (by simp))
  obtain ⟨ε,hε,hεreg⟩ := Metric.mem_nhds_iff.mp hregular
  refine ⟨min δ (ε/2),lt_min hδ (by positivity),?_⟩
  intro ρ hρ powerFamily r hr
  have hρδ : ρ ≤ δ := hρ.2.trans (min_le_left _ _)
  have hρε : ρ < ε := lt_of_le_of_lt (hρ.2.trans (min_le_right _ _)) (by linarith)
  have hreg : ContDiffAt ℝ 1 ((family s).ratioSquaredBranch hs κ) (Real.sqrt ρ,0) :=
    hεreg (show ρ ∈ Metric.ball (0:ℝ) ε by
    simpa only [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos hρ.1] using hρε)
  have hc : ContDiffAt ℝ 1 (fun τ => (family s).ratioSquaredBranch hs κ (Real.sqrt ρ,τ)) 0 :=
    hreg.comp (f := fun τ : ℝ => (Real.sqrt ρ,τ)) 0 (contDiffAt_const.prodMk contDiffAt_id)
  have hd : HasDerivAt (fun τ => (family s).ratioSquaredBranch hs κ (Real.sqrt ρ,τ))
      ((family s).ratioCentralDerivative hs κ (Real.sqrt ρ)) 0 :=
    (hc.differentiableAt (by norm_num)).hasDerivAt
  have he : (fun τ => (family s).realPairEvaluation hs r
        ((family s).ratioSquaredBranch hs κ (Real.sqrt ρ,τ))+((family s).u r,(family s).v r))
      =ᶠ[𝓝 0] (fun τ => ((powerFamily (s+τ)).u r,(powerFamily (s+τ)).v r)) := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hδ] with τ hτ
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] at hτ
    have hh := hmatch ρ τ hρ.1 hρδ hτ.le (powerFamily (s+τ)) r hr
    rw [Solution.realPairEvaluation_apply]
    apply Prod.ext
    · change weightedProfileReal _ (((family s).ratioSquaredBranch hs κ (Real.sqrt ρ,τ)).1) r+
        (family s).u r=(powerFamily (s+τ)).u r
      rw [hh.1]
      ring
    · change weightedProfileReal _ (((family s).ratioSquaredBranch hs κ (Real.sqrt ρ,τ)).2) r+
        (family s).v r=(powerFamily (s+τ)).v r
      rw [hh.2]
      ring
  have hshift := ((((family s).realPairEvaluation hs r).hasFDerivAt.comp_hasDerivAt 0 hd).add_const
    ((family s).u r,(family s).v r)).congr_of_eventuallyEq he.symm
  have hshift' : HasDerivAt (fun τ => ((powerFamily (s+τ)).u r,(powerFamily (s+τ)).v r))
      ((family s).realPairEvaluation hs r ((family s).ratioCentralDerivative hs κ (Real.sqrt ρ))) (s-s) := by
    simpa only [sub_self] using hshift
  convert! hshift'.comp_sub_const s s using 1
  funext σ
  have heq : s+(σ-s)=σ := by ring
  rw [heq]

end RadialPower

#print axioms RadialPower.finitePairFamily_hasDerivAt_from_ratioBranch
