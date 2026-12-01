import FiniteExpansionCentralMomentDerivatives
import FinitePowerTail

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

/-- All four physical moment integrands really are integrable on a
neighborhood of the initial value, for sufficiently small reciprocal exponent. -/
theorem finiteMomentFamily_integrable_near_center (s : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ ∈ Ioc 0 δ, ∀ σ : ℝ, |σ-s| ≤ 1 →
      ∀ a : PowerSolution (1/ρ) (κ/ρ) σ,
      IntegrableOn (fun r => r*powerSource (1/ρ) (a.v r)) (Ioi 0) ∧
      IntegrableOn (fun r => r*powerSource (κ/ρ) (a.u r)) (Ioi 0) ∧
      IntegrableOn (fun r => r*Real.log r*powerSource (1/ρ) (a.v r)) (Ioi 0) ∧
      IntegrableOn (fun r => r*Real.log r*powerSource (κ/ρ) (a.u r)) (Ioi 0) := by
  have hden : 0 < |s|+2 := by positivity
  refine ⟨κ/(|s|+2),div_pos hκ hden,?_⟩
  intro ρ hρ σ hσ a
  have hmul : ρ*(|s|+2) ≤ κ := (le_div_iff₀ hden).mp hρ.2
  have hqbound : |s|+2 ≤ κ/ρ := (le_div_iff₀ hρ.1).mpr (by nlinarith)
  have hlower : -(κ/ρ) < σ := by
    have hsub := (abs_le.mp hσ).1
    have hsabs := neg_abs_le s
    linarith
  have htail := a.exact_logarithmic_tail (one_div_pos.mpr hρ.1) (div_pos hκ hρ.1) hlower
  exact ⟨htail.1,htail.2.1,htail.2.2.1,htail.2.2.2.1⟩

/-- No parameter regularity is assumed of the selected actual finite
solution family: equality with the genuine branch proves its moment derivative. -/
theorem finiteMomentFamily_hasDerivAt_from_ratioBranch (family : ∀ s, RadialShooting.Solution s)
    {s : ℝ} (hs : s ∈ finiteMassParameters family) {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ ∈ Ioc 0 δ,
      ∀ powerFamily : ∀ σ, PowerSolution (1/ρ) (κ/ρ) σ,
      HasDerivAt (fun σ => (powerFamily σ).momentTuple)
        ((family s).ratioMomentCentralDerivative hs κ (Real.sqrt ρ)) s := by
  change FiniteMass (family s) at hs
  obtain ⟨δ,hδ,hmatch⟩ := ratioMoments_match_power_family family hs hκ
  have hroot : Tendsto (fun ρ : ℝ => (Real.sqrt ρ,(0:ℝ))) (𝓝 0) (𝓝 0) := by
    convert! (Real.continuous_sqrt.continuousAt.prodMk continuousAt_const :
      ContinuousAt (fun ρ : ℝ => (Real.sqrt ρ,(0:ℝ))) 0).tendsto using 1
    simp
    rfl
  have hregular := hroot.eventually
    (((family s).ratioBranchMoments_contDiffAt hs 1 κ).eventually (by simp))
  obtain ⟨ε,hε,hεreg⟩ := Metric.mem_nhds_iff.mp hregular
  refine ⟨min δ (ε/2),lt_min hδ (by positivity),?_⟩
  intro ρ hρ powerFamily
  have hρδ : ρ ≤ δ := hρ.2.trans (min_le_left _ _)
  have hρε : ρ < ε := lt_of_le_of_lt (hρ.2.trans (min_le_right _ _)) (by linarith)
  have hreg : ContDiffAt ℝ 1 ((family s).ratioBranchMoments hs κ) (Real.sqrt ρ,0) :=
    hεreg (show ρ ∈ Metric.ball (0:ℝ) ε by
      simpa only [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos hρ.1] using hρε)
  have hc : ContDiffAt ℝ 1 (fun τ => (family s).ratioBranchMoments hs κ (Real.sqrt ρ,τ)) 0 :=
    hreg.comp (f := fun τ : ℝ => (Real.sqrt ρ,τ)) 0 (contDiffAt_const.prodMk contDiffAt_id)
  have hd : HasDerivAt (fun τ => (family s).ratioBranchMoments hs κ (Real.sqrt ρ,τ))
      ((family s).ratioMomentCentralDerivative hs κ (Real.sqrt ρ)) 0 :=
    (hc.differentiableAt (by norm_num)).hasDerivAt
  have he : (fun τ => (family s).ratioBranchMoments hs κ (Real.sqrt ρ,τ))
      =ᶠ[𝓝 0] (fun τ => (powerFamily (s+τ)).momentTuple) := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hδ] with τ hτ
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] at hτ
    exact hmatch ρ τ hρ.1 hρδ hτ.le (powerFamily (s+τ))
  have hshift : HasDerivAt (fun τ => (powerFamily (s+τ)).momentTuple)
      ((family s).ratioMomentCentralDerivative hs κ (Real.sqrt ρ)) (s-s) := by
    simpa only [sub_self] using hd.congr_of_eventuallyEq he.symm
  convert! hshift.comp_sub_const s s using 1
  funext σ
  have heq : s+(σ-s)=σ := by ring
  rw [heq]

end RadialPower

#print axioms RadialPower.finiteMomentFamily_hasDerivAt_from_ratioBranch
#print axioms RadialPower.finiteMomentFamily_integrable_near_center
