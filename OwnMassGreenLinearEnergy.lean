import OwnMassGreenOrderedLinear
import LeastEnergyMaximumFromEnergy

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace PlanarPDE.OwnMassGreen
open EnergyGrowth CommonConcentration AllPathSourceRobin NormalizedBoundary LeastEnergy.Actual
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

private def orderedSolution {D : Domain} {p q : ℝ} (Z : Solution D p q) :
    Solution D (min p q) (max p q) :=
  if h : p≤q then
    { u := Z.u, v := Z.v, continuous_u := Z.continuous_u, continuous_v := Z.continuous_v
      smooth_u := Z.smooth_u, smooth_v := Z.smooth_v
      positive_u := Z.positive_u, positive_v := Z.positive_v
      boundary_u := Z.boundary_u, boundary_v := Z.boundary_v
      equation_u := by simpa only [min_eq_left h] using Z.equation_u
      equation_v := by simpa only [max_eq_right h] using Z.equation_v }
  else
    { u := Z.v, v := Z.u, continuous_u := Z.continuous_v, continuous_v := Z.continuous_u
      smooth_u := Z.smooth_v, smooth_v := Z.smooth_u
      positive_u := Z.positive_v, positive_v := Z.positive_u
      boundary_u := Z.boundary_v, boundary_v := Z.boundary_u
      equation_u := by simpa only [min_eq_right (le_of_not_ge h)] using Z.equation_v
      equation_v := by simpa only [max_eq_left (le_of_not_ge h)] using Z.equation_u }
private theorem orderedSolution_energy {D : Domain} {p q : ℝ} (Z : Solution D p q) :
    solutionEnergy (orderedSolution Z)=solutionEnergy Z := by
  by_cases h : p≤q
  · simp [orderedSolution,h,solutionEnergy]
  · simp only [orderedSolution,dif_neg h,solutionEnergy]
    apply integral_congr_ae
    exact Eventually.of_forall fun x=>real_inner_comm _ _

private theorem orderedSolution_pair {D : Domain} {p q : ℝ} (Z : Solution D p q) (x : Plane) :
    |(orderedSolution Z).u x|+|(orderedSolution Z).v x|=|Z.u x|+|Z.v x| := by
  by_cases h : p≤q
  · simp [orderedSolution,h]
  · simp [orderedSolution,h,add_comm]

/-- Arbitrarily changing exponent ordering is handled on the original
path by pointwise exchange of the actual PDE pair. No subsequence is
discarded, and the same actual energy and both original components remain. -/
theorem actual_components_offpole_linear_energy (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (p q : ℕ→ℝ) (hp : ∀n,2≤p n) (hq : ∀n,2≤q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n))
    (hEt : Tendsto (fun n=>(2*p n*q n/(p n+q n))*solutionEnergy (Z n))
      atTop (𝓝 (8*Real.pi*Real.exp 1))) (a : closure D.region)
    (hV : Tendsto (fun n=>domainPowerClosureProbability D (Z n).v
      (Z n).continuous_v (Z n).positive_v (p n+1) (by linarith [hp n]))
      atTop (𝓝 (diracProba a)))
    (hU : Tendsto (fun n=>domainPowerClosureProbability D (Z n).u
      (Z n).continuous_u (Z n).positive_u (q n+1) (by linarith [hq n]))
      atTop (𝓝 (diracProba a))) :
    ∀ρ>0,∃C>0,∀ᶠn in atTop,∀x∈closure D.region,
      ρ≤dist x (a:Plane) →
      |(Z n).u x|+|(Z n).v x|≤C*solutionEnergy (Z n) := by
  let p' := fun n=>min (p n) (q n)
  let q' := fun n=>max (p n) (q n)
  let Z' := fun n=>orderedSolution (Z n)
  have hp' (n : ℕ) : 2≤p' n := le_min (hp n) (hq n)
  have hq' (n : ℕ) : 2≤q' n := (hp n).trans (le_max_left _ _)
  have hpt' : Tendsto p' atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    filter_upwards [hpt.eventually (eventually_ge_atTop b),hqt.eventually (eventually_ge_atTop b)]
      with n hn hm
    exact le_min hn hm
  have hqt' : Tendsto q' atTop atTop := tendsto_atTop_mono (fun n=>le_max_left (p n) (q n)) hpt
  have hEt' : Tendsto (fun n=>(2*p' n*q' n/(p' n+q' n))*solutionEnergy (Z' n))
      atTop (𝓝 (8*Real.pi*Real.exp 1)) := by
    apply hEt.congr
    intro n
    dsimp only [p',q',Z']
    rw [orderedSolution_energy]
    rcases le_total (p n) (q n) with hn | hn
    · rw [min_eq_left hn,max_eq_right hn]
    · rw [min_eq_right hn,max_eq_left hn]
      ring
  have hV' : Tendsto (fun n=>domainPowerClosureProbability D (Z' n).v
      (Z' n).continuous_v (Z' n).positive_v (p' n+1) (by linarith [hp' n]))
      atTop (𝓝 (diracProba a)) := by
    apply tendsto_def.2
    intro S hS
    filter_upwards [hV.eventually hS,hU.eventually hS] with n hn hm
    by_cases h : p n≤q n
    · convert! hn using 1; simp [p',Z',orderedSolution,h]; rfl
    · convert! hm using 1; simp [p',Z',orderedSolution,h,min_eq_right (le_of_not_ge h)]; rfl
  intro ρ hρ
  obtain ⟨C,hC,hbound⟩ := actual_ordered_components_offpole_linear_energy D hg p' q' hp' hq'
    hpt' hqt' (Eventually.of_forall fun n=>min_le_max) Z' hEt' a hV' ρ hρ
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound] with n hn x hx hxa
  have hh := hn x hx hxa
  simpa only [Z',orderedSolution_pair,orderedSolution_energy] using hh

end PlanarPDE.OwnMassGreen
