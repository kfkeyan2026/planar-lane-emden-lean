import PaperMulticoreEnergyData
import PaperCircleNonlinearVanishing
import NecessaryLocalSequence

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary RadialPower.LocalDefects RadialPower.ProjectedLinear
open PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

/-- Moving circles about the actual maxima eventually remain in one
fixed annulus disjoint from the limiting center. -/
theorem moving_circle_in_fixed_annulus {a : Plane} {ξ : ℕ → Plane}
    (hξ : Tendsto ξ atTop (𝓝 a)) {r : ℝ} (hr : 0<r) :
    ∀ᶠ n in atTop,∀ θ:ℝ,
      physicalCircle (ξ n) r θ∈closedBall a (2*r) \ ball a (r/2) := by
  filter_upwards [hξ.eventually (ball_mem_nhds a (by linarith : 0<r/2))] with n hn θ
  have hnear : dist (ξ n) a<r/2 := hn
  have hc : dist (physicalCircle (ξ n) r θ) (ξ n)=r := by
    rw [dist_eq_norm,physicalCircle_radius _ hr.le]
  have hupper := dist_triangle (physicalCircle (ξ n) r θ) (ξ n) a
  have hlower := dist_triangle (physicalCircle (ξ n) r θ) a (ξ n)
  rw [hc] at hupper hlower
  rw [dist_comm a (ξ n)] at hlower
  constructor
  · change dist (physicalCircle (ξ n) r θ) a≤2*r
    linarith
  · change ¬ dist (physicalCircle (ξ n) r θ) a<r/2
    linarith

/-- Off-atom decay on one fixed annulus gives the original relative
boundary averages at the actual moving centers. -/
theorem EnergyAtoms.actual_boundary_averages_vanish {D : Domain}
    (s : PositiveLocalSequence D)
    (A : EnergyAtoms D s.p s.q s.p_pos s.q_pos s.solution)
    {a : closure D.region} (_ha : a∈A.points)
    (hξ : Tendsto s.ξ atTop (𝓝 (a:Plane)))
    (hball : closedBall (a:Plane) (2*s.ρ)⊆D.region)
    (hsep : ∀ z∈A.points,z≠a → 2*s.ρ<dist z a)
    {k₀ A₀ B₀ : ℝ} (hk₀ : 0<k₀) (hratio : ∀ n,k₀ ≤ s.q n/s.p n)
    (hA : 0<A₀) (hB : 0<B₀)
    (hAt : Tendsto s.A atTop (𝓝 A₀)) (hBt : Tendsto s.B atTop (𝓝 B₀)) :
    Tendsto s.boundaryU atTop (𝓝 0) ∧ Tendsto s.boundaryV atTop (𝓝 0) := by
  let S := closedBall (a:Plane) (2*s.ρ) \ ball (a:Plane) (s.ρ/2)
  have hS : IsCompact S := (isCompact_closedBall _ _).diff isOpen_ball
  have hSD : S⊆closure D.region := fun _ hx=>subset_closure (hball hx.1)
  have hdis : ∀ b∈A.points,(b:Plane)∉S := by
    intro b hb hs
    by_cases hba : b=a
    · subst b
      exact hs.2 (mem_ball_self (by linarith [s.ρ_pos]))
    · exact not_le_of_gt (hsep b hb hba) hs.1
  have hsmall := A.off_atoms_compact_vanish s.p_tendsto s.q_tendsto hk₀ hratio hS hSD hdis
  have hcircle := moving_circle_in_fixed_annulus hξ s.ρ_pos
  have htu := circle_integral_zero_of_uniform_zero (1/(2*Real.pi))
    (fun n θ=>(s.solution n).u (physicalCircle (s.ξ n) s.ρ θ)) (by
      intro ε hε
      filter_upwards [hsmall ε hε,hcircle] with n hn hm θ
      exact (le_add_of_nonneg_right (abs_nonneg _)).trans_lt (hn _ (hm θ)))
  have htv := circle_integral_zero_of_uniform_zero (1/(2*Real.pi))
    (fun n θ=>(s.solution n).v (physicalCircle (s.ξ n) s.ρ θ)) (by
      intro ε hε
      filter_upwards [hsmall ε hε,hcircle] with n hn hm θ
      exact (le_add_of_nonneg_left (abs_nonneg _)).trans_lt (hn _ (hm θ)))
  simp_rw [intervalIntegral.integral_const_mul] at htu htv
  have hu := htu.div hAt hA.ne'
  have hv := htv.div hBt hB.ne'
  simp only [zero_div] at hu hv
  constructor
  · apply hu.congr
    intro n
    dsimp [PositiveLocalSequence.boundaryU]
    ring
  · apply hv.congr
    intro n
    dsimp [PositiveLocalSequence.boundaryV]
    ring

end PlanarArxiv.Multicore
