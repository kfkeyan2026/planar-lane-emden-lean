import EnergyRatioBoundaryBridge
import EnergyBoundaryPhysicalPotential
import NecessaryOriginalStatement

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace RadialPower.LocalDefects
open ProjectedLinear ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The original energy-ratio corollary on the given positive solution
sequence. Boundary averages are supplied by the actual PDE and energy bound. -/
theorem original_energy_ratio_necessity {D : PlanarPDE.Domain}
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (s : PositiveLocalSequence D) {U V:E→ℝ}
    (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    (hu : ∀K:ℝ,TendstoUniformlyOn s.U U atTop (closedBall (0:E) K))
    (hv : ∀K:ℝ,TendstoUniformlyOn s.V V atTop (closedBall (0:E) K))
    (hu2 : ∀x,Tendsto (fun n=>iteratedFDeriv ℝ 2 (s.U n) x) atTop
      (𝓝 (iteratedFDeriv ℝ 2 U x)))
    (hv2 : ∀x,Tendsto (fun n=>iteratedFDeriv ℝ 2 (s.V n) x) atTop
      (𝓝 (iteratedFDeriv ℝ 2 V x)))
    (ht : s.ExtendedOrdinaryTightness) {C : ℝ} (hC : 0 < C)
    (hEu : ∀n,(2*s.p n*s.q n/(s.p n+s.q n))*
      (∫x in D.region,((s.solution n).u x)^(s.q n+1)) ≤ C)
    (hEv : ∀n,(2*s.p n*s.q n/(s.p n+s.q n))*
      (∫x in D.region,((s.solution n).v x)^(s.p n+1)) ≤ C)
    (hPA : Tendsto (fun n=>(2*s.p n*s.q n/(s.p n+s.q n))*s.A n) atTop atTop)
    (hPB : Tendsto (fun n=>(2*s.p n*s.q n/(s.p n+s.q n))*s.B n) atTop atTop) :
    ∃κ:ℝ, ActualNecessaryLimits s U V κ ∧
      (∃c C:ℝ,0 < c ∧ 0 < C ∧ ∀n,c ≤ s.q n/s.p n ∧ s.q n/s.p n ≤ C) ∧
      (U=V ↔ κ=1) ∧
      ∀C:ℝ,(∀n x,x∈ball (s.ξ n) s.ρ →
        (s.solution n).u x/s.A n+(s.solution n).v x/s.B n ≤ C) →
        Tendsto (fun n=>s.p n*(∫x in ball (s.ξ n) s.ρ,
          ((s.solution n).v x)^(s.p n+1))) atTop
          (𝓝 (2*Real.pi*Real.exp 1*(2*(1+κ⁻¹)))) ∧
        Tendsto (fun n=>s.p n*(∫x in ball (s.ξ n) s.ρ,
          ((s.solution n).u x)^(s.q n+1))) atTop
          (𝓝 (2*Real.pi*Real.exp 1*(2*(1+κ⁻¹)))) := by
  obtain ⟨R,_hR,hcircle⟩ := PlanarPDE.EnergyBoundary.actual_solution_circle_average_bound D hg
  let K := max ((Real.log R-Real.log s.ρ)/(2*Real.pi)) 0
  have hcirc : ∀ᶠ n in atTop,
      ((∫θ in -Real.pi..Real.pi,(s.solution n).u (physicalCircle (s.ξ n) s.ρ θ))/
        (2*Real.pi)) ≤ K*(∫x in D.region,((s.solution n).v x)^(s.p n)) ∧
      ((∫θ in -Real.pi..Real.pi,(s.solution n).v (physicalCircle (s.ξ n) s.ρ θ))/
        (2*Real.pi)) ≤ K*(∫x in D.region,((s.solution n).u x)^(s.q n)) := by
    filter_upwards [s.p_tendsto.eventually_gt_atTop 1,s.q_tendsto.eventually_gt_atTop 1]
      with n hpn hqn
    have hh := hcircle s.ρ s.ρ_pos (s.ξ n) (s.local_interior n) hpn hqn (s.solution n)
    have hvn : 0 ≤ ∫x in D.region,((s.solution n).v x)^(s.p n) := by
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
      exact Real.rpow_nonneg ((s.solution n).positive_v x hx).le _
    have hun : 0 ≤ ∫x in D.region,((s.solution n).u x)^(s.q n) := by
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
      exact Real.rpow_nonneg ((s.solution n).positive_u x hx).le _
    exact ⟨hh.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hvn),
      hh.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hun)⟩
  have hb := s.relative_boundary_limits_of_circle_source_bound hC
    (le_max_right _ _) hEu hEv hcirc hPA hPB
  exact original_necessary_ratio_masses_heights s hU hV hu hv hu2 hv2 ht hb.1 hb.2

end RadialPower.LocalDefects
