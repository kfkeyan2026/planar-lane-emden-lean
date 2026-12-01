import NecessaryActualSynchronization

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace RadialPower.LocalDefects
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Original necessary ratio, masses and heights theorem. All conclusions
refer to the given positive solution sequence. The only extra hypothesis in
the energy clause is the original relative physical height bound. -/
theorem original_necessary_ratio_masses_heights {D:PlanarPDE.Domain}
    (s:PositiveLocalSequence D) {U V:E→ℝ}
    (hU:ContDiff ℝ 2 U) (hV:ContDiff ℝ 2 V)
    (hu:∀K:ℝ,TendstoUniformlyOn s.U U atTop (closedBall (0:E) K))
    (hv:∀K:ℝ,TendstoUniformlyOn s.V V atTop (closedBall (0:E) K))
    (hu2:∀x,Tendsto (fun n=>iteratedFDeriv ℝ 2 (s.U n) x) atTop
      (𝓝 (iteratedFDeriv ℝ 2 U x)))
    (hv2:∀x,Tendsto (fun n=>iteratedFDeriv ℝ 2 (s.V n) x) atTop
      (𝓝 (iteratedFDeriv ℝ 2 V x)))
    (ht:s.ExtendedOrdinaryTightness)
    (hbu:Tendsto s.boundaryU atTop (𝓝 0))
    (hbv:Tendsto s.boundaryV atTop (𝓝 0)) :
    ∃κ:ℝ, ActualNecessaryLimits s U V κ ∧
      (∃c C:ℝ,0<c ∧ 0<C ∧ ∀n,c ≤ s.q n/s.p n ∧ s.q n/s.p n ≤ C) ∧
      (U=V ↔ κ=1) ∧
      ∀C:ℝ,(∀n x,x∈ball (s.ξ n) s.ρ →
        (s.solution n).u x/s.A n+(s.solution n).v x/s.B n ≤ C) →
        Tendsto (fun n=>s.p n*(∫x in ball (s.ξ n) s.ρ,
          ((s.solution n).v x)^(s.p n+1))) atTop
          (𝓝 (2*Real.pi*Real.exp 1*(2*(1+κ⁻¹)))) ∧
        Tendsto (fun n=>s.p n*(∫x in ball (s.ξ n) s.ρ,
          ((s.solution n).u x)^(s.q n+1))) atTop
          (𝓝 (2*Real.pi*Real.exp 1*(2*(1+κ⁻¹)))) := by
  obtain ⟨κ,hκ⟩ := s.actual_necessary_mass_amplitude_limits hU hV hu hv hu2 hv2 ht hbu hbv
  exact ⟨κ,hκ,hκ.comparable,hκ.synchronized_iff hU hV,
    fun _ hheight=>hκ.energy_limits hU.continuous hV.continuous hu hv ht hheight⟩

end RadialPower.LocalDefects
