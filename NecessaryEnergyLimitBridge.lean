import NecessaryActualWeightedMass
import NecessaryActualEnergyIdentity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace RadialPower.LocalDefects.PositiveLocalSequence
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {D : PlanarPDE.Domain}

/-- Genuine physical energy limits from the established actual amplitude
and ratio limits. These intermediate limits remain explicit in this bridge. -/
theorem actual_energy_limits_from_matching (s : PositiveLocalSequence D)
    {U V : E → ℝ} (hU : Continuous U) (hV : Continuous V)
    (hu : ∀ K : ℝ, TendstoUniformlyOn s.U U atTop (closedBall (0 : E) K))
    (hv : ∀ K : ℝ, TendstoUniformlyOn s.V V atTop (closedBall (0 : E) K))
    (ht : s.OrdinaryTightness) {C : ℝ}
    (hheight : ∀ n x, x∈ball (s.ξ n) s.ρ →
      (s.solution n).u x/s.A n+(s.solution n).v x/s.B n ≤ C)
    {A₀ B₀ κ : ℝ} (hκ : κ ≠ 0)
    (hA : Tendsto s.A atTop (𝓝 A₀)) (hB : Tendsto s.B atTop (𝓝 B₀))
    (hratio : Tendsto (fun n => s.q n/s.p n) atTop (𝓝 κ)) :
    Tendsto (fun n => s.p n*(∫ x in ball (s.ξ n) s.ρ,
      ((s.solution n).v x)^(s.p n+1))) atTop
      (𝓝 ((1/κ)*A₀*B₀*(∫ x, Real.exp (V x)))) ∧
    Tendsto (fun n => s.p n*(∫ x in ball (s.ξ n) s.ρ,
      ((s.solution n).u x)^(s.q n+1))) atTop
      (𝓝 (A₀*B₀*(∫ x, Real.exp (U x)))) := by
  obtain ⟨hwV,hwU⟩ := s.actual_weighted_mass_limits hU hV hu hv ht hheight
  have hinv : Tendsto (fun n => s.p n/s.q n) atTop (𝓝 (1/κ)) := by
    simpa only [inv_div,one_div] using hratio.inv₀ hκ
  constructor
  · exact (((hinv.mul hA).mul hB).mul hwV).congr
      (fun n => (s.actual_v_energy_identity n).symm)
  · exact ((hA.mul hB).mul hwU).congr
      (fun n => (s.actual_u_energy_identity n).symm)

end RadialPower.LocalDefects.PositiveLocalSequence
