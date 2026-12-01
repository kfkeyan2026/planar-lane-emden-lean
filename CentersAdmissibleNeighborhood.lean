import CentersConfigurationCoordinates
import MatchingConfigurationDomain

set_option autoImplicit false
noncomputable section
open Set Metric Filter
open scoped Topology

namespace RadialPower.CenterSelection

/-- A real compact collision-free neighborhood of every admissible ordered
configuration, expressed in the Euclidean coordinates used for topology. -/
theorem admissible_euclidean_closedBall {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω)
    {ξ : Fin N → EuclideanSpace ℝ (Fin 2)}
    (hξ : ξ ∈ Matching.admissibleConfigurations N Ω) :
    ∃ r : ℝ, 0 < r ∧
      let e := configurationCoordinates N
      let a := e.symm ξ
      let K := e '' closedBall a r
      IsCompact K ∧ K ⊆ Matching.admissibleConfigurations N Ω ∧ ξ ∈ interior K := by
  let e := configurationCoordinates N
  let a := e.symm ξ
  have ho : IsOpen (e ⁻¹' Matching.admissibleConfigurations N Ω) :=
    (Matching.admissibleConfigurations_isOpen hΩ).preimage e.continuous
  have ha : a ∈ e ⁻¹' Matching.admissibleConfigurations N Ω := by
    simpa [a] using hξ
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds ha)
  let r := ε / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hsub : closedBall a r ⊆ e ⁻¹' Matching.admissibleConfigurations N Ω :=
    (closedBall_subset_ball (by dsimp [r]; linarith)).trans hball
  refine ⟨r, hr, (isCompact_closedBall a r).image e.continuous, ?_, ?_⟩
  · rintro y ⟨x, hx, rfl⟩
    exact hsub hx
  · have him : IsOpen (e '' ball a r) := e.toHomeomorph.isOpenMap _ isOpen_ball
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.mem_of_superset (him.mem_nhds ?_) (image_mono ball_subset_closedBall)
    exact ⟨a, mem_ball_self hr, e.apply_symm_apply ξ⟩

end RadialPower.CenterSelection
