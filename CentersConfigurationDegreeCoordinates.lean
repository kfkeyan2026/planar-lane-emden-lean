import CentersAdmissibleNeighborhood
import Mathlib.Logic.Equiv.Fin.Basic

set_option autoImplicit false
noncomputable section
open Set Metric Filter
open scoped Topology

namespace RadialPower.CenterSelection

/-- The positive-dimensional coordinate space required by the genuine local
degree library, with the actual ordered planar configuration as target. -/
def configurationDegreeCoordinates (N : ℕ) (hN : 0 < N) :
    EuclideanSpace ℝ (Fin (N * 2 - 1 + 1)) ≃L[ℝ]
      (Fin N → EuclideanSpace ℝ (Fin 2)) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    ((finCongr (by omega : N * 2 - 1 + 1 = N * 2)).trans
      (finProdFinEquiv : Fin N × Fin 2 ≃ Fin (N * 2)).symm)).toContinuousLinearEquiv.trans
        (configurationCoordinates N)

theorem configurationDegreeCoordinates_error_bound (N : ℕ) (hN : 0 < N)
    (f g : Fin N → EuclideanSpace ℝ (Fin 2)) {ε : ℝ}
    (hε : 0 ≤ ε) (hfg : ∀ i, ‖f i - g i‖ ≤ ε) :
    ‖(configurationDegreeCoordinates N hN).symm f -
      (configurationDegreeCoordinates N hN).symm g‖ ≤
      ‖(configurationDegreeCoordinates N hN).symm.toContinuousLinearMap‖ * ε := by
  rw [← map_sub]
  refine ((configurationDegreeCoordinates N hN).symm.toContinuousLinearMap.le_opNorm (f-g)).trans ?_
  exact mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hε).mpr hfg) (norm_nonneg _)

theorem admissible_degree_closedBall {N : ℕ} (hN : 0 < N)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω)
    {ξ : Fin N → EuclideanSpace ℝ (Fin 2)}
    (hξ : ξ ∈ Matching.admissibleConfigurations N Ω) :
    ∃ r : ℝ, 0 < r ∧
      let e := configurationDegreeCoordinates N hN
      let a := e.symm ξ
      let K := e '' closedBall a r
      IsCompact K ∧ K ⊆ Matching.admissibleConfigurations N Ω ∧ ξ ∈ interior K := by
  let e := configurationDegreeCoordinates N hN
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
