import PaperPerronDiagonal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open Set Metric Filter PlanarPDE PlanarPDE.NormalizedBoundary
open PDELibNextR7.MovingProjection PDELibNextR25.PlanarGreenRobin
open scoped Topology
namespace PlanarArxiv.Perron
private abbrev J := RadialPower.ProjectedLinear.complexPlaneIsometry

/-- A uniform lower bound for the true regular part follows directly from
the diameter bound on its boundary data and the Perron maximum principle. -/
theorem regularPart_lower_bound (A : PDELibNextR7.MovingProjection.Domain)
    {ξ x : ℂ} (hξ : ξ ∈ A.region) (hx : x ∈ closure A.region) :
    -Real.log (diam (closure A.region)+1)/(2*Real.pi) ≤ regularPart A ξ x := by
  obtain ⟨r,hr,hsep⟩ := PDELibNextR9.HarmonicCenterC1.exists_separated_of_mem hξ
  let R := diam (closure A.region)+1
  have hR : 0 < R := by dsimp [R]; positivity
  have hdiam (z : ℂ) (hz : z ∈ frontier A.region) : ‖z-ξ‖ ≤ R := by
    have h := dist_le_diam_of_mem A.compact.isBounded
      (frontier_subset_closure hz) (subset_closure hξ)
    rw [dist_eq_norm] at h
    dsimp [R]
    linarith
  have hl := lift_bounds A (regularData_continuous hr hsep)
    (m := 4*Real.log r) (M := 4*Real.log R) (by
      intro z hz
      rw [regularData_eq_log]
      exact ⟨mul_le_mul_of_nonneg_left (Real.log_le_log hr (hsep z hz)) (by norm_num),
        mul_le_mul_of_nonneg_left
          (Real.log_le_log (hr.trans_le (hsep z hz)) (hdiam z hz)) (by norm_num)⟩) x hx
  change 4*Real.log r ≤ regularLift A ξ x ∧ regularLift A ξ x ≤ 4*Real.log R at hl
  change -Real.log R/(2*Real.pi) ≤ -regularLift A ξ x/(8*Real.pi)
  calc
    -Real.log R/(2*Real.pi) = -(4*Real.log R)/(8*Real.pi) := by ring
    _ ≤ -regularLift A ξ x/(8*Real.pi) :=
      div_le_div_of_nonneg_right (neg_le_neg hl.2) (by positivity)

/-- The genuine Robin function is bounded below on the original C2 domain.
This supports the infimum formulation without a separately assumed minimum. -/
theorem robinValue_bddBelow (D : PlanarPDE.Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x) :
    BddBelow (robinValue D hg '' D.region) := by
  let A := domain D hg
  refine ⟨-Real.log (diam (closure A.region)+1)/(2*Real.pi),?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have hxA : J.symm x ∈ A.region := by
    change J (J.symm x) ∈ D.region
    simpa only [J.apply_symm_apply] using hx
  exact regularPart_lower_bound A hxA (subset_closure hxA)

theorem robinValue_sInf_le (D : PlanarPDE.Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    {x : PlanarPDE.Plane} (hx : x ∈ D.region) :
    sInf (robinValue D hg '' D.region) ≤ robinValue D hg x :=
  csInf_le (robinValue_bddBelow D hg) (mem_image_of_mem _ hx)

end PlanarArxiv.Perron
