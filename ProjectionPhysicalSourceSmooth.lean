import ProjectionAmplitudes

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set
open scoped Topology ContDiff
namespace RadialPower.ProjectionCell

theorem positivePartPower_contDiff (N : ℕ) {p : ℝ} (hp : 0 < p) (hN : (N : ℝ) < p) :
    ContDiff ℝ N (fun t : ℝ => (max t 0)^p) := by
  have h := (powerSource_argument_contDiff N hp hN).comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const) : ContDiff ℝ N (fun t : ℝ => p*(t-1)))
  have he : (fun t : ℝ => powerSource p (p*(t-1))) = (fun t : ℝ => (max t 0)^p) := by
    funext t
    unfold powerSource
    congr 2
    field_simp
    ring
  exact he ▸ h

/-- The actual physical source functions have true global C2 regularity,
including their positive-part interfaces, once the actual exponents exceed two. -/
theorem actual_defined_physical_sources_C2 {p q s : ℝ} (a : PowerSolution p q s)
    (hp : 2 < p) (hq : 2 < q) (L : ℝ) (ξ : Plane) :
    let U := fun x : Plane => (amplitudeU p q L/q)*(q+a.u ((Real.exp (-L))⁻¹*‖x-ξ‖))
    let V := fun x : Plane => (amplitudeV p q L/p)*(p+a.v ((Real.exp (-L))⁻¹*‖x-ξ‖))
    ContDiff ℝ 2 (fun x => (max (V x) 0)^p) ∧
      ContDiff ℝ 2 (fun x => (max (U x) 0)^q) := by
  obtain ⟨hU,hV,_⟩ := actual_defined_physical_cells a (by linarith) (by linarith) L ξ
  exact ⟨(positivePartPower_contDiff 2 (by linarith) (by simpa using hp)).comp hV,
    (positivePartPower_contDiff 2 (by linarith) (by simpa using hq)).comp hU⟩

end RadialPower.ProjectionCell
