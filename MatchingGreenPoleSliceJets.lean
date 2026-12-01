import MatchingGreenTaylorBound
import FiniteExpansionProfileJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RadialPower.MatchingGreen
variable {P E G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A true derivative of the first-variable slice is bounded by the joint jet. -/
theorem norm_pole_slice_jet_le {F : P × E → G} (n : ℕ) {p : P} {x : E}
    (hF : ContDiffAt ℝ n F (p,x)) :
    ‖iteratedFDeriv ℝ n (fun q => F (q,x)) p‖ ≤ ‖iteratedFDeriv ℝ n F (p,x)‖ := by
  let L : P →L[ℝ] P × E := ContinuousLinearMap.inl ℝ P E
  have hb : ContDiffAt ℝ n F (L p+(0,x)) := by simpa [L] using hF
  have ht := hb.comp (L p) (contDiffAt_id.add contDiffAt_const)
  have he := RadialPower.iteratedFDeriv_comp_linear_local n L ht
  have heq : iteratedFDeriv ℝ n (fun q => F (q,x)) p =
      (iteratedFDeriv ℝ n F (p,x)).compContinuousLinearMap (fun _ : Fin n => L) := by
    simpa [L,Function.comp_def,iteratedFDeriv_comp_add_right] using he
  rw [heq]
  exact (iteratedFDeriv ℝ n F (p,x)).norm_compContinuous_linearIsometry_le
    (fun _ : Fin n => LinearIsometry.inl ℝ P E)

end RadialPower.MatchingGreen
