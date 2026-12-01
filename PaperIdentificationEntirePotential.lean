import PaperIdentificationPotentialEnvelope
import ReversePohozaevPhysicalRenormalizedSplit
import ReversePohozaevHarmonicLogRigidity

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarArxiv.LogInverse RadialPower.ReversePohozaev RadialPower.SignedGreen
open DifferentialGeometry.Analysis
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem renormalized_difference_eq_bridge {f:Plane→ℝ}
    (hf:Continuous f) (hi:Integrable f) (x:Plane) :
    planarRenormalizedPotential f x-planarRenormalizedPotential f 0=bridgePotential f x := by
  have hx := integrable_planar_renormalized_kernel hf hi x
  have h0 := integrable_planar_renormalized_kernel hf hi 0
  unfold planarRenormalizedPotential bridgePotential
  rw [←mul_sub,←integral_sub hx h0]
  simp only [one_div]
  congr 1
  apply integral_congr_ae
  filter_upwards [volume.ae_ne (0:Plane),volume.ae_ne x] with z hz0 hzx
  have hn : ‖x-z‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hzx))
  have hz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
  rw [zero_sub,norm_neg,Real.log_div hn hz]
  ring

/-- A classical whole-plane Poisson field with logarithmic growth equals
its genuine centered potential. The harmonic remainder is proved constant;
the integral representation is not an assumption. -/
theorem entire_log_growth_centered_representation {u f:Plane→ℝ}
    (hu:ContDiff ℝ 2 u) (hf:Continuous f)
    {m C:ℝ} (hm:2 < m) (hC:0 ≤ C)
    (hd:∀z,|f z| ≤ C*(1+‖z‖)^(-m))
    (hP:∀z,-Laplacian.laplacian u z=f z)
    (hU:∃ A:ℝ,0 ≤ A ∧ ∀z,|u z| ≤ A*ell z) :
    ∀x,u x-u 0=bridgePotential f x := by
  obtain ⟨K,hK,hest⟩ := power_envelope_potential_bound hm
  obtain ⟨hi,_hw,_hI,hpot,_hgrad⟩ := hest C f hC hf.aestronglyMeasurable (Eventually.of_forall hd)
  obtain ⟨A,hA,hUb⟩ := hU
  let N := planarRenormalizedPotential f
  let H : ℂ→ℝ := fun z=>u (planeComplex.symm z)-
    renormalizedLogPotential (fun w=>f (planeComplex.symm w)) z
  have hH := actual_complex_renormalized_remainder_harmonic hu hf hi hP
  have he (z:ℂ) : H z=u (planeComplex.symm z)-N (planeComplex.symm z) := by
    dsimp [H,N]
    rw [planarRenormalizedPotential_eq_complex]
    simp only [LinearIsometryEquiv.apply_symm_apply]
  have hupper (z:ℂ) : H z ≤ (A+K*C+|N 0|)+(A+K*C)*Real.log (1+‖z‖) := by
    rw [he z]
    have hdiff := renormalized_difference_eq_bridge hf hi (planeComplex.symm z)
    change N (planeComplex.symm z)-N 0=bridgePotential f (planeComplex.symm z) at hdiff
    have hu' := (le_abs_self _).trans (hUb (planeComplex.symm z))
    have hp' := neg_abs_le (bridgePotential f (planeComplex.symm z))
    have hb := hpot (planeComplex.symm z)
    have hN := neg_abs_le (N 0)
    simp only [ell,LinearIsometryEquiv.norm_map] at hu' hb
    nlinarith
  have hc := harmonic_constant_of_logarithmic_upper_growth H hH (A+K*C)
    (A+K*C+|N 0|) (by positivity) hupper
  intro x
  have heq := hc (planeComplex x) 0
  rw [he,he] at heq
  simp only [LinearIsometryEquiv.symm_apply_apply,map_zero] at heq
  have hdif := renormalized_difference_eq_bridge hf hi x
  change N x-N 0=bridgePotential f x at hdif
  linarith

end PlanarArxiv.Multicore
