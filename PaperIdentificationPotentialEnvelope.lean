import PaperLogInverseGradientConvergence
import LinearCoreLogPlane

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarArxiv.LogInverse RadialPower.ProjectedLinear
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- A power envelope controls the genuine centered potential and its
gradient at zero linearly in the envelope amplitude. -/
theorem power_envelope_potential_bound {m : ℝ} (hm : 2 < m) :
    ∃ K > 0, ∀ (A : ℝ) (g : Plane → ℝ), 0 ≤ A →
      AEStronglyMeasurable g volume →
      (∀ᵐ z ∂volume, |g z| ≤ A*(1+‖z‖)^(-m)) →
      Integrable g ∧
      Integrable (fun z => (1+|Real.log ‖z‖|)*|g z|) ∧
      (∫ z, (1+|Real.log ‖z‖|)*|g z|) ≤ K*A ∧
      (∀ y, |bridgePotential g y| ≤ K*A*ell y) ∧
      ‖bridgeGradient g‖ ≤ K*A := by
  obtain ⟨C,hC,hpot⟩ := PaperLogInversePotentialBound
  obtain ⟨G,hG,hgrad⟩ := bridgeGradient_norm_bound m hm
  let J := coreLogMass m
  have hJ : 0 ≤ J := core_log_mass_nonneg m
  refine ⟨1+J+C*(1+J)+G,by positivity,?_⟩
  intro A g hA hg hd
  have hden : Integrable (fun z:Plane => A*coreLogDensity m ‖z‖) :=
    (core_log_plane_integrable hm).const_mul A
  have hwbound : ∀ᵐz ∂volume,
      (1+|Real.log ‖z‖|)*|g z| ≤ A*coreLogDensity m ‖z‖ := by
    filter_upwards [hd] with z hz
    simpa only [coreLogDensity,mul_left_comm,mul_assoc] using
      mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 1+|Real.log ‖z‖|)
  have hw : Integrable (fun z => (1+|Real.log ‖z‖|)*|g z|) := by
    apply hden.mono' ((measurable_const.add measurable_norm.log.abs).aestronglyMeasurable.mul hg.norm)
    filter_upwards [hwbound] with z hz
    change abs ((1+|Real.log ‖z‖|)*|g z|) ≤ A*coreLogDensity m ‖z‖
    simpa only [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (1+|Real.log ‖z‖|)*|g z|)] using hz
  have hi : Integrable g := by
    apply hw.mono' hg
    exact Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]
      nlinarith [abs_nonneg (g z),abs_nonneg (Real.log ‖z‖)]
  have hsup : ∀ᵐz ∂volume,|g z| ≤ A := by
    filter_upwards [hd] with z hz
    exact hz.trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg z]) (by linarith : -m ≤ 0)) hA)
  have hI : (∫z,(1+|Real.log ‖z‖|)*|g z|) ≤ A*J := by
    simpa only [integral_const_mul,J,coreLogMass] using integral_mono_ae hw hden hwbound
  have hD : ∀ᵐz ∂volume,|g z| ≤ A*(1+‖z‖)^(-m)*ell z := by
    filter_upwards [hd] with z hz
    exact hz.trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_ell z)
        (by positivity : 0 ≤ A*(1+‖z‖)^(-m)))
  have hC0 : 0 ≤ C*(1+J) := by positivity
  refine ⟨hi,hw,?_,?_,?_⟩
  · exact hI.trans (by nlinarith [mul_nonneg hA hC0,mul_nonneg hA hG.le])
  · intro y
    have hp := hpot A g hA hg hsup hw y
    have he : 0 ≤ ell y := zero_le_one.trans (one_le_ell y)
    calc
      _ ≤ C*(A+∫z,(1+|Real.log ‖z‖|)*|g z|)*ell y := hp
      _ ≤ C*(A+A*J)*ell y := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC.le) he
      _ ≤ (1+J+C*(1+J)+G)*A*ell y :=
        mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hA hJ,mul_nonneg hA hG.le]) he
  · exact (hgrad A g hA hg hD).trans (by nlinarith [mul_nonneg hA hJ,mul_nonneg hA hC0])

end PlanarArxiv.Multicore
