import ReversePohozaevLocalNewtonRemainder
import SignedGreenPlanarDistribution

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff
namespace RadialPower.ReversePohozaev
open SignedGreen DifferentialGeometry.Analysis
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem planeComplex_harmonicAt {h : E → ℝ} {z : ℂ}
    (hh : HarmonicAt h (planeComplex.symm z)) :
    HarmonicAt (fun w => h (planeComplex.symm w)) z := by
  refine ⟨hh.1.comp z planeComplex.symm.toContinuousLinearEquiv.contDiff.contDiffAt,?_⟩
  filter_upwards [hh.2.comp_tendsto planeComplex.symm.continuous.continuousAt] with w hw
  change Laplacian.laplacian (h ∘ planeComplex.symm) w=0
  rw [planeComplex.symm.laplacian_comp]
  exact hw

/-- Exact integral transport, not an identification merely up to a constant. -/
theorem plane_newton_eq_complex_logarithmic (f : E → ℝ) (x : E) :
    newtonPotential f x = logarithmicPotential (fun z => f (planeComplex.symm z)) (planeComplex x) := by
  have hm : MeasurePreserving planeComplex volume volume :=
    Complex.orthonormalBasisOneI.measurePreserving_repr_symm
  have he := hm.integral_comp planeComplex.toHomeomorph.measurableEmbedding
    (fun z => -(2*Real.pi)⁻¹ * (f (planeComplex.symm z)*Real.log ‖planeComplex x-z‖))
  have hnorm (y : E) : ‖planeComplex x-planeComplex y‖=‖x-y‖ := by
    rw [←map_sub,planeComplex.norm_map]
  simp only [LinearIsometryEquiv.symm_apply_apply,hnorm] at he
  unfold newtonPotential logarithmicPotential
  rw [one_div,←integral_const_mul]
  calc
    _ = ∫ y : E, -(2*Real.pi)⁻¹*(f y*Real.log ‖x-y‖) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by ring
    _ = _ := he

theorem complex_indicator_source_transport (f : E → ℝ) (R : ℝ) :
    (fun z => (ball (0:E) R).indicator f (planeComplex.symm z)) =
      (ball (0:ℂ) R).indicator (fun z => f (planeComplex.symm z)) := by
  funext z
  have he : planeComplex.symm z ∈ ball (0:E) R ↔ z ∈ ball (0:ℂ) R := by
    simp only [mem_ball,dist_zero_right,planeComplex.symm.norm_map]
  by_cases hz : z ∈ ball (0:ℂ) R
  · simp only [indicator_of_mem hz,indicator_of_mem (he.mpr hz)]
  · simp only [indicator_of_notMem hz,indicator_of_notMem (mt he.mp hz)]

/-- The original real-plane Poisson solution has a genuinely harmonic local
Newton remainder in the actual complex coordinates. -/
theorem complex_local_newton_remainder {u f : E → ℝ}
    (hu : ContDiff ℝ 2 u) (hf : Continuous f)
    (hP : ∀ x,-Laplacian.laplacian u x=f x) {R : ℝ} (hR : 0<R) :
    HarmonicOnNhd (fun z => u (planeComplex.symm z)-
      logarithmicPotential ((ball (0:ℂ) R).indicator (fun z => f (planeComplex.symm z))) z)
      (ball 0 R) := by
  obtain ⟨N,_hN,heN,hh⟩ := classical_poisson_local_newton_remainder hu hf hP hR
  intro z hz
  have hzE : planeComplex.symm z ∈ ball (0:E) R := by
    simpa only [mem_ball,dist_zero_right,planeComplex.symm.norm_map] using hz
  have hH := planeComplex_harmonicAt (hh _ hzE)
  have heq : (fun w => u (planeComplex.symm w)-
      logarithmicPotential ((ball (0:ℂ) R).indicator (fun z => f (planeComplex.symm z))) w)
      =ᶠ[𝓝 z] (fun w => (u-N) (planeComplex.symm w)) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    have hwE : planeComplex.symm w ∈ closedBall (0:E) R := by
      apply ball_subset_closedBall
      simpa only [mem_ball,dist_zero_right,planeComplex.symm.norm_map] using hw
    have hNi := heN hwE
    rw [plane_newton_eq_complex_logarithmic,complex_indicator_source_transport,
      LinearIsometryEquiv.apply_symm_apply] at hNi
    change _ = u (planeComplex.symm w)-N (planeComplex.symm w)
    rw [hNi]
  exact (harmonicAt_congr_nhds heq).mpr hH

end RadialPower.ReversePohozaev
