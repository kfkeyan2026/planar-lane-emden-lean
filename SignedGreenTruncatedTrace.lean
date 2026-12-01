import SignedGreenCommonLogLifting
import SignedGreenNewtonPotential
import ProjectionGraphCompactTests
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace RadialPower.SignedGreen
open ProjectionSpatial ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)

def innerLogCutoff (d : ℝ) (hd : 0 < d) (z : ℂ) : ℝ :=
  centreBump (0 : E) d hd (planeComplex.symm z)

theorem innerLogCutoff_contDiff {d : ℝ} (hd : 0 < d) :
    ContDiff ℝ 1 (innerLogCutoff d hd) :=
  (centreBump (0 : E) d hd).contDiff.comp planeComplex.symm.toContinuousLinearEquiv.contDiff

theorem innerLogCutoff_compact {d : ℝ} (hd : 0 < d) : HasCompactSupport (innerLogCutoff d hd) :=
  (centreBump (0 : E) d hd).hasCompactSupport.comp_homeomorph planeComplex.symm.toHomeomorph

theorem innerLogKernel_difference {d : ℝ} (hd : 0 < d) (x y : E) :
    planarLogKernel (innerLogCutoff d hd) (x-y) =
      -(2*Real.pi)⁻¹ * Real.log ‖x-y‖ - logBoundaryDatum y d hd x := by
  have he : (innerLogCutoff d hd) (planeComplex (x-y)) = centreBump y d hd x := by
    simp [innerLogCutoff,centreBump,ContDiffBump.toFun]
  simp only [planarLogKernel,DifferentialGeometry.Analysis.truncatedLogKernel,
    he,planeComplex.norm_map,logBoundaryDatum,exteriorCutoff]
  ring

/-- The small truncated potential is a genuine globally C1 function with
compact support strictly inside the original domain, hence truly H01. -/
theorem small_truncated_potential_memH01 {Ω K : Set E}
    (hΩ : IsOpen Ω) (hK : IsCompact K) {d : ℝ} (hd : 0 < d)
    (hthick : cthickening d K ⊆ Ω) {g : E → ℝ} (hg : Integrable g)
    (hs : ∀ᵐ y ∂volume, y ∉ K → g y = 0) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ᵐ y ∂volume, |g y| ≤ M) :
    let Q := fun x => ∫ y, g y * planarLogKernel (innerLogCutoff d hd) (x-y)
    ContDiff ℝ 1 Q ∧ HasCompactSupport Q ∧ tsupport Q ⊆ Ω ∧ DeGiorgi.MemH01 Q Ω := by
  let Q := fun x : E => ∫ y, g y * planarLogKernel (innerLogCutoff d hd) (x-y)
  have hQ := (bounded_planarLogPotential_C1 (innerLogCutoff_contDiff hd)
    (innerLogCutoff_compact hd) hg hM hb).1
  have hzero (x : E) (hx : x ∉ cthickening (d/2) K) : Q x = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hs] with y hy
    by_cases hyK : y ∈ K
    · have hdist : d/2 ≤ dist x y := by
        by_contra hn
        exact hx (closedBall_subset_cthickening hyK (d/2) (le_of_lt (lt_of_not_ge hn)))
      have hz : innerLogCutoff d hd (planeComplex (x-y)) = 0 := by
        dsimp [innerLogCutoff]
        rw [planeComplex.symm_apply_apply]
        apply (centreBump (0 : E) d hd).zero_of_le_dist
        simpa only [centreBump,dist_zero_right,dist_eq_norm,sub_zero] using hdist
      simp only [planarLogKernel,DifferentialGeometry.Analysis.truncatedLogKernel,hz,zero_mul,mul_zero,Pi.zero_apply]
    · simp only [hy hyK,zero_mul,Pi.zero_apply]
  have hsupport : tsupport Q ⊆ cthickening (d/2) K := by
    apply closure_minimal _ isClosed_cthickening
    intro x hx
    by_contra hn
    exact hx (hzero x hn)
  have hc : HasCompactSupport Q := hK.cthickening.of_isClosed_subset (isClosed_tsupport Q) hsupport
  have hΩs : tsupport Q ⊆ Ω := hsupport.trans
    ((cthickening_mono (by linarith : d/2 ≤ d) K).trans hthick)
  exact ⟨hQ,hc,hΩs,compactC1_memH01 hΩ hQ hc hΩs⟩

theorem integrable_compact_source_multiplier {K : Set E} (hK : IsCompact K)
    {g : E → ℝ} (hg : Integrable g) (hs : ∀ᵐ y ∂volume, y ∉ K → g y = 0)
    {L : E → ℝ} (hL : Continuous L) : Integrable (fun y => g y * L y) := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hL.continuousOn
  have hi := hg.mul_bdd (hL.aestronglyMeasurable.indicator hK.measurableSet)
    (c := max C 0) (Eventually.of_forall (fun y => by
      by_cases hy : y ∈ K
      · simpa only [indicator_of_mem hy] using (hC y hy).trans (le_max_left C 0)
      · simp only [indicator_of_notMem hy,norm_zero]
        exact le_max_right C 0))
  apply hi.congr
  filter_upwards [hs] with y hy
  by_cases hyK : y ∈ K
  · simp only [indicator_of_mem hyK]
  · simp only [hy hyK,zero_mul]

/-- This is a literal integral identity with both terms genuinely integrable.
Combined with the preceding theorem it gives the true Newton-minus-lifting
H01 function, rather than inferring zero trace from boundary values. -/
theorem newton_minus_common_lifting_eq {K : Set E} (hK : IsCompact K)
    {d : ℝ} (hd : 0 < d) {g : E → ℝ} (hg : Integrable g)
    (hs : ∀ᵐ y ∂volume, y ∉ K → g y = 0) {M : ℝ}
    (hb : ∀ᵐ y ∂volume, |g y| ≤ M) (x : E) :
    Integrable (fun y => g y * (-(2*Real.pi)⁻¹ * Real.log ‖x-y‖)) ∧
    Integrable (fun y => g y * logBoundaryDatum y d hd x) ∧
    newtonPotential g x - (∫ y, g y * logBoundaryDatum y d hd x) =
      ∫ y, g y * planarLogKernel (innerLogCutoff d hd) (x-y) := by
  have hl : Continuous (fun y : E => logBoundaryDatum y d hd x) :=
    (logBoundaryDatum_joint_contDiff hd 1).continuous.comp (continuous_const.prodMk continuous_id)
  have hiL := integrable_compact_source_multiplier hK hg hs hl
  have hiQ : Integrable (fun y => g y * planarLogKernel (innerLogCutoff d hd) (x-y)) := by
    simpa only [smul_eq_mul] using (bounded_convolution_uniform_bound
      (integrable_planarLogKernel (innerLogCutoff_contDiff hd) (innerLogCutoff_compact hd))
      hg.aestronglyMeasurable hb x).1
  have hiN : Integrable (fun y => g y * (-(2*Real.pi)⁻¹ * Real.log ‖x-y‖)) := by
    apply (hiQ.add hiL).congr
    apply Eventually.of_forall
    intro y
    change g y * planarLogKernel (innerLogCutoff d hd) (x-y) +
      g y * logBoundaryDatum y d hd x = _
    rw [innerLogKernel_difference hd x y]
    ring
  refine ⟨hiN,hiL,?_⟩
  rw [newtonPotential,← integral_sub hiN hiL]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  change g y * (-(2*Real.pi)⁻¹ * Real.log ‖x-y‖) -
    g y * logBoundaryDatum y d hd x = g y * planarLogKernel (innerLogCutoff d hd) (x-y)
  rw [innerLogKernel_difference hd x y]
  ring

end RadialPower.SignedGreen
