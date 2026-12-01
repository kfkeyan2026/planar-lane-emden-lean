import PaperMulticoreMeasurableLogUpper
import ReversePohozaevPhysicalRenormalizedSplit
import LinearCoreLogBall

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace PlanarArxiv.Multicore
open RadialPower.ReversePohozaev RadialPower.SignedGreen RadialPower.ProjectedLinear
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem planar_bounded_renormalized_kernel_integrable {f : Plane→ℝ}
    (hi : Integrable f) {M : ℝ} (hM : 0≤M) (hn : ∀z,0≤f z) (hb : ∀z,f z≤M) (x : Plane) :
    Integrable (fun z=>f z*(Real.log ‖x-z‖-Real.log (1+‖z‖))) := by
  have hfi := planeComplex.symm.measurePreserving.integrable_comp_of_integrable hi
  have hc := bounded_renormalized_kernel_integrable hfi.aestronglyMeasurable hfi hM
    (fun z=>hn (planeComplex.symm z)) (fun z=>hb (planeComplex.symm z)) (planeComplex x)
  have h := planeComplex.measurePreserving.integrable_comp_of_integrable hc
  have he (z:Plane) : ‖planeComplex x-planeComplex z‖=‖x-z‖ := by rw [←map_sub,planeComplex.norm_map]
  simpa only [Function.comp_def,LinearIsometryEquiv.symm_apply_apply,planeComplex.norm_map,he] using h

theorem planar_renormalized_potential_upper {f : Plane→ℝ}
    (hi : Integrable f) {M R : ℝ} (hM : 0≤M)
    (hn : ∀z,0≤f z) (hb : ∀z,f z≤M) (hR : 0≤R)
    (x : Plane) (hxR : 2*(R+1)≤‖x‖) :
    let A := ∫z,f z
    let I := ∫z in closedBall (0:Plane) R,f z
    planarRenormalizedPotential f x≤
      -(2*I-A)/(2*Real.pi)*Real.log (1+‖x‖)+
      (I*Real.log (4*(1+R))+(A-I)*Real.log 2+
        M*(∫z:ℂ,negativeLogKernel z))/(2*Real.pi) := by
  let fc := fun z:ℂ=>f (planeComplex.symm z)
  have hfi : Integrable fc := planeComplex.symm.measurePreserving.integrable_comp_of_integrable hi
  have hh := measurable_renormalized_potential_upper hfi.aestronglyMeasurable hfi hM
    (fun z=>hn (planeComplex.symm z)) (fun z=>hb (planeComplex.symm z)) hR (planeComplex x)
    (by simpa only [planeComplex.norm_map] using hxR)
  have hmass : (∫z,fc z)=∫z,f z := planeComplex.symm.measurePreserving.integral_comp
    planeComplex.symm.toHomeomorph.measurableEmbedding f
  have hball : planeComplex ⁻¹' closedBall (0:ℂ) R=closedBall (0:Plane) R := by
    ext z
    simp only [mem_preimage,mem_closedBall,dist_zero_right,planeComplex.norm_map]
  have hcore0 := planeComplex.measurePreserving.setIntegral_preimage_emb
    planeComplex.toHomeomorph.measurableEmbedding fc (closedBall (0:ℂ) R)
  have hcore : (∫z in closedBall (0:Plane) R,f z)=∫z in closedBall (0:ℂ) R,fc z := by
    simpa only [hball,Function.comp_def,fc,LinearIsometryEquiv.symm_apply_apply] using hcore0
  dsimp only at hh ⊢
  rw [hmass,←hcore,planeComplex.norm_map] at hh
  rw [planarRenormalizedPotential_eq_complex]
  exact hh

/-- Bounded compactly supported measurable sources have the true
logarithmic moments at every observation point. -/
theorem bounded_compact_log_integrable {f : Plane→ℝ}
    (hf : AEStronglyMeasurable f volume) {M D : ℝ} (_hM : 0≤M) (hD : 0≤D)
    (hn : ∀z,0≤f z) (hb : ∀z,f z≤M) (hs : ∀z,D<‖z‖→f z=0) (x : Plane) :
    Integrable (fun z=>f z*Real.log ‖x-z‖) := by
  let r := D+‖x‖+1
  have hr : 0<r := by dsimp [r]; positivity
  have hlog := (log_norm_ball_integrable_bound hr x).1
  have hi : Integrable ((ball x r).indicator (fun z=>M*|Real.log ‖z-x‖|)) :=
    (integrable_indicator_iff measurableSet_ball).mpr (hlog.const_mul M)
  have hm : AEStronglyMeasurable (fun z=>f z*Real.log ‖x-z‖) volume :=
    hf.mul (show Measurable (fun z:Plane=>Real.log ‖x-z‖) by fun_prop).aestronglyMeasurable
  apply hi.mono' hm
  exact Eventually.of_forall fun z=>by
    by_cases hz : z∈ball x r
    · rw [indicator_of_mem hz,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hn z),norm_sub_rev x z]
      exact mul_le_mul_of_nonneg_right (hb z) (abs_nonneg _)
    · have hfar : D<‖z‖ := by
        have hz' : r≤‖z-x‖ := by simpa only [mem_ball,not_lt,dist_eq_norm] using hz
        have ht := norm_sub_le z x
        dsimp [r] at hz'
        linarith
      rw [hs z hfar,zero_mul,norm_zero,indicator_of_notMem hz]

theorem centered_log_integral_le_renormalized {f : Plane→ℝ}
    (hi : Integrable f) {M D : ℝ} (hM : 0≤M) (hD : 0≤D)
    (hn : ∀z,0≤f z) (hb : ∀z,f z≤M) (hs : ∀z,D<‖z‖→f z=0) (x : Plane) :
    Integrable (fun z=>(Real.log ‖z‖-Real.log ‖x-z‖)*f z) ∧
    (1/(2*Real.pi))*(∫z,(Real.log ‖z‖-Real.log ‖x-z‖)*f z)≤planarRenormalizedPotential f x := by
  have h0 := bounded_compact_log_integrable hi.aestronglyMeasurable hM hD hn hb hs (0:Plane)
  simp only [zero_sub,norm_neg] at h0
  have hx := bounded_compact_log_integrable hi.aestronglyMeasurable hM hD hn hb hs x
  have hc : Integrable (fun z=>(Real.log ‖z‖-Real.log ‖x-z‖)*f z) := by
    convert h0.sub hx using 1
    funext z
    simp only [Pi.sub_apply]
    ring
  have hr := planar_bounded_renormalized_kernel_integrable hi hM hn hb x
  have hbnd : ∀z:Plane,(Real.log ‖z‖-Real.log ‖x-z‖)*f z≤
      -(f z*(Real.log ‖x-z‖-Real.log (1+‖z‖))) := by
    intro z
    have hl : Real.log ‖z‖≤Real.log (1+‖z‖) := by
      by_cases hz : z=0
      · simp [hz]
      · exact Real.log_le_log (norm_pos_iff.mpr hz) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hl (hn z)]
  have hh := integral_mono hc hr.neg hbnd
  refine ⟨hc,?_⟩
  have hm := mul_le_mul_of_nonneg_left hh (by positivity : 0≤1/(2*Real.pi))
  simp only [Pi.neg_apply,integral_neg] at hm
  simpa only [planarRenormalizedPotential,one_div,mul_neg,neg_mul] using hm

end PlanarArxiv.Multicore
