import PaperIdentificationPotentialEnvelope

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
namespace PlanarArxiv.Multicore
open PlanarArxiv.LogInverse
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem log_decay_envelope_le_one {m:ℝ} (hm:1 ≤ m) (z:Plane) :
    (1+‖z‖)^(-m)*ell z≤1 := by
  have hx:0<(1:ℝ)+‖z‖:=by positivity
  have hlog:=Real.log_le_sub_one_of_pos hx
  have he:ell z≤1+‖z‖:=by dsimp [ell]; linarith
  calc
    _ ≤ (1+‖z‖)^(-m)*(1+‖z‖) := mul_le_mul_of_nonneg_left he (Real.rpow_nonneg hx.le _)
    _ = (1+‖z‖)^(-m+1) := by rw [Real.rpow_add hx,Real.rpow_one]
    _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg z]) (by linarith)

/-- A logarithmic factor in a superquadratic source envelope costs only
a fixed constant in the actual supremum and absolute logarithmic moment. -/
theorem log_envelope_source_norm {m:ℝ} (hm:2 < m) :
    ∃K>0,∀A:ℝ,0≤A→∀g:Plane→ℝ,AEStronglyMeasurable g volume→
      (∀z,|g z|≤A*(1+‖z‖)^(-m)*ell z)→
      Integrable g ∧ Integrable (fun z=>(1+|Real.log ‖z‖|)*|g z|) ∧
      (∀z,|g z|≤K*A) ∧ (∫z,(1+|Real.log ‖z‖|)*|g z|)≤K*A := by
  let W:=fun z:Plane=>(1+‖z‖)^(-m)*ell z
  have hW0 (z:Plane):0≤W z:=mul_nonneg (Real.rpow_nonneg (by positivity) _) (zero_le_one.trans (one_le_ell z))
  have hWm:Measurable W := by
    dsimp [W]
    exact (((continuous_const.add continuous_norm).rpow_const
      (fun z => Or.inl (ne_of_gt (by positivity : 0 < (1:ℝ)+‖z‖)))).mul continuous_ell).measurable
  obtain ⟨B,_hB,hpre⟩:=PaperLogInverseUniformTailPrerequisites m hm
  have hWi:Integrable (fun z=>(1+|Real.log ‖z‖|)*W z) := by
    have hh:∀ᵐz ∂volume,|W z|≤1*(1+‖z‖)^(-m)*ell z:=
      Eventually.of_forall (fun z=>by rw [abs_of_nonneg (hW0 z),one_mul])
    have hw:=(hpre 1 W zero_le_one hWm.aestronglyMeasurable hh).2.1
    simpa only [abs_of_nonneg (hW0 _)] using hw
  let J:=∫z,(1+|Real.log ‖z‖|)*W z
  have hJ:0≤J:=integral_nonneg (fun z=>mul_nonneg (by positivity) (hW0 z))
  refine ⟨1+J,by positivity,?_⟩
  intro A hA g hg hd
  have hmajor:Integrable (fun z=>A*((1+|Real.log ‖z‖|)*W z)):=hWi.const_mul A
  have hbound:∀z,(1+|Real.log ‖z‖|)*|g z|≤A*((1+|Real.log ‖z‖|)*W z) := by
    intro z
    have hh:=mul_le_mul_of_nonneg_left (hd z) (show 0≤1+|Real.log ‖z‖| by positivity)
    dsimp [W]
    nlinarith only [hh]
  have hw:Integrable (fun z=>(1+|Real.log ‖z‖|)*|g z|) := by
    apply hmajor.mono' ((measurable_const.add measurable_norm.log.abs).aestronglyMeasurable.mul hg.norm)
    exact Eventually.of_forall (fun z=>by
      change abs ((1+|Real.log ‖z‖|)*|g z|) ≤ A*((1+|Real.log ‖z‖|)*W z)
      simpa only [abs_of_nonneg (by positivity : 0≤(1+|Real.log ‖z‖|)*|g z|)] using hbound z)
  have hi:Integrable g := hw.mono' hg (Eventually.of_forall (fun z=>by
    rw [Real.norm_eq_abs]
    nlinarith [abs_nonneg (g z),abs_nonneg (Real.log ‖z‖)]))
  refine ⟨hi,hw,?_,?_⟩
  · intro z
    have hh:|g z|≤A:= (hd z).trans (by
      simpa only [mul_assoc,mul_one] using mul_le_mul_of_nonneg_left
        (log_decay_envelope_le_one (show 1 ≤ m by linarith) z) hA)
    exact hh.trans (by nlinarith [mul_nonneg hA hJ])
  · have hh:=integral_mono_ae hw hmajor (Eventually.of_forall hbound)
    rw [integral_const_mul] at hh
    change _≤A*J at hh
    nlinarith

end PlanarArxiv.Multicore
