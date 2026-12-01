import FiniteTailActualIdentity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

/-- The exact tail formula holds on a whole ordinary parameter
neighborhood. Thus it identifies the true mixed parameter derivatives of
the actual profile/coefficient remainders with those of the tail integrals. -/
theorem finite_actual_tail_integral_germ {z : ℝ×(ℝ×ℝ)}
    (hρ : 0 < z.1) (hp : 1 < 1/z.1) (hq : 1 < z.2.1/z.1)
    (hstart : -(z.2.1/z.1) < z.2.2) {r : ℝ} (hr : 0 < r) :
    (fun y => finiteValueTailU y r) =ᶠ[𝓝 z]
      (fun y => -(∫ t in Ioi r,t*Real.log (t/r)*finiteSourceMapV y t)) ∧
    (fun y => finiteValueTailV y r) =ᶠ[𝓝 z]
      (fun y => -(∫ t in Ioi r,t*Real.log (t/r)*finiteSourceMapU y t)) ∧
    (fun y => finiteRadialTailU y r) =ᶠ[𝓝 z]
      (fun y => (∫ t in Ioi r,t*finiteSourceMapV y t)/r) ∧
    (fun y => finiteRadialTailV y r) =ᶠ[𝓝 z]
      (fun y => (∫ t in Ioi r,t*finiteSourceMapU y t)/r) := by
  have hcq : ContinuousAt (fun y : ℝ×(ℝ×ℝ) => y.2.1/y.1) z :=
    continuousAt_snd.fst.div continuousAt_fst hρ.ne'
  have hcp : ContinuousAt (fun y : ℝ×(ℝ×ℝ) => 1/y.1) z :=
    continuousAt_const.div continuousAt_fst hρ.ne'
  have hcs : ContinuousAt (fun y : ℝ×(ℝ×ℝ) => y.2.2+y.2.1/y.1) z :=
    continuousAt_snd.snd.add hcq
  have he : ∀ᶠ y : ℝ×(ℝ×ℝ) in 𝓝 z,
      finiteValueTailU y r=-(∫ t in Ioi r,t*Real.log (t/r)*finiteSourceMapV y t) ∧
      finiteValueTailV y r=-(∫ t in Ioi r,t*Real.log (t/r)*finiteSourceMapU y t) ∧
      finiteRadialTailU y r=(∫ t in Ioi r,t*finiteSourceMapV y t)/r ∧
      finiteRadialTailV y r=(∫ t in Ioi r,t*finiteSourceMapU y t)/r := by
    filter_upwards [continuousAt_fst.eventually (Ioi_mem_nhds hρ),
      hcp.eventually (Ioi_mem_nhds hp),hcq.eventually (Ioi_mem_nhds hq),
      hcs.eventually (Ioi_mem_nhds (show 0 < z.2.2+z.2.1/z.1 by linarith))]
      with y hyρ hyp hyq hys
    exact (finite_actual_tail_integral_identities hyρ hyp hyq (by linarith) hr).2.2.2.2
  exact ⟨he.mono (fun _ h => h.1),he.mono (fun _ h => h.2.1),
    he.mono (fun _ h => h.2.2.1),he.mono (fun _ h => h.2.2.2)⟩

end RadialPower

#print axioms RadialPower.finite_actual_tail_integral_germ
