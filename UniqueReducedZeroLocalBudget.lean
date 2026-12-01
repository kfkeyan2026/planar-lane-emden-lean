import UniqueReducedZeroC1Stability

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace RadialPower.ReducedEquations

/-- A pointwise derivative budget works on every smaller subset of one
fixed neighborhood, including the boundary of a compact convex set. -/
theorem nondegenerate_local_derivative_budget {E:Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G:E→E} {a:E} (H:E≃L[ℝ]E) (hG:ContDiffAt ℝ 1 G a)
    (hD:HasFDerivAt G H.toContinuousLinearMap a) :
    ∃r δ:ℝ,0<r ∧ 0<δ ∧ ∀x∈ball a r,∀D:E→L[ℝ]E,
      ‖D-fderiv ℝ G x‖≤δ →
      ‖H.symm.toContinuousLinearMap.comp D-ContinuousLinearMap.id ℝ E‖≤(1/2:ℝ) := by
  let B:=‖H.symm.toContinuousLinearMap‖+1
  have hB:0<B:=by dsimp [B]; positivity
  let δ:ℝ:=1/(4*B)
  have hδ:0<δ:=by dsimp [δ]; positivity
  have hn:ContinuousAt (fun x=>‖fderiv ℝ G x-H.toContinuousLinearMap‖) a:=
    ((hG.continuousAt_fderiv (by norm_num)).sub continuousAt_const).norm
  have hnear:∀ᶠx in 𝓝 a,‖fderiv ℝ G x-H.toContinuousLinearMap‖<δ:=
    hn.eventually (gt_mem_nhds (by simpa only [hD.fderiv,sub_self,norm_zero] using hδ))
  obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp hnear
  refine ⟨r,δ,hr,hδ,?_⟩
  intro x hx D herr
  have hgx:‖fderiv ℝ G x-H.toContinuousLinearMap‖<δ:=hball hx
  have htot:‖D-H.toContinuousLinearMap‖≤2*δ:=by
    have hh:=norm_add_le (D-fderiv ℝ G x) (fderiv ℝ G x-H.toContinuousLinearMap)
    rw [sub_add_sub_cancel] at hh
    linarith
  have he:H.symm.toContinuousLinearMap.comp D-ContinuousLinearMap.id ℝ E=
      H.symm.toContinuousLinearMap.comp (D-H.toContinuousLinearMap):=by
    ext v
    simp only [sub_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
      ContinuousLinearEquiv.coe_coe,map_sub,ContinuousLinearEquiv.symm_apply_apply]
  rw [he]
  calc
    _ ≤ ‖H.symm.toContinuousLinearMap‖*‖D-H.toContinuousLinearMap‖:=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ B*(2*δ):=mul_le_mul (by dsimp [B]; linarith) htot (norm_nonneg _) hB.le
    _ = 1/2:=by dsimp [δ]; field_simp; norm_num

end RadialPower.ReducedEquations
