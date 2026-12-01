import ReducedC1ConfigurationNorm
import UniqueReducedZeroConvex

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace RadialPower.ReducedC1

/-- The actual two-supremum norm controls each pointwise value and full
derivative. Compactness and true ambient C1 supply both bounded images. -/
theorem configurationC1Error_pointwise {X Y ι:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype ι]
    {K:Set X} (hK:IsCompact K) {F G:X→ι→Y}
    (hF:∀x∈K,ContDiffAt ℝ 1 F x) (hG:∀x∈K,ContDiffAt ℝ 1 G x)
    {x:X} (hx:x∈K) :
    ‖F x-G x‖≤configurationC1Error K F G ∧
      ‖fderiv ℝ F x-fderiv ℝ G x‖≤configurationC1Error K F G := by
  have hv:ContinuousOn (fun x=>‖F x-G x‖) K:=by
    intro y hy
    exact ((hF y hy).continuousAt.sub (hG y hy).continuousAt).norm.continuousWithinAt
  have hd:ContinuousOn (fun x=>‖fderiv ℝ F x-fderiv ℝ G x‖) K:=by
    intro y hy
    exact (((hF y hy).continuousAt_fderiv (by norm_num)).sub
      ((hG y hy).continuousAt_fderiv (by norm_num))).norm.continuousWithinAt
  have hbv:=(hK.bddAbove_image hv).insert 0
  have hbd:=(hK.bddAbove_image hd).insert 0
  have h0v:=le_csSup hbv (mem_insert 0 _)
  have h0d:=le_csSup hbd (mem_insert 0 _)
  have hpx:=le_csSup hbv (mem_insert_of_mem 0 (mem_image_of_mem (fun y=>‖F y-G y‖) hx))
  have hdx:=le_csSup hbd (mem_insert_of_mem 0
    (mem_image_of_mem (fun y=>‖fderiv ℝ F y-fderiv ℝ G y‖) hx))
  unfold configurationC1Error
  constructor <;> linarith

end RadialPower.ReducedC1
namespace RadialPower.ReducedEquations

/-- An invertible derivative and actual C1 at the base point give one fixed
ball and one perturbation budget. Every genuine C1 perturbation satisfying
the derivative budget is injective there with invertible derivatives. -/
theorem fixed_convex_C1_perturbation_neighborhood {E:Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {G:E→E} {a:E} (H:E≃L[ℝ]E) (hG:ContDiffAt ℝ 1 G a)
    (hD:HasFDerivAt G H.toContinuousLinearMap a) :
    ∃r δ:ℝ,0<r ∧ 0<δ ∧ ∀F:E→E,
      ContDiffOn ℝ 1 F (ball a r) →
      (∀x∈ball a r,‖fderiv ℝ F x-fderiv ℝ G x‖≤δ) →
      (∀x∈ball a r,∀y∈ball a r,
        (1/2:ℝ)*‖x-y‖≤‖H.symm (F x-F y)‖) ∧
      InjOn F (ball a r) ∧
      (∀x∈ball a r,∃L:E≃L[ℝ]E,L.toContinuousLinearMap=fderiv ℝ F x) := by
  let B:=‖H.symm.toContinuousLinearMap‖+1
  have hB:0<B:=by dsimp [B]; positivity
  let δ:ℝ:=1/(4*B)
  have hδ:0<δ:=by dsimp [δ]; positivity
  have hn:ContinuousAt (fun x=>‖fderiv ℝ G x-H.toContinuousLinearMap‖) a:=
    ((hG.continuousAt_fderiv (by norm_num)).sub continuousAt_const).norm
  have hnear:∀ᶠx in 𝓝 a,‖fderiv ℝ G x-H.toContinuousLinearMap‖<δ:=by
    have hh:=hn.eventually (gt_mem_nhds (by simpa only [hD.fderiv,sub_self,norm_zero] using hδ))
    exact hh
  obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp hnear
  refine ⟨r,δ,hr,hδ,?_⟩
  intro F hF herr
  apply convex_C1_half_perturbation isOpen_ball (convex_ball a r) F H hF
  intro x hx
  have htot:‖fderiv ℝ F x-H.toContinuousLinearMap‖≤2*δ:=by
    have hh:=norm_add_le (fderiv ℝ F x-fderiv ℝ G x)
      (fderiv ℝ G x-H.toContinuousLinearMap)
    rw [sub_add_sub_cancel] at hh
    have hgx:‖fderiv ℝ G x-H.toContinuousLinearMap‖<δ:=hball hx
    linarith [herr x hx]
  have he:H.symm.toContinuousLinearMap.comp (fderiv ℝ F x)-ContinuousLinearMap.id ℝ E=
      H.symm.toContinuousLinearMap.comp (fderiv ℝ F x-H.toContinuousLinearMap):=by
    ext v
    simp only [sub_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply,ContinuousLinearEquiv.coe_coe,map_sub,
      ContinuousLinearEquiv.symm_apply_apply]
  rw [he]
  calc
    _ ≤ ‖H.symm.toContinuousLinearMap‖*‖fderiv ℝ F x-H.toContinuousLinearMap‖:=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ B*(2*δ):=mul_le_mul (by dsimp [B]; linarith) htot (norm_nonneg _) hB.le
    _ = 1/2:=by dsimp [δ]; field_simp; norm_num

theorem logarithmic_error_eventually_small {C δ:ℝ} (hδ:0<δ) :
    ∃P:ℝ,0<P ∧ ∀p≥P,C*Real.log p/p<δ := by
  have hh:Tendsto (fun p:ℝ=>C*Real.log p/p) atTop (𝓝 0):=by
    have ht:=(Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).const_mul C
    simpa only [pow_one,one_mul,add_zero,mul_zero,mul_div_assoc] using ht
  obtain ⟨P,hP⟩:=Filter.eventually_atTop.mp (hh.eventually (gt_mem_nhds hδ))
  exact ⟨max 1 P,zero_lt_one.trans_le (le_max_left _ _),
    fun p hp=>hP p ((le_max_right _ _).trans hp)⟩

end RadialPower.ReducedEquations
