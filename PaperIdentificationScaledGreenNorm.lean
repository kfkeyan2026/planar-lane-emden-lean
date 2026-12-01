import PaperIdentificationNegativeLog
import PaperGreenOperator

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric MeasureTheory
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary
open RadialPower.ReversePohozaev
local notation "Plane" => PlanarPDE.Plane

theorem scaled_kernel_log_bound (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {δ:ℝ} (hδ:0<δ) (ξ x y:Plane) :
    0≤GreenOperator.K D hg (x,ξ+δ • y) ∧
    GreenOperator.K D hg (x,ξ+δ • y)≤
      (|Real.log (GreenOperator.radius D)|+|Real.log δ|+
        negativePlanarLog (δ⁻¹ • (x-ξ)-y))/(2*Real.pi) := by
  by_cases hz:(x,ξ+δ • y)∈GreenOperator.offDiagonal D
  · have hx:=hz.1
    have hy:=hz.2.1
    have hne:x≠ξ+δ • y:=hz.2.2
    obtain ⟨hn,hb⟩:=GreenOperator.kernel_bounds D hg hx hy
    refine ⟨hn,hb.trans ?_⟩
    have he:x-(ξ+δ • y)=δ • (δ⁻¹ • (x-ξ)-y):=by
      rw [smul_sub,smul_smul,mul_inv_cancel₀ hδ.ne',one_smul]
      abel
    have hnorm:‖x-(ξ+δ • y)‖=δ*‖δ⁻¹ • (x-ξ)-y‖:=by
      rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
    have hnz:‖δ⁻¹ • (x-ξ)-y‖≠0:=by
      intro hh
      have hh':=norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
      rw [hnorm,hh,mul_zero] at hh'
      exact hh' rfl
    rw [hnorm,Real.log_div (GreenOperator.radius_pos D).ne' (mul_ne_zero hδ.ne' hnz),
      Real.log_mul hδ.ne' hnz]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hh:=neg_log_le_negativePlanarLog (δ⁻¹ • (x-ξ)-y)
    linarith [le_abs_self (Real.log (GreenOperator.radius D)),neg_le_abs (Real.log δ)]
  · rw [GreenOperator.K,indicator_of_notMem hz]
    exact ⟨le_rfl,div_nonneg
      (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (negativePlanarLog_nonneg _)) (by positivity)⟩

/-- A genuine Green potential of a rescaled signed source is uniformly
controlled by its L1 and supremum bounds. The logarithmic scale is the
only loss, uniformly up to the actual boundary and for all observations. -/
theorem scaled_green_source_sup_bound (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x) :
    ∃C>0,∀δ:ℝ,0<δ→∀ξ x:Plane,∀f:Plane→ℝ,Integrable f→∀A:ℝ,0≤A→
      (∀y,|f y|≤A)→(∫y,|f y|)≤A→
      Integrable (fun y=>GreenOperator.K D hg (x,ξ+δ • y)*f y) ∧
        |∫y,GreenOperator.K D hg (x,ξ+δ • y)*f y|≤C*A*(1+|Real.log δ|) := by
  let N:=∫z:ℂ,negativeLogKernel z
  have hN:0≤N:=integral_nonneg negativeLogKernel_nonneg
  let C:=(|Real.log (GreenOperator.radius D)|+N+1)/(2*Real.pi)
  have hC:0<C:=by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro δ hδ ξ x f hf A hA hb hm
  let L:=|Real.log (GreenOperator.radius D)|+|Real.log δ|
  let X:=δ⁻¹ • (x-ξ)
  have hL:0≤L:=by dsimp [L]; positivity
  obtain ⟨hiN,hbN⟩:=bounded_source_negativePlanarLog hf.aestronglyMeasurable hA hb X
  have hi:Integrable (fun y=>(L*|f y|+negativePlanarLog (X-y)*|f y|)/(2*Real.pi)):=
    ((hf.norm.const_mul L).add hiN).div_const _
  have he:Measurable (fun y=>GreenOperator.K D hg (x,ξ+δ • y)):=
    (GreenOperator.measurable_K D hg).comp
      (continuous_const.prodMk (continuous_const.add (continuous_id.const_smul δ))).measurable
  have hbound:∀y,|GreenOperator.K D hg (x,ξ+δ • y)*f y|≤
      (L*|f y|+negativePlanarLog (X-y)*|f y|)/(2*Real.pi):=by
    intro y
    obtain ⟨hn,hu⟩:=scaled_kernel_log_bound D hg hδ ξ x y
    rw [abs_mul,abs_of_nonneg hn]
    have hh:=mul_le_mul_of_nonneg_right hu (abs_nonneg (f y))
    change _≤((L+negativePlanarLog (X-y))/(2*Real.pi))*|f y| at hh
    convert hh using 1
    ring
  have hfi:=hi.mono' (he.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Eventually.of_forall hbound)
  refine ⟨hfi,?_⟩
  have hh:|∫y,GreenOperator.K D hg (x,ξ+δ • y)*f y|≤
      (L*(∫y,|f y|)+(∫y,negativePlanarLog (X-y)*|f y|))/(2*Real.pi):=by
    have ht:=(abs_integral_le_integral_abs (f:=fun y=>GreenOperator.K D hg (x,ξ+δ • y)*f y)).trans
      (integral_mono_ae hfi.norm hi (Eventually.of_forall hbound))
    have hiL:Integrable (fun y=>L*|f y|):=hf.norm.const_mul L
    rw [integral_div,integral_add hiL hiN,integral_const_mul] at ht
    exact ht
  have hraw:|∫y,GreenOperator.K D hg (x,ξ+δ • y)*f y|≤A*(L+N)/(2*Real.pi):=by
    apply hh.trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    change _≤A*N at hbN
    nlinarith [mul_le_mul_of_nonneg_left hm hL]
  apply hraw.trans
  have hfactor:L+N≤(|Real.log (GreenOperator.radius D)|+N+1)*(1+|Real.log δ|):=by
    dsimp only [L]
    nlinarith [abs_nonneg (Real.log (GreenOperator.radius D)),abs_nonneg (Real.log δ)]
  dsimp only [C]
  have hh:=mul_le_mul_of_nonneg_left hfactor hA
  apply (div_le_div_of_nonneg_right hh (by positivity : 0≤2*Real.pi)).trans_eq
  ring

end PlanarArxiv.Multicore
