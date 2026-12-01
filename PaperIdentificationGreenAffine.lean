import PaperIdentificationScaledGreenNorm
import PaperIdentificationActualSourceError
import LinearPhysicalGramRescaling

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary
local notation "Plane" => PlanarPDE.Plane

theorem green_affine_source_identity (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {δ:ℝ} (hδ:0<δ) (ξ x:Plane) (f:Plane→ℝ) :
    GreenOperator.potential D hg (fun z=>(δ^2)⁻¹*f (δ⁻¹ • (z-ξ))) x=
      ∫y,GreenOperator.K D hg (x,ξ+δ • y)*f y := by
  rw [GreenOperator.potential,setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz=>by
    have hm:(x,z)∉GreenOperator.offDiagonal D:=fun he=>hz he.2.1
    rw [GreenOperator.K,indicator_of_notMem hm,zero_mul])]
  rw [RadialPower.LinearInverse.plane_integral_affine_scale _ hδ ξ,←integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun y=>by
    dsimp only
    rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hδ.ne',one_smul]
    field_simp [hδ.ne'])

theorem green_log_source_error_bound (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x) :
    ∃K>0,∀γ δ C:ℝ,0<δ→0≤C→∀f:Plane→ℝ,LogSourceErrorBound γ δ C f→∀ξ x:Plane,
      |GreenOperator.potential D hg (fun z=>(δ^2)⁻¹*f (δ⁻¹ • (z-ξ))) x|≤
        K*C*(1+|Real.log δ|)*δ^γ := by
  obtain ⟨K,hK,hb⟩:=scaled_green_source_sup_bound D hg
  refine ⟨K,hK,?_⟩
  intro γ δ C hδ hC f hf ξ x
  have hmass:(∫y,|f y|)≤C*δ^γ:=by
    apply (integral_mono hf.1.norm hf.2.1 (fun y=>?_)).trans hf.2.2.2
    change |f y|≤(1+|Real.log ‖y‖|)*|f y|
    nlinarith [mul_nonneg (abs_nonneg (Real.log ‖y‖)) (abs_nonneg (f y))]
  rw [green_affine_source_identity D hg hδ]
  have hh:=(hb δ hδ ξ x f hf.1 (C*δ^γ) (mul_nonneg hC (Real.rpow_nonneg hδ.le _)) hf.2.2.1 hmass).2
  convert hh using 1
  ring

end PlanarArxiv.Multicore
