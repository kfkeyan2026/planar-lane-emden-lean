import PaperIdentificationLogSourceNorm
import PaperIdentificationCoreSource
import PaperIdentificationSmallCenterSource

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
namespace PlanarArxiv.Multicore
open PlanarArxiv.LogInverse RadialPower
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The true core source error has a small global integrable envelope.
The centered physical field is multiplied by the actual mean slope;
outside the core only the genuine radial tail remains. -/
theorem actual_core_source_error_envelope {p m γ r δ C E H B:ℝ}
    (hp:1<p) (hγ:0≤γ) (hγ1:γ≤1) (hr:0<r) (hδ:0<δ)
    (hC:0≤C) (hE:0≤E) (hH:0≤H) (hB:0≤B)
    (a b h:Plane→ℝ)
    (hc:∀z,|truncatedMeanSlope p (r/δ) a b z|≤C*(1+‖z‖)^(-m))
    (hh:∀z,|h z|≤H*min (δ*‖z‖) 1)
    (he:∀z∈ball (0:Plane) (r/δ),|b z-a z-h z|≤E*δ^γ*ell z)
    (hg:∀z,|powerSource p (a z)|≤B*(1+‖z‖)^(-m)) :
    ∀z,|(ball (0:Plane) (r/δ)).indicator (fun z=>powerSource p (b z)) z-powerSource p (a z)|≤
      ((C*(E+H)+B*r^(-γ))*δ^γ)*(1+‖z‖)^(-(m-γ))*ell z := by
  intro z
  have hx:0<(1:ℝ)+‖z‖:=by positivity
  have hW:0≤(1+‖z‖)^(-(m-γ)):=Real.rpow_nonneg hx.le _
  have hδγ:0≤δ^γ:=Real.rpow_nonneg hδ.le _
  have hell:0≤ell z:=zero_le_one.trans (one_le_ell z)
  have hdec:(1+‖z‖)^(-m)≤(1+‖z‖)^(-(m-γ)):=
    Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg z]) (by linarith)
  by_cases hz:z∈ball (0:Plane) (r/δ)
  · rw [indicator_of_mem hz,←truncatedMeanSlope_source_identity hp a b z hz]
    have hf:|truncatedMeanSlope p (r/δ) a b z*(b z-a z-h z)|≤
        C*E*δ^γ*(1+‖z‖)^(-(m-γ))*ell z := by
      rw [abs_mul]
      have hb:|truncatedMeanSlope p (r/δ) a b z|≤C*(1+‖z‖)^(-(m-γ)):=
        (hc z).trans (mul_le_mul_of_nonneg_left hdec hC)
      have hh':=mul_le_mul hb (he z hz) (abs_nonneg _) (mul_nonneg hC hW)
      nlinarith only [hh']
    have hch:=small_center_coefficient_envelope hγ hγ1 hδ.le hC hH hc hh z
    have hch':|truncatedMeanSlope p (r/δ) a b z*h z|≤C*H*δ^γ*(1+‖z‖)^(-(m-γ))*ell z :=
      hch.trans (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_ell z)
          (show 0≤C*H*δ^γ*(1+‖z‖)^(-(m-γ)) by positivity))
    have hsplit:truncatedMeanSlope p (r/δ) a b z*(b z-a z)=
      truncatedMeanSlope p (r/δ) a b z*(b z-a z-h z)+truncatedMeanSlope p (r/δ) a b z*h z:=by ring
    rw [hsplit]
    have htri:=abs_add_le (truncatedMeanSlope p (r/δ) a b z*(b z-a z-h z))
      (truncatedMeanSlope p (r/δ) a b z*h z)
    have htail:0≤B*r^(-γ)*δ^γ*(1+‖z‖)^(-(m-γ))*ell z:=by positivity
    nlinarith
  · rw [indicator_of_notMem hz,zero_sub,abs_neg]
    have hzR:r/δ≤‖z‖:=le_of_not_gt (fun hh=>hz (mem_ball_zero_iff.mpr hh))
    have hsmall:(1+‖z‖)^(-γ)≤(r/δ)^(-γ):=
      Real.rpow_le_rpow_of_nonpos (div_pos hr hδ) (by linarith) (by linarith)
    have heR:(r/δ)^(-γ)=r^(-γ)*δ^γ:=by
      rw [Real.div_rpow hr.le hδ.le,Real.rpow_neg hδ.le,div_inv_eq_mul]
    have hrad:|powerSource p (a z)|≤B*r^(-γ)*δ^γ*(1+‖z‖)^(-(m-γ)) := by
      calc
        _ ≤ B*(1+‖z‖)^(-m) := hg z
        _ = B*((1+‖z‖)^(-γ)*(1+‖z‖)^(-(m-γ))) := by
          rw [←Real.rpow_add hx]
          congr 2
          ring
        _ ≤ B*((r/δ)^(-γ)*(1+‖z‖)^(-(m-γ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsmall hW) hB
        _ = _ := by rw [heR]; ring
    have hrad':B*r^(-γ)*δ^γ*(1+‖z‖)^(-(m-γ))≤
        B*r^(-γ)*δ^γ*(1+‖z‖)^(-(m-γ))*ell z := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_ell z)
        (show 0≤B*r^(-γ)*δ^γ*(1+‖z‖)^(-(m-γ)) by positivity)
    have hcore:0≤C*(E+H)*δ^γ*(1+‖z‖)^(-(m-γ))*ell z:=by positivity
    nlinarith

end PlanarArxiv.Multicore
