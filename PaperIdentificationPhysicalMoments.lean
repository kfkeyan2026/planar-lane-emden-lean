import PaperIdentificationActualSourceMoments
import PaperMulticoreLogAffine

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
namespace PlanarArxiv.Multicore
open RadialPower RadialPower.ProjectedLinear
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- True affine source change of variables, including the exact planar
Jacobian and the normalization balance, with an arbitrary test function. -/
theorem normalized_core_test_integral {p q δ A B R:ℝ}
    (hp:0<p) (hδ:0<δ) (hA:0<A) (hB:0<B) (hbal:δ^2*q*B^p/A=1)
    (w:Plane→ℝ) (ξ:Plane) (hw:∀z∈ball ξ R,0≤w z) (θ:Plane→ℝ) :
    (q/A)*(∫z in ball ξ R,θ z*(w z)^p)=
      ∫y,θ (ξ+δ • y)*(ball (0:Plane) (R/δ)).indicator
        (fun z=>powerSource p (p*(w (ξ+δ • z)/B-1))) y := by
  have hBp:0<B^p:=Real.rpow_pos_of_pos hB p
  have hcoef:(q/A)*δ^2=1/B^p:=by
    have hb:δ^2*q*B^p=A:=(div_eq_one_iff_eq hA.ne').mp hbal
    field_simp [hA.ne',hBp.ne']
    nlinarith only [hb]
  have hid:(fun y=>θ (ξ+δ • y)*(ball (0:Plane) (R/δ)).indicator
      (fun z=>powerSource p (p*(w (ξ+δ • z)/B-1))) y)=
    (ball (0:Plane) (R/δ)).indicator
      (fun y=>θ (ξ+δ • y)*powerSource p (p*(w (ξ+δ • y)/B-1))):=by
    funext y
    by_cases hy:y∈ball (0:Plane) (R/δ) <;> simp [hy]
  rw [hid,integral_indicator measurableSet_ball,plane_core_integral_affine _ hδ ξ R,
    ←mul_assoc,hcoef,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  have hwz:=hw _ ((affine_core_mem_iff hδ ξ z R).mpr hz)
  have hn:1+p*(w (ξ+δ • z)/B-1)/p=w (ξ+δ • z)/B:=by field_simp; ring
  change (1/B^p)*(θ (ξ+δ • z)*(w (ξ+δ • z))^p)=
    θ (ξ+δ • z)*(max (1+p*(w (ξ+δ • z)/B-1)/p) 0)^p
  rw [hn,max_eq_left (div_nonneg hwz hB.le),Real.div_rpow hwz hB.le]
  ring

/-- At the actual peak, the singular part of the physical Green
integral is precisely the source mass times log(1/delta), minus its
normalized logarithmic moment. The diagonal is discarded only a.e. -/
theorem normalized_core_self_log_integral {p q δ A B R:ℝ}
    (hp:0<p) (hδ:0<δ) (hA:0<A) (hB:0<B) (hbal:δ^2*q*B^p/A=1)
    (w:Plane→ℝ) (ξ:Plane) (hw:∀z∈ball ξ R,0≤w z)
    (hF:Integrable ((ball (0:Plane) (R/δ)).indicator
      (fun z=>powerSource p (p*(w (ξ+δ • z)/B-1)))))
    (hLF:Integrable (fun y=>Real.log ‖y‖*(ball (0:Plane) (R/δ)).indicator
      (fun z=>powerSource p (p*(w (ξ+δ • z)/B-1))) y)) :
    let F:=(ball (0:Plane) (R/δ)).indicator
      (fun z=>powerSource p (p*(w (ξ+δ • z)/B-1)))
    (q/A)*(∫z in ball ξ R,(-(Real.log ‖ξ-z‖)/(2*Real.pi))*(w z)^p)=
      (Real.log (1/δ)/(2*Real.pi))*(∫y,F y)-(1/(2*Real.pi))*(∫y,Real.log ‖y‖*F y) := by
  dsimp only
  rw [normalized_core_test_integral hp hδ hA hB hbal w ξ hw]
  let F:=(ball (0:Plane) (R/δ)).indicator
    (fun z=>powerSource p (p*(w (ξ+δ • z)/B-1)))
  have he:(fun y=>(-(Real.log ‖ξ-(ξ+δ • y)‖)/(2*Real.pi))*F y)=ᵐ[volume]
      (fun y=>(Real.log (1/δ)/(2*Real.pi))*F y-
        (1/(2*Real.pi))*(Real.log ‖y‖*F y)):=by
    filter_upwards [volume.ae_ne (0:Plane)] with y hy
    have hn:‖ξ-(ξ+δ • y)‖=δ*‖y‖:=by
      rw [norm_sub_rev,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
    rw [hn,Real.log_mul hδ.ne' (norm_ne_zero_iff.mpr hy),one_div,Real.log_inv]
    ring
  rw [integral_congr_ae he,integral_sub (hF.const_mul _) (hLF.const_mul _),
    integral_const_mul,integral_const_mul]

end PlanarArxiv.Multicore
