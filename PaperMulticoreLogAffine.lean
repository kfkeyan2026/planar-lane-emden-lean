import ReversePohozaevPhysicalMass

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
namespace PlanarArxiv.Multicore
open RadialPower.ReversePohozaev RadialPower.ProjectedLinear
local notation "Plane" => PlanarPDE.Plane

/-- Exact two-dimensional affine change of variables for the centered
logarithmic potential, using the same physical normalization balance. -/
theorem normalized_log_power_integral {p q δ A B ρ : ℝ} (hp : 0<p)
    (hδ : 0<δ) (hA : 0<A) (hB : 0<B)
    (hbal : δ^2*q*B^p/A=1) (w : Plane→ℝ) (ξ y : Plane)
    (hw : ∀x∈ball ξ ρ,0≤w x) :
    (q/A)*(∫z in ball ξ ρ,
      (Real.log ‖ξ-z‖-Real.log ‖ξ+δ • y-z‖)*(w z)^p)=
    ∫z in ball (0:Plane) (ρ/δ),(Real.log ‖z‖-Real.log ‖y-z‖)*
      RadialPower.powerSource p (p*(w (ξ+δ • z)/B-1)) := by
  have hBp : 0<B^p := Real.rpow_pos_of_pos hB p
  have hcoef : (q/A)*δ^2=1/B^p := by
    have hb : δ^2*q*B^p=A := (div_eq_one_iff_eq hA.ne').mp hbal
    field_simp [hA.ne',hBp.ne']
    nlinarith only [hb]
  rw [plane_core_integral_affine _ hδ ξ ρ,←mul_assoc,hcoef,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_ball,
    (volume.restrict (ball (0:Plane) (ρ/δ))).ae_ne 0,
    (volume.restrict (ball (0:Plane) (ρ/δ))).ae_ne y] with z hz hz0 hzy
  have hwz := hw _ ((affine_core_mem_iff hδ ξ z ρ).mpr hz)
  have hn : 1+p*(w (ξ+δ • z)/B-1)/p=w (ξ+δ • z)/B := by field_simp; ring
  have hpower : RadialPower.powerSource p (p*(w (ξ+δ • z)/B-1))=
      (w (ξ+δ • z))^p/B^p := by
    change (max (1+p*(w (ξ+δ • z)/B-1)/p) 0)^p=_
    rw [hn,max_eq_left (div_nonneg hwz hB.le),Real.div_rpow hwz hB.le]
  have hnorm₁ : ‖ξ-(ξ+δ • z)‖=δ*‖z‖ := by
    rw [norm_sub_rev,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
  have hnorm₂ : ‖ξ+δ • y-(ξ+δ • z)‖=δ*‖y-z‖ := by
    rw [add_sub_add_left_eq_sub,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
  have hyz : y-z≠0 := sub_ne_zero.mpr (Ne.symm hzy)
  rw [hnorm₁,hnorm₂,Real.log_mul hδ.ne' (norm_ne_zero_iff.mpr hz0),
    Real.log_mul hδ.ne' (norm_ne_zero_iff.mpr hyz),hpower]
  ring

end PlanarArxiv.Multicore
