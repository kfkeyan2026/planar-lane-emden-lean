import LinearCoreLogPlane
import LinearCoreLogScales

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
namespace RadialPower.ProjectedLinear
open ProjectionCell
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem log_norm_ball_integrable_bound {D:ℝ} (hD:0<D) (ξ:E) :
    IntegrableOn (fun x:E=>|Real.log ‖x-ξ‖|) (ball ξ D) ∧
    (∫x in ball ξ D,|Real.log ‖x-ξ‖|)≤(1+D)^(3:ℝ)*coreLogMass 3 := by
  let A:ℝ:=(1+D)^(3:ℝ)
  let W:=fun x:E=>coreLogDensity 3 ‖x-ξ‖
  have hi:Integrable W := (core_log_plane_integrable (m:=3) (by norm_num)).comp_sub_right ξ
  have hb:∀x∈ball ξ D,|Real.log ‖x-ξ‖|≤A*W x := by
    intro x hx
    have hr:‖x-ξ‖<D := by simpa only [mem_ball,dist_eq_norm] using hx
    have hpow:(1+D)^(-(3:ℝ))≤(1+‖x-ξ‖)^(-(3:ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
    have hrec:1≤A*(1+‖x-ξ‖)^(-(3:ℝ)) := by
      calc
        _ = A*(1+D)^(-(3:ℝ)) := by dsimp [A]; rw [←Real.rpow_add (by positivity)]; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by dsimp [A]; positivity)
    calc
      _ ≤ 1+|Real.log ‖x-ξ‖| := by linarith
      _ = (1+|Real.log ‖x-ξ‖|)*1 := (mul_one _).symm
      _ ≤ (1+|Real.log ‖x-ξ‖|)*(A*(1+‖x-ξ‖)^(-(3:ℝ))) :=
        mul_le_mul_of_nonneg_left hrec (by positivity)
      _ = _ := by dsimp [W,coreLogDensity]; ring
  have hm:Measurable (fun x:E=>|Real.log ‖x-ξ‖|) :=
    (Real.measurable_log.comp (continuous_id.sub continuous_const).norm.measurable).abs
  have hI:IntegrableOn (fun x:E=>|Real.log ‖x-ξ‖|) (ball ξ D) := by
    apply (hi.const_mul A).integrableOn.mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    simpa only [Real.norm_eq_abs,abs_abs] using hb x hx
  refine ⟨hI,?_⟩
  have hIle:(∫x in ball ξ D,|Real.log ‖x-ξ‖|)≤∫x in ball ξ D,A*W x :=
    integral_mono_ae hI (hi.const_mul A).integrableOn
      (by filter_upwards [ae_restrict_mem measurableSet_ball] with x hx; exact hb x hx)
  apply hIle.trans
  have hh:=setIntegral_le_integral (s:=ball ξ D) (hi.const_mul A) (ae_of_all _ (fun x=>
    mul_nonneg (by dsimp [A]; positivity) (core_log_density_nonneg 3 (norm_nonneg _))))
  have ht:(∫x:E,W x)=coreLogMass 3 := by
    exact integral_sub_right_eq_self (fun x:E=>coreLogDensity 3 ‖x‖) ξ
  rw [integral_const_mul,integral_const_mul,ht] at hh
  simpa only [integral_const_mul, A] using hh

theorem actual_core_log_ball_bound {D H:ℝ} (hD:0<D) (hH:0≤H) :
    ∃C:ℝ,0<C ∧ ∀p κ ell:ℝ,1≤p→0<κ→|ell|≤H→∀ξ:E,
      IntegrableOn (fun x:E=>|Real.log (‖x-ξ‖/Real.exp (-(p*concentrationRate κ+ell)))|) (ball ξ D) ∧
      (∫x in ball ξ D,|Real.log (‖x-ξ‖/Real.exp (-(p*concentrationRate κ+ell)))|)≤C*p := by
  let J:ℝ:=(1+D)^(3:ℝ)*coreLogMass 3
  have hJ:0≤J := mul_nonneg (by positivity) (core_log_mass_nonneg 3)
  let V:ℝ:=D^2*Real.pi
  have hV:0≤V := by dsimp [V]; positivity
  let C:=J+V*(1/2+H)+1
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro p κ ell hp hκ hell ξ
  let δ:=Real.exp (-(p*concentrationRate κ+ell))
  have hδ:0<δ := Real.exp_pos _
  obtain ⟨hI,hIb⟩:=log_norm_ball_integrable_bound hD ξ
  have hLc:IntegrableOn (fun _x:E=>(1/2+H)*p) (ball ξ D) :=
    integrableOn_const (measure_ball_ne_top)
  have hb:∀x:E,|Real.log (‖x-ξ‖/δ)|≤|Real.log ‖x-ξ‖|+(1/2+H)*p := fun x=>
    (abs_log_ratio_le hδ).trans (add_le_add le_rfl (actual_scale_abs_log_bound hp hκ hell))
  have hM:Measurable (fun x:E=>|Real.log (‖x-ξ‖/δ)|) :=
    (Real.measurable_log.comp ((continuous_id.sub continuous_const).norm.div_const δ).measurable).abs
  have hL:IntegrableOn (fun x:E=>|Real.log (‖x-ξ‖/δ)|) (ball ξ D) :=
    (hI.add hLc).mono' hM.aestronglyMeasurable
      (ae_of_all _ (fun x=>by simpa only [Real.norm_eq_abs,abs_abs,Pi.add_apply] using hb x))
  refine ⟨hL,?_⟩
  have hh:=integral_mono_ae hL (hI.add hLc) (ae_of_all _ hb)
  simp only [Pi.add_apply] at hh
  rw [integral_add hI hLc,setIntegral_const,smul_eq_mul] at hh
  have hvol:volume.real (ball ξ D)=V := by
    simp [Measure.real,EuclideanSpace.volume_ball_fin_two,ENNReal.toReal_mul,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hD.le,ENNReal.toReal_ofReal Real.pi_pos.le,V]
  rw [hvol] at hh
  change _≤C*p
  change _≤J at hIb
  dsimp [C]
  nlinarith [mul_le_mul_of_nonneg_left hp hJ]

end RadialPower.ProjectedLinear
