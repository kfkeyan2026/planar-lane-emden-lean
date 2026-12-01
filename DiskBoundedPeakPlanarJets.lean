import RadialPlanarJetBounds
import DiskBoundedPeakSourceMass
import DiskRadialMass

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting InnerProductSpace
open scoped Topology
namespace PlanarPDE.DiskAllPath
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- True planar first and second derivative operator bounds away from the
center, expressed only through the actual source and its radial mass average. -/
theorem radial_planar_exterior_jets {w dw f : ℝ→ℝ}
    (h : RegularEquation w dw f) (hd0 : dw 0=0)
    {M : ℝ} (hf : ∀t≥0,|f t-f 0|≤M*t^2)
    {x:E} (hx : x≠0) (hx1 : ‖x‖≤1) :
    ‖fderiv ℝ (fun y:E=>w ‖y‖) x‖≤|massAverage f ‖x‖| ∧
    ‖fderiv ℝ (fderiv ℝ (fun y:E=>w ‖y‖)) x‖≤|f ‖x‖|+3*|massAverage f ‖x‖| := by
  have hr : 0<‖x‖ := norm_pos_iff.mpr hx
  constructor
  · rw [(h.radial_hasFDerivAt_massAverage hd0 x).fderiv,norm_smul,Real.norm_eq_abs,innerSL_apply_norm]
    exact mul_le_of_le_one_right (abs_nonneg _) hx1
  · rw [h.radial_hessian hd0 hf]
    have hfirst : ‖(radialDerivative (massAverageSlope f) x).smulRight (innerSL ℝ x)‖≤
        |f ‖x‖|+2*|massAverage f ‖x‖| := by
      rw [ContinuousLinearMap.norm_smulRight_apply,innerSL_apply_norm]
      refine (mul_le_mul_of_nonneg_right (radialDerivative_norm_le _ _) (norm_nonneg _)).trans ?_
      rw [massAverageSlope,if_neg hr.ne',abs_div,abs_of_pos hr,div_mul_cancel₀ _ hr.ne']
      simpa only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] using abs_sub (f ‖x‖) (2*massAverage f ‖x‖)
    have hsecond : ‖massAverage f ‖x‖ • ((innerSL ℝ : E →L[ℝ] (E →L[ℝ] ℝ)).restrictScalars ℝ)‖≤|massAverage f ‖x‖| := by
      apply ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _)
      intro u
      change ‖massAverage f ‖x‖ • innerSL ℝ u‖ ≤ |massAverage f ‖x‖| * ‖u‖
      rw [norm_smul,Real.norm_eq_abs,innerSL_apply_norm]
    have ht := norm_add_le
      ((radialDerivative (massAverageSlope f) x).smulRight (innerSL ℝ x))
      (massAverage f ‖x‖ • ((innerSL ℝ : E →L[ℝ] (E →L[ℝ] ℝ)).restrictScalars ℝ))
    linarith

/-- A decreasing nonnegative radial density is bounded pointwise by its true
integrated mass. No pointwise source estimate is assumed. -/
theorem radial_source_le_total_mass {g : ℝ→ℝ}
    (hc : ContinuousOn g (Icc 0 1)) (hg : ∀r∈Icc 0 1,0≤g r)
    (ha : AntitoneOn g (Icc 0 1)) {r:ℝ} (hr : 0<r) (hr1 : r≤1) :
    0≤radialMass g r ∧ radialMass g r≤radialMass g 1 ∧
      g r≤2*radialMass g 1/r^2 := by
  have hm := radialMass_monotoneOn hc hg
  have hn : 0≤radialMass g r := by
    simpa only [radialMass,intervalIntegral.integral_same] using hm (by norm_num) ⟨hr.le,hr1⟩ hr.le
  have htotal : radialMass g r≤radialMass g 1 := hm ⟨hr.le,hr1⟩ (by norm_num) hr1
  have hi : IntervalIntegrable (fun t=>t*g t) volume 0 r :=
    (continuousOn_id.mul (hc.mono (fun _ ht=>⟨ht.1,ht.2.trans hr1⟩))).intervalIntegrable_of_Icc hr.le
  have hconst : IntervalIntegrable (fun t:ℝ=>t*g r) volume 0 r :=
    (continuous_id.mul continuous_const).intervalIntegrable _ _
  have hle := intervalIntegral.integral_mono_on hr.le hconst hi (fun t ht=>
    mul_le_mul_of_nonneg_left (ha ⟨ht.1,ht.2.trans hr1⟩ ⟨hr.le,hr1⟩ ht.2) ht.1)
  rw [intervalIntegral.integral_mul_const,integral_id] at hle
  change _≤radialMass g r at hle
  refine ⟨hn,htotal,(le_div_iff₀ (sq_pos_of_pos hr)).mpr ?_⟩
  nlinarith

end PlanarPDE.DiskAllPath
