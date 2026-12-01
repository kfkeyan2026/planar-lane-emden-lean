import RadialEntirePlaneMass
import LinearPhysicalGramRescaling

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric MeasureTheory RadialShooting
namespace RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem plane_radial_exterior_integrable {F:ℝ→ℝ} {R:ℝ} (hR:0<R)
    (hi:IntegrableOn (fun r=>r*F r) (Ioi R)) :
    IntegrableOn (fun x:E=>F ‖x‖) {x:E|R≤‖x‖} := by
  classical
  have hS:MeasurableSet {x:E|R≤‖x‖} := measurableSet_le measurable_const continuous_norm.measurable
  rw [←integrable_indicator_iff hS]
  have he:(fun x:E=>({x:E|R≤‖x‖}).indicator (fun x=>F ‖x‖) x)=
      (fun x:E=>(Ici R).indicator F ‖x‖) := by
    funext x
    by_cases hx:R≤‖x‖ <;> simp [hx]
  change Integrable (fun x:E=>({x:E|R≤‖x‖}).indicator (fun x=>F ‖x‖) x)
  rw [he,entire_plane_radial_integrable_iff]
  have he':(fun r:ℝ=>r*(Ici R).indicator F r)=(Ici R).indicator (fun r=>r*F r) := by
    funext r
    by_cases hr:R≤r <;> simp [hr]
  have hsub:Ici R⊆Ioi (0:ℝ) := fun _ hr=>hR.trans_le hr
  rw [he',integrableOn_indicator_iff measurableSet_Ici,
    inter_eq_left.mpr hsub,integrableOn_Ici_iff_integrableOn_Ioi]
  exact hi

theorem plane_radial_exterior_integral (F:ℝ→ℝ) {R:ℝ} (hR:0<R) :
    (∫x:E in {x:E|R≤‖x‖},F ‖x‖)=2*Real.pi*(∫r in Ioi R,r*F r) := by
  classical
  have hS:MeasurableSet {x:E|R≤‖x‖} := measurableSet_le measurable_const continuous_norm.measurable
  rw [←integral_indicator hS]
  have he:(fun x:E=>({x:E|R≤‖x‖}).indicator (fun x=>F ‖x‖) x)=
      (fun x:E=>(Ici R).indicator F ‖x‖) := by
    funext x
    by_cases hx:R≤‖x‖ <;> simp [hx]
  rw [he,entire_plane_radial_integral]
  have he':(fun r:ℝ=>r*(Ici R).indicator F r)=(Ici R).indicator (fun r=>r*F r) := by
    funext r
    by_cases hr:R≤r <;> simp [hr]
  have hsub:Ici R⊆Ioi (0:ℝ) := fun _ hr=>hR.trans_le hr
  rw [he',setIntegral_indicator measurableSet_Ici,
    inter_eq_right.mpr hsub,integral_Ici_eq_integral_Ioi]

/-- A genuine radial density at any positive physical scale preserves its
whole-plane integral and integrability, with the actual planar Jacobian. -/
theorem scaled_radial_integrable {F:ℝ→ℝ} (hi:Integrable (fun x:E=>F ‖x‖))
    {δ:ℝ} (hδ:0<δ) (ξ:E) :
    Integrable (fun x:E=>(1/δ^2)*F (‖x-ξ‖/δ)) := by
  have hs:Integrable (fun x:E=>F ‖δ⁻¹•x‖) := hi.comp_smul (inv_ne_zero hδ.ne')
  have ht:=hs.comp_sub_right ξ
  have hn (x:E):‖δ⁻¹•(x-ξ)‖=‖x-ξ‖/δ := by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hδ]
    ring
  simpa only [hn] using ht.const_mul (1/δ^2)

theorem scaled_radial_integral (F:ℝ→ℝ) {δ:ℝ} (hδ:0<δ) (ξ:E) :
    (∫x:E,(1/δ^2)*F (‖x-ξ‖/δ))=∫y:E,F ‖y‖ := by
  rw [LinearInverse.plane_integral_affine_scale _ hδ ξ]
  have hn (y:E):‖ξ+δ•y-ξ‖/δ=‖y‖ := by
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
    field_simp
  simp_rw [hn]
  rw [integral_const_mul]
  field_simp

end RadialPower.ProjectedLinear
