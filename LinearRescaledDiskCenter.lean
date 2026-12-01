import LinearPhysicalDiskCenter

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RadialPower.ProjectedLinear
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The singular scaling logarithm is split only off the center, a genuine
null set. Thus the source log moment is truly integrable and the coefficient
of its signed mass is exactly log R + L. -/
theorem physical_disk_center_rescaled_formula {Ω : Set Plane} (hΩ : IsOpen Ω)
    {u f : Plane→ℝ} (hu : ContDiffOn ℝ 2 u Ω) {ξ : Plane} {R : ℝ} (hR : 0<R)
    (hD : Metric.closedBall ξ R⊆Ω)
    (hpde : ∀x∈Metric.closedBall ξ R,-Laplacian.laplacian u x=f x) (L : ℝ) :
    IntegrableOn f (Metric.ball ξ R) ∧
    IntegrableOn (fun x=>Real.log (‖x-ξ‖/Real.exp (-L))*f x) (Metric.ball ξ R) ∧
    (2*Real.pi)*u ξ=(∫θ in -Real.pi..Real.pi,u (physicalCircle ξ R θ))+
      (Real.log R+L)*(∫x in Metric.ball ξ R,f x)-
      (∫x in Metric.ball ξ R,Real.log (‖x-ξ‖/Real.exp (-L))*f x) := by
  obtain ⟨hFI,hLI,hFormula⟩ := physical_disk_center_green_formula hΩ hu hR hD hpde
  have hne : ∀ᵐ x ∂volume.restrict (Metric.ball ξ R),x≠ξ := by
    apply ae_restrict_of_ae
    simp [ae_iff]
  have he : (fun x=>Real.log ‖x-ξ‖*f x-Real.log (Real.exp (-L))*f x)=ᵐ[volume.restrict (Metric.ball ξ R)]
      (fun x=>Real.log (‖x-ξ‖/Real.exp (-L))*f x) := by
    filter_upwards [hne] with x hx
    rw [Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)) (Real.exp_ne_zero _)]
    ring
  have hJI := (hLI.sub (hFI.const_mul (Real.log (Real.exp (-L))))).congr he
  refine ⟨hFI,hJI,?_⟩
  have hInt : (∫x in Metric.ball ξ R,Real.log (‖x-ξ‖/Real.exp (-L))*f x)=
      (∫x in Metric.ball ξ R,Real.log ‖x-ξ‖*f x)+L*(∫x in Metric.ball ξ R,f x) := by
    rw [←integral_congr_ae he,
      integral_sub (f:=fun x=>Real.log ‖x-ξ‖*f x) (g:=fun x=>Real.log (Real.exp (-L))*f x)
        hLI (hFI.const_mul _),integral_const_mul,Real.log_exp]
    ring
  rw [hInt]
  linarith

/-- A true uniformly vanishing physical circle trace has vanishing circle
integral. No dependence on the moving center remains in the constant. -/
theorem physical_circle_trace_tendsto_zero {u : ℕ→Plane→ℝ} {ξ : ℕ→Plane} {R : ℝ}
    {b : ℕ→ℝ} (hb : Tendsto b atTop (𝓝 0))
    (htrace : ∀n θ,|u n (physicalCircle (ξ n) R θ)|≤b n) :
    Tendsto (fun n=>∫θ in -Real.pi..Real.pi,u n (physicalCircle (ξ n) R θ)) atTop (𝓝 0) := by
  have hbound (n : ℕ) : ‖∫θ in -Real.pi..Real.pi,u n (physicalCircle (ξ n) R θ)‖≤b n*(2*Real.pi) := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:= -Real.pi) (b:=Real.pi) (C:=b n)
      (f:=fun θ=>u n (physicalCircle (ξ n) R θ))
      (fun θ _=>by simpa only [Real.norm_eq_abs] using htrace n θ)
    have he : |Real.pi-(-Real.pi)|=2*Real.pi := by
      rw [abs_of_nonneg (by linarith [Real.pi_pos])]
      ring
    simpa only [he] using hh
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun _=>norm_nonneg _) hbound (by simpa using hb.mul_const (2*Real.pi))

end RadialPower.ProjectedLinear
