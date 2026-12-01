import RadialLaplacian
import RadialShootingParameterDerivative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter Asymptotics
open scoped Topology
noncomputable section

namespace RadialShooting

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A zero central radial derivative gives the true Frechet derivative
of the norm-composed function, even though norm itself is not differentiable there. -/
theorem radial_hasFDerivAt_zero {w : ℝ → ℝ} (h : HasDerivAt w 0 0) :
    HasFDerivAt (fun x : E => w ‖x‖) (0 : E →L[ℝ] ℝ) 0 := by
  apply HasFDerivAt.of_isLittleO
  have hh := h.hasFDerivAt.isLittleO.comp_tendsto
    (show Tendsto (fun x : E => ‖x‖) (𝓝 0) (𝓝 (0:ℝ)) by simpa using continuous_norm.tendsto (0:E))
  have hz : (fun x : E => w ‖x‖-w 0) =o[𝓝 0] (fun x : E => ‖x‖) := by
    simpa only [Function.comp_def,ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul,mul_zero,sub_zero,norm_zero,zero_apply] using hh
  simpa only [norm_zero,sub_zero,zero_apply] using hz.of_norm_right

def radialDerivative (dw : ℝ → ℝ) (x : E) : E →L[ℝ] ℝ :=
  (dw ‖x‖ / ‖x‖) • innerSL ℝ x

theorem radialDerivative_norm_le (dw : ℝ → ℝ) (x : E) :
    ‖radialDerivative dw x‖ ≤ |dw ‖x‖| := by
  by_cases hx : x=0
  · simp [hx,radialDerivative]
  rw [radialDerivative,norm_smul,Real.norm_eq_abs,abs_div,
    abs_of_nonneg (norm_nonneg x),innerSL_apply_norm]
  rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)]

theorem radialDerivative_continuous {dw : ℝ → ℝ}
    (hc : ContinuousOn dw (Ici 0)) (h0 : dw 0=0) : Continuous (radialDerivative (E:=E) dw) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x=0
  · subst x
    have hh : Tendsto (fun x : E => dw ‖x‖) (𝓝 0) (𝓝 (0:ℝ)) := by
      rw [←h0]
      apply (hc 0 (by simp)).tendsto.comp
      exact tendsto_nhdsWithin_iff.mpr ⟨by simpa using continuous_norm.tendsto (0:E),
        Eventually.of_forall (fun x => norm_nonneg x)⟩
    have habs := hh.abs
    simp only [abs_zero] at habs
    have hn : Tendsto (fun x : E => ‖radialDerivative dw x‖) (𝓝 0) (𝓝 0) :=
      squeeze_zero (fun x => norm_nonneg _) (radialDerivative_norm_le dw) habs
    have hz : radialDerivative (E:=E) dw 0=0 := by simp [radialDerivative]
    rw [ContinuousAt,hz]
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hn
  · have hn := norm_ne_zero_iff.mpr hx
    have hdc : ContinuousAt (fun y : E => dw ‖y‖) x :=
      (hc.continuousAt (Ici_mem_nhds (norm_pos_iff.mpr hx))).comp continuous_norm.continuousAt
    exact (hdc.div continuous_norm.continuousAt hn).smul ((innerSL ℝ).continuous.continuousAt)

theorem radial_hasFDerivAt {w dw : ℝ → ℝ}
    (hd : ∀ r ≥ 0, HasDerivAt w (dw r) r) (h0 : dw 0=0) (x : E) :
    HasFDerivAt (fun y : E => w ‖y‖) (radialDerivative dw x) x := by
  by_cases hx : x=0
  · subst x
    have hh := hd 0 le_rfl
    rw [h0] at hh
    simpa [radialDerivative] using (radial_hasFDerivAt_zero (E:=E) hh)
  · have hn := (contDiffAt_norm ℝ hx : ContDiffAt ℝ 1 (fun x : E => ‖x‖) x).differentiableAt (by norm_num)
    have hh := (hd ‖x‖ (norm_nonneg x)).hasFDerivAt.comp x hn.hasFDerivAt
    convert! hh using 1
    ext v
    simp only [radialDerivative,smul_apply,smul_eq_mul,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,
      innerSL_apply_apply,RadialLaplacian.fderiv_norm_apply hx]
    ring

theorem radial_contDiff_one {w dw : ℝ → ℝ}
    (hc : ContinuousOn dw (Ici 0)) (hd : ∀ r ≥ 0, HasDerivAt w (dw r) r) (h0 : dw 0=0) :
    ContDiff ℝ 1 (fun x : E => w ‖x‖) := by
  exact contDiff_one_iff_hasFDerivAt.mpr
    ⟨radialDerivative dw,radialDerivative_continuous hc h0,radial_hasFDerivAt hd h0⟩

end RadialShooting

#print axioms RadialShooting.radial_hasFDerivAt_zero
#print axioms RadialShooting.radialDerivative_continuous
#print axioms RadialShooting.radial_contDiff_one
