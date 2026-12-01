import SignedGreenLogKernel
import SignedGreenInverseHolder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

namespace RadialPower.SignedGreen
open DifferentialGeometry.Analysis
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual gradient of the logarithmic kernel agrees with the inverse
kernel wherever the cutoff is locally one. No regularity of forcing is used. -/
theorem truncatedLogGradient_eq_inverse {χ : ℂ → ℝ} {z : ℂ}
    (hχ : χ =ᶠ[𝓝 z] (fun _ => 1)) :
    truncatedLogGradient χ z = -(2*Real.pi)⁻¹ • innerSL ℝ (star (z⁻¹)) := by
  have hd : fderiv ℝ χ z=0 := by
    rw [Filter.EventuallyEq.fderiv_eq hχ]
    simp
  have hz : χ z=1 := hχ.self_of_nhds
  have hv : (‖z‖^2)⁻¹ • z=star (z⁻¹) := by
    rw [Complex.inv_def]
    change (((‖z‖^2)⁻¹ : ℝ) : ℂ)*z =
      (starRingEnd ℂ) ((starRingEnd ℂ) z * ((Complex.normSq z)⁻¹ : ℝ))
    rw [map_mul,Complex.conj_conj,Complex.conj_ofReal,Complex.normSq_eq_norm_sq]
    exact mul_comm _ _
  change -(2*Real.pi)⁻¹ •
      (Real.log ‖z‖ • fderiv ℝ χ z+χ z • ((‖z‖^2)⁻¹ • innerSL ℝ z)) = _
  rw [hd,hz,smul_zero,one_smul,zero_add,← map_smul,hv]

theorem planarLogGradient_eq_inverse {χ : ℂ → ℝ} {x : E}
    (hχ : χ =ᶠ[𝓝 (planeComplex x)] (fun _ => 1)) :
    planarLogGradient χ x =
      -(2*Real.pi)⁻¹ • planeComplex.symm (star ((planeComplex x)⁻¹)) := by
  ext i
  change truncatedLogGradient χ (planeComplex x)
      (planeComplex (EuclideanSpace.single i 1)) =
    (-(2*Real.pi)⁻¹ • planeComplex.symm (star ((planeComplex x)⁻¹))) i
  rw [truncatedLogGradient_eq_inverse hχ]
  simp only [_root_.smul_apply,innerSL_apply_apply,PiLp.smul_apply,smul_eq_mul]
  congr 1
  have he := planeComplex.inner_map_map (planeComplex.symm (star ((planeComplex x)⁻¹)))
    (EuclideanSpace.single i 1)
  simpa only [LinearIsometryEquiv.apply_symm_apply,EuclideanSpace.inner_single_right,
    starRingEnd_apply,star_trivial,one_mul] using he

/-- Actual cutoff-log gradients satisfy a quantitative Holder bound whenever
both cutoffs are locally one and neither point is the singular origin. -/
theorem planarLogGradient_holder_of_locally_one {χ : ℂ → ℝ} {x y : E} {a : ℝ}
    (hx : x≠0) (hy : y≠0) (ha : 0<a) (ha1 : a<1)
    (hχx : χ =ᶠ[𝓝 (planeComplex x)] (fun _ => 1))
    (hχy : χ =ᶠ[𝓝 (planeComplex y)] (fun _ => 1)) :
    ‖planarLogGradient χ x-planarLogGradient χ y‖ ≤
      (2*Real.pi)⁻¹*2*‖x-y‖^a*(‖x‖^(-1-a)+‖y‖^(-1-a)) := by
  rw [planarLogGradient_eq_inverse hχx,planarLogGradient_eq_inverse hχy,
    ← smul_sub,← map_sub,norm_smul,planeComplex.symm.norm_map]
  have he : ‖star ((planeComplex x)⁻¹)-star ((planeComplex y)⁻¹)‖ =
      ‖(planeComplex x)⁻¹-(planeComplex y)⁻¹‖ := by rw [← star_sub,norm_star]
  rw [he]
  have hz : planeComplex x≠0 := by simpa using hx
  have hw : planeComplex y≠0 := by simpa using hy
  have hb := complex_inverse_holder hz hw ha ha1
  rw [← map_sub,planeComplex.norm_map,planeComplex.norm_map,planeComplex.norm_map] at hb
  have hc : ‖(-(2*Real.pi)⁻¹ : ℝ)‖=(2*Real.pi)⁻¹ := by
    rw [norm_neg,Real.norm_eq_abs,abs_of_pos (by positivity)]
  rw [hc]
  nlinarith [mul_le_mul_of_nonneg_left hb (by positivity : 0≤(2*Real.pi)⁻¹)]

end RadialPower.SignedGreen




