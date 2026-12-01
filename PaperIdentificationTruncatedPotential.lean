import PaperIdentificationAnnularSource
import PaperIdentificationMeanSlope
import PaperIdentificationFarSource
import PaperMulticoreLogAffine

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
namespace PlanarArxiv.Multicore
open PlanarArxiv.LogInverse RadialPower
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem bridgePotential_indicator (S:Set Plane) (hS:MeasurableSet S)
    (f:Plane→ℝ) (y:Plane) :
    bridgePotential (S.indicator f) y =
      (1/(2*Real.pi))*(∫z in S,(Real.log ‖z‖-Real.log ‖y-z‖)*f z) := by
  unfold bridgePotential
  have he : (fun z=>Real.log (‖y-z‖/‖z‖)*S.indicator f z)=
      S.indicator (fun z=>Real.log (‖y-z‖/‖z‖)*f z) := by
    funext z
    by_cases hz:z∈S <;> simp [hz]
  rw [he,integral_indicator hS]
  have hi : (∫z in S,Real.log (‖y-z‖/‖z‖)*f z)=
      -(∫z in S,(Real.log ‖z‖-Real.log ‖y-z‖)*f z) := by
    rw [←integral_neg]
    apply integral_congr_ae
    filter_upwards [(volume.restrict S).ae_ne (0:Plane),(volume.restrict S).ae_ne y] with z hz0 hzy
    rw [Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hzy)))
      (norm_ne_zero_iff.mpr hz0)]
    ring
  rw [hi]
  ring

/-- Exact physical-to-normalized identity, including the two-dimensional
Jacobian and the normalization balance. No integrability premise is used
to replace the actual Green potential. -/
theorem normalized_truncated_power_potential {p q δ A B R:ℝ}
    (hp:0<p) (hδ:0<δ) (hA:0<A) (hB:0<B) (hbal:δ^2*q*B^p/A=1)
    (w:Plane→ℝ) (ξ y:Plane) (hw:∀x∈ball ξ R,0≤w x) :
    bridgePotential ((ball (0:Plane) (R/δ)).indicator
      (fun z=>powerSource p (p*(w (ξ+δ • z)/B-1)))) y =
      (q/A)*(∫z in ball ξ R,centeredPhysicalLogKernel ξ (ξ+δ • y) z*(w z)^p) := by
  rw [bridgePotential_indicator _ measurableSet_ball]
  have hi:=normalized_log_power_integral hp hδ hA hB hbal w ξ y hw
  rw [←hi]
  have he : (fun z=>centeredPhysicalLogKernel ξ (ξ+δ • y) z*(w z)^p)=
      (fun z=>(1/(2*Real.pi))*((Real.log ‖ξ-z‖-Real.log ‖ξ+δ • y-z‖)*(w z)^p)) := by
    funext z
    unfold centeredPhysicalLogKernel
    ring
  rw [he,integral_const_mul]
  ring

theorem core_annular_source_identity {R S:ℝ} (hRS:R≤S) (f g:Plane→ℝ) :
    (fun z=>(ball (0:Plane) S).indicator f z-g z)=
      (fun z=>(ball (0:Plane) R).indicator (fun z=>f z-g z) z+
        annularTailDifference R S f g z) := by
  funext z
  by_cases hR:z∈ball (0:Plane) R
  · have hS:=ball_subset_ball hRS hR
    simp [annularTailDifference,hR,hS]
  · by_cases hS:z∈ball (0:Plane) S <;> simp [annularTailDifference,hR,hS]

/-- The large actual core minus the entire radial source is exactly the
small-core difference plus the physical annulus and radial tail. -/
theorem core_annular_potential_identity {R S:ℝ} (hRS:R≤S) (f g:Plane→ℝ) (y:Plane)
    (hf:Integrable (fun z=>Real.log (‖y-z‖/‖z‖)*(ball (0:Plane) S).indicator f z))
    (hg:Integrable (fun z=>Real.log (‖y-z‖/‖z‖)*g z))
    (hc:Integrable (fun z=>Real.log (‖y-z‖/‖z‖)*
      (ball (0:Plane) R).indicator (fun z=>f z-g z) z))
    (ht:Integrable (fun z=>Real.log (‖y-z‖/‖z‖)*annularTailDifference R S f g z)) :
    bridgePotential ((ball (0:Plane) S).indicator f) y-bridgePotential g y=
      bridgePotential ((ball (0:Plane) R).indicator (fun z=>f z-g z)) y+
        bridgePotential (annularTailDifference R S f g) y := by
  have he (z:Plane) := congrFun (core_annular_source_identity hRS f g) z
  have hk : (fun z=>Real.log (‖y-z‖/‖z‖)*(ball (0:Plane) S).indicator f z-
      Real.log (‖y-z‖/‖z‖)*g z)=
    (fun z=>Real.log (‖y-z‖/‖z‖)*(ball (0:Plane) R).indicator (fun z=>f z-g z) z+
      Real.log (‖y-z‖/‖z‖)*annularTailDifference R S f g z) := by
    funext z
    nlinarith only [congrArg (fun t=>Real.log (‖y-z‖/‖z‖)*t) (he z)]
  have hi:=congrArg (fun F:Plane→ℝ=>∫z,F z) hk
  rw [integral_sub hf hg,integral_add hc ht] at hi
  unfold bridgePotential
  nlinarith only [congrArg (fun t=>(-(1/(2*Real.pi)))*t) hi]

end PlanarArxiv.Multicore
