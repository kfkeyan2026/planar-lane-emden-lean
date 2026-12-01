import PaperIdentificationTruncatedPotential
import PaperIdentificationSourcePotential
import PaperIdentificationCoefficientDecay

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
namespace PlanarArxiv.Multicore
open PlanarArxiv.LogInverse RadialPower
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem truncatedMeanSlope_source_global {p R:ℝ} (hp:1<p) (b a:Plane→ℝ) :
    (fun z=>truncatedMeanSlope p R b a z*(a z-b z))=
      (ball (0:Plane) R).indicator (fun z=>powerSource p (a z)-powerSource p (b z)) := by
  funext z
  by_cases hz:z∈ball (0:Plane) R
  · rw [indicator_of_mem hz]
    exact truncatedMeanSlope_source_identity hp b a z hz
  · simp only [truncatedMeanSlope,indicator_of_notMem hz,zero_mul]

/-- The real core source difference has a power envelope, even where
either positive-part base crosses zero. The support is the actual smaller
core, and all potential integrability follows from this source bound. -/
theorem core_difference_source_regular {p R S m A B:ℝ}
    (hp:1<p) (hRS:R≤S) (hm:2 < m) (hA:0≤A) (hB:0≤B)
    (a b:Plane→ℝ) (ha:ContinuousOn a (closedBall 0 S)) (hb:Continuous b)
    (hpa:∀z∈ball (0:Plane) S,|powerSource p (a z)|≤A*(1+‖z‖)^(-m))
    (hpb:∀z,|powerSource p (b z)|≤B*(1+‖z‖)^(-m)) :
    let g:=fun z=>truncatedMeanSlope p R b a z*(a z-b z)
    AEStronglyMeasurable g volume ∧
      (∀z,|g z|≤(A+B)*(1+‖z‖)^(-m)) ∧
      Continuous (bridgePotential g) ∧
      HasFDerivAt (bridgePotential g) (innerSL ℝ (bridgeGradient g)) 0 ∧
      (∀y,Integrable (fun z=>Real.log (‖y-z‖/‖z‖)*g z)) := by
  let f:=fun z=>powerSource p (a z)-powerSource p (b z)
  have hp0:0<p:=by linarith
  have hfc:ContinuousOn f (ball (0:Plane) R) :=
    (((powerSource_continuous hp0).comp_continuousOn ha).sub
      ((powerSource_continuous hp0).comp hb).continuousOn).mono
        (ball_subset_closedBall.trans (closedBall_subset_closedBall hRS))
  have hfm:AEStronglyMeasurable ((ball (0:Plane) R).indicator f) volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_ball).mpr
      (hfc.aestronglyMeasurable measurableSet_ball)
  have hbound:∀z,|(ball (0:Plane) R).indicator f z|≤(A+B)*(1+‖z‖)^(-m) := by
    intro z
    by_cases hz:z∈ball (0:Plane) R
    · rw [indicator_of_mem hz]
      exact (abs_sub _ _).trans ((add_le_add (hpa z (ball_subset_ball hRS hz)) (hpb z)).trans_eq (by ring))
    · rw [indicator_of_notMem hz,abs_zero]
      positivity
  have hreg:=decaying_source_potential_regular hm (add_nonneg hA hB) hfm (Eventually.of_forall hbound)
  dsimp only
  have he:=truncatedMeanSlope_source_global (R:=R) hp b a
  refine ⟨?_,?_,?_⟩
  · rw [he]
    exact hfm
  · intro z
    rw [show truncatedMeanSlope p R b a z*(a z-b z)=
      (ball (0:Plane) R).indicator f z from congrFun he z]
    exact hbound z
  · refine ⟨?_,?_,?_⟩
    · rw [he]
      exact hreg.1
    · rw [he]
      exact hreg.2.1
    · intro y
      apply (hreg.2.2 y).congr
      exact Eventually.of_forall (fun z=>by
        dsimp only
        rw [show truncatedMeanSlope p R b a z*(a z-b z)=
          (ball (0:Plane) R).indicator f z from congrFun he z])

/-- This is the local true integral equation obtained by subtracting the
finite radial representation from the actual centered Green formula. -/
theorem core_difference_integral_identity {p R S:ℝ} (hp:1<p) (hRS:R≤S)
    (a b u v h:Plane→ℝ) (s:ℝ) (y:Plane)
    (hu:u y-s=bridgePotential ((ball (0:Plane) S).indicator (fun z=>powerSource p (a z))) y+h y)
    (hv:v y-s=bridgePotential (fun z=>powerSource p (b z)) y)
    (hfa:Integrable (fun z=>Real.log (‖y-z‖/‖z‖)*
      (ball (0:Plane) S).indicator (fun z=>powerSource p (a z)) z))
    (hfb:Integrable (fun z=>Real.log (‖y-z‖/‖z‖)*powerSource p (b z)))
    (hfc:Integrable (fun z=>Real.log (‖y-z‖/‖z‖)*
      (truncatedMeanSlope p R b a z*(a z-b z))))
    (hft:Integrable (fun z=>Real.log (‖y-z‖/‖z‖)*
      annularTailDifference R S (fun z=>powerSource p (a z)) (fun z=>powerSource p (b z)) z)) :
    u y-v y=bridgePotential (fun z=>truncatedMeanSlope p R b a z*(a z-b z)) y+h y+
      bridgePotential (annularTailDifference R S
        (fun z=>powerSource p (a z)) (fun z=>powerSource p (b z))) y := by
  have he:=truncatedMeanSlope_source_global (R:=R) hp b a
  have hc:Integrable (fun z=>Real.log (‖y-z‖/‖z‖)*
      (ball (0:Plane) R).indicator (fun z=>powerSource p (a z)-powerSource p (b z)) z) := by
    simpa only [←he] using hfc
  have hid:=core_annular_potential_identity hRS (fun z=>powerSource p (a z))
    (fun z=>powerSource p (b z)) y hfa hfb hc hft
  rw [←he] at hid
  linarith

end PlanarArxiv.Multicore
