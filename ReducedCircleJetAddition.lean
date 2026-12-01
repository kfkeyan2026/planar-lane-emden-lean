import ReducedC1ForceConfiguration
import ReducedGradientNorm
import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace RadialPower.ReducedEquations

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem smoothGradField_add_of_differentiableAt
    (f g : Plane → ℝ) (x : Plane)
    (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    DeGiorgi.smoothGradField (fun y => f y + g y) x =
      DeGiorgi.smoothGradField f x + DeGiorgi.smoothGradField g x := by
  simp only [smoothGradField_eq_gradient, gradient,
    fderiv_fun_add hf hg, map_add]

theorem actualForceCircleJet_add {X : Type*}
    (ξ : X → Plane) (R : ℝ)
    (u1 v1 u2 v2 : X → Plane → ℝ)
    (t : X) (θ : ℝ)
    (hu1 : DifferentiableAt ℝ (u1 t) (ξ t + R • circleNormal θ))
    (hv1 : DifferentiableAt ℝ (v1 t) (ξ t + R • circleNormal θ))
    (hu2 : DifferentiableAt ℝ (u2 t) (ξ t + R • circleNormal θ))
    (hv2 : DifferentiableAt ℝ (v2 t) (ξ t + R • circleNormal θ)) :
    actualForceCircleJet ξ R
        (fun s x => u1 s x + u2 s x)
        (fun s x => v1 s x + v2 s x) t θ =
      actualForceCircleJet ξ R u1 v1 t θ +
        actualForceCircleJet ξ R u2 v2 t θ := by
  have hu :=
    smoothGradField_add_of_differentiableAt
      (u1 t) (u2 t) (ξ t + R • circleNormal θ) hu1 hu2
  have hv :=
    smoothGradField_add_of_differentiableAt
      (v1 t) (v2 t) (ξ t + R • circleNormal θ) hv1 hv2
  simp [actualForceCircleJet, hu, hv]

theorem actualForceCircleJet_add_hasFDerivAt {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (ξ : X → Plane) (R : ℝ)
    (u1 v1 u2 v2 : X → Plane → ℝ)
    (t0 : X) (θ : ℝ)
    (D1 D2 : X →L[ℝ] ForceCircleJet)
    (h1 : HasFDerivAt
      (fun t => actualForceCircleJet ξ R u1 v1 t θ) D1 t0)
    (h2 : HasFDerivAt
      (fun t => actualForceCircleJet ξ R u2 v2 t θ) D2 t0)
    (hspace : ∀ᶠ t in 𝓝 t0,
      DifferentiableAt ℝ (u1 t) (ξ t + R • circleNormal θ) ∧
      DifferentiableAt ℝ (v1 t) (ξ t + R • circleNormal θ) ∧
      DifferentiableAt ℝ (u2 t) (ξ t + R • circleNormal θ) ∧
      DifferentiableAt ℝ (v2 t) (ξ t + R • circleNormal θ)) :
    HasFDerivAt
      (fun t => actualForceCircleJet ξ R
        (fun s x => u1 s x + u2 s x)
        (fun s x => v1 s x + v2 s x) t θ)
      (D1 + D2) t0 := by
  have heq :
      (fun t => actualForceCircleJet ξ R
        (fun s x => u1 s x + u2 s x)
        (fun s x => v1 s x + v2 s x) t θ) =ᶠ[𝓝 t0]
      (fun t => actualForceCircleJet ξ R u1 v1 t θ +
        actualForceCircleJet ξ R u2 v2 t θ) := by
    filter_upwards [hspace] with t ht
    exact actualForceCircleJet_add ξ R u1 v1 u2 v2 t θ
      ht.1 ht.2.1 ht.2.2.1 ht.2.2.2
  exact (h1.add h2).congr_of_eventuallyEq heq

theorem actualForceCircleJet_add_contDiffAt {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (ξ : X → Plane) (R : ℝ)
    (u1 v1 u2 v2 : X → Plane → ℝ)
    (t0 : X) (θ : ℝ)
    (h1 : ContDiffAt ℝ 1
      (fun z : X × ℝ => actualForceCircleJet ξ R u1 v1 z.1 z.2)
      (t0, θ))
    (h2 : ContDiffAt ℝ 1
      (fun z : X × ℝ => actualForceCircleJet ξ R u2 v2 z.1 z.2)
      (t0, θ))
    (hspace : ∀ᶠ z : X × ℝ in 𝓝 (t0, θ),
      DifferentiableAt ℝ (u1 z.1) (ξ z.1 + R • circleNormal z.2) ∧
      DifferentiableAt ℝ (v1 z.1) (ξ z.1 + R • circleNormal z.2) ∧
      DifferentiableAt ℝ (u2 z.1) (ξ z.1 + R • circleNormal z.2) ∧
      DifferentiableAt ℝ (v2 z.1) (ξ z.1 + R • circleNormal z.2)) :
    ContDiffAt ℝ 1
      (fun z : X × ℝ => actualForceCircleJet ξ R
        (fun t x => u1 t x + u2 t x)
        (fun t x => v1 t x + v2 t x) z.1 z.2)
      (t0, θ) := by
  have heq :
      (fun z : X × ℝ => actualForceCircleJet ξ R
        (fun t x => u1 t x + u2 t x)
        (fun t x => v1 t x + v2 t x) z.1 z.2) =ᶠ[𝓝 (t0, θ)]
      (fun z : X × ℝ =>
        actualForceCircleJet ξ R u1 v1 z.1 z.2 +
          actualForceCircleJet ξ R u2 v2 z.1 z.2) := by
    filter_upwards [hspace] with z hz
    exact actualForceCircleJet_add ξ R u1 v1 u2 v2 z.1 z.2
      hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
  exact (h1.add h2).congr_of_eventuallyEq heq

end RadialPower.ReducedEquations
