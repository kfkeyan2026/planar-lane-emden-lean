import ReducedCircleJetAddition
import ReducedMovingGradientC1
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

def physicalFullField {X : Type*}
    (u v : X → Plane → ℝ) : X × Plane → ForceCircleJet :=
  fun z =>
    ((u z.1 z.2, v z.1 z.2),
      (DeGiorgi.smoothGradField (u z.1) z.2,
        DeGiorgi.smoothGradField (v z.1) z.2))

theorem physical_joint_implies_spatial_germ {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (u v : X → Plane → ℝ)
    (z0 : X × Plane)
    (h : ContDiffAt ℝ 1 (physicalFullField u v) z0) :
    ∀ᶠ z in 𝓝 z0,
      DifferentiableAt ℝ (u z.1) z.2 ∧
        DifferentiableAt ℝ (v z.1) z.2 := by
  filter_upwards [h.eventually (by norm_num)] with z hz
  have hu : ContDiffAt ℝ 1
      (fun w : X × Plane => u w.1 w.2) z := by
    simpa only [physicalFullField] using hz.fst.fst
  have hv : ContDiffAt ℝ 1
      (fun w : X × Plane => v w.1 w.2) z := by
    simpa only [physicalFullField] using hz.fst.snd
  have hins : ContDiffAt ℝ 1
      (fun x : Plane => (z.1, x)) z.2 :=
    contDiffAt_const.prodMk contDiffAt_id
  have huSpatial : ContDiffAt ℝ 1 (u z.1) z.2 := by
    simpa only [Function.comp_def] using
      (ContDiffAt.comp
        (f := fun x : Plane => (z.1, x))
        (g := fun w : X × Plane => u w.1 w.2)
        z.2 hu hins)
  have hvSpatial : ContDiffAt ℝ 1 (v z.1) z.2 := by
    simpa only [Function.comp_def] using
      (ContDiffAt.comp
        (f := fun x : Plane => (z.1, x))
        (g := fun w : X × Plane => v w.1 w.2)
        z.2 hv hins)
  exact ⟨huSpatial.differentiableAt (by norm_num),
    hvSpatial.differentiableAt (by norm_num)⟩

theorem actualForceCircleJet_sum_of_physical_joint {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (ξ : X → Plane) (R : ℝ)
    (u1 v1 u2 v2 : X → Plane → ℝ)
    (t0 : X) (θ : ℝ)
    (hξ : ContDiffAt ℝ 1 ξ t0)
    (h1 : ContDiffAt ℝ 1 (physicalFullField u1 v1)
      (t0, ξ t0 + R • circleNormal θ))
    (h2 : ContDiffAt ℝ 1 (physicalFullField u2 v2)
      (t0, ξ t0 + R • circleNormal θ)) :
    let F1 : X × ℝ → ForceCircleJet :=
      fun z => actualForceCircleJet ξ R u1 v1 z.1 z.2
    let F2 : X × ℝ → ForceCircleJet :=
      fun z => actualForceCircleJet ξ R u2 v2 z.1 z.2
    let F : X × ℝ → ForceCircleJet :=
      fun z => actualForceCircleJet ξ R
        (fun t x => u1 t x + u2 t x)
        (fun t x => v1 t x + v2 t x) z.1 z.2
    ContDiffAt ℝ 1 F (t0, θ) ∧
      HasFDerivAt (fun t => F (t, θ))
        (RadialPower.ReducedC1.movingParameterDerivative F1 (t0, θ) +
          RadialPower.ReducedC1.movingParameterDerivative F2 (t0, θ))
        t0 := by
  dsimp only
  let F1 : X × ℝ → ForceCircleJet :=
    fun z => actualForceCircleJet ξ R u1 v1 z.1 z.2
  let F2 : X × ℝ → ForceCircleJet :=
    fun z => actualForceCircleJet ξ R u2 v2 z.1 z.2
  let F : X × ℝ → ForceCircleJet :=
    fun z => actualForceCircleJet ξ R
      (fun t x => u1 t x + u2 t x)
      (fun t x => v1 t x + v2 t x) z.1 z.2
  let J : X × ℝ → X × Plane :=
    fun z => (z.1, ξ z.1 + R • circleNormal z.2)
  change ContDiffAt ℝ 1 F (t0, θ) ∧
    HasFDerivAt (fun t => F (t, θ))
      (RadialPower.ReducedC1.movingParameterDerivative F1 (t0, θ) +
        RadialPower.ReducedC1.movingParameterDerivative F2 (t0, θ)) t0
  have hJ : ContDiffAt ℝ 1 J (t0, θ) := by
    exact contDiffAt_fst.prodMk
      ((hξ.comp (t0, θ) contDiffAt_fst).add
        ((circleNormal_contDiff.contDiffAt.comp
          (t0, θ) contDiffAt_snd).const_smul R))
  have hF1 : ContDiffAt ℝ 1 F1 (t0, θ) := by
    simpa only [Function.comp_def, F1, J, physicalFullField,
      actualForceCircleJet] using
      (ContDiffAt.comp
        (f := J) (g := physicalFullField u1 v1)
        (t0, θ) h1 hJ)
  have hF2 : ContDiffAt ℝ 1 F2 (t0, θ) := by
    simpa only [Function.comp_def, F2, J, physicalFullField,
      actualForceCircleJet] using
      (ContDiffAt.comp
        (f := J) (g := physicalFullField u2 v2)
        (t0, θ) h2 hJ)
  have hg1 := physical_joint_implies_spatial_germ u1 v1
    (t0, ξ t0 + R • circleNormal θ) h1
  have hg2 := physical_joint_implies_spatial_germ u2 v2
    (t0, ξ t0 + R • circleNormal θ) h2
  have hspace : ∀ᶠ z : X × ℝ in 𝓝 (t0, θ),
      DifferentiableAt ℝ (u1 z.1)
        (ξ z.1 + R • circleNormal z.2) ∧
      DifferentiableAt ℝ (v1 z.1)
        (ξ z.1 + R • circleNormal z.2) ∧
      DifferentiableAt ℝ (u2 z.1)
        (ξ z.1 + R • circleNormal z.2) ∧
      DifferentiableAt ℝ (v2 z.1)
        (ξ z.1 + R • circleNormal z.2) := by
    filter_upwards
      [hJ.continuousAt.tendsto.eventually hg1,
        hJ.continuousAt.tendsto.eventually hg2] with z hz1 hz2
    exact ⟨hz1.1, hz1.2, hz2.1, hz2.2⟩
  have hline : HasFDerivAt (fun t : X => (t, θ))
      (ContinuousLinearMap.inl ℝ X ℝ) t0 := by
    simpa only [ContinuousLinearMap.inl_apply, Prod.mk_add_mk,
      add_zero, zero_add] using
      ((ContinuousLinearMap.inl ℝ X ℝ).hasFDerivAt
        (x := t0)).add_const ((0 : X), θ)
  have hD1 : HasFDerivAt (fun t => F1 (t, θ))
      (RadialPower.ReducedC1.movingParameterDerivative F1 (t0, θ))
      t0 := by
    have hd : DifferentiableAt ℝ F1 (t0, θ) :=
      hF1.differentiableAt (by norm_num)
    exact hd.hasFDerivAt.comp t0 hline
  have hD2 : HasFDerivAt (fun t => F2 (t, θ))
      (RadialPower.ReducedC1.movingParameterDerivative F2 (t0, θ))
      t0 := by
    have hd : DifferentiableAt ℝ F2 (t0, θ) :=
      hF2.differentiableAt (by norm_num)
    exact hd.hasFDerivAt.comp t0 hline
  have hspaceLine : ∀ᶠ t in 𝓝 t0,
      DifferentiableAt ℝ (u1 t) (ξ t + R • circleNormal θ) ∧
      DifferentiableAt ℝ (v1 t) (ξ t + R • circleNormal θ) ∧
      DifferentiableAt ℝ (u2 t) (ξ t + R • circleNormal θ) ∧
      DifferentiableAt ℝ (v2 t) (ξ t + R • circleNormal θ) :=
    hline.continuousAt.tendsto.eventually hspace
  exact ⟨actualForceCircleJet_add_contDiffAt
      ξ R u1 v1 u2 v2 t0 θ hF1 hF2 hspace,
    actualForceCircleJet_add_hasFDerivAt
      ξ R u1 v1 u2 v2 t0 θ
      (RadialPower.ReducedC1.movingParameterDerivative F1 (t0, θ))
      (RadialPower.ReducedC1.movingParameterDerivative F2 (t0, θ))
      hD1 hD2 hspaceLine⟩

end RadialPower.ReducedEquations
