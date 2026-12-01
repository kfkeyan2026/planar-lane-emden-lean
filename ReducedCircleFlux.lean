import ReducedCrossStressAlgebra
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace
namespace RadialPower.ReducedEquations
open ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)

def circleNormal (θ : ℝ) : E := coordinatesToPlane (Real.cos θ,Real.sin θ)

theorem circleNormal_continuous : Continuous circleNormal :=
  coordinatesToPlane.continuous.comp (Real.continuous_cos.prodMk Real.continuous_sin)

theorem circleNormal_norm (θ : ℝ) : ‖circleNormal θ‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1)).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_two]
  change (Real.cos θ)^2+(Real.sin θ)^2=(1:ℝ)^2
  simpa only [one_pow] using Real.cos_sq_add_sin_sq θ

theorem integral_circleNormal : (∫ θ in -Real.pi..Real.pi,circleNormal θ)=(0:E) := by
  have hp : IntervalIntegrable (fun θ : ℝ => (Real.cos θ,Real.sin θ)) volume (-Real.pi) Real.pi :=
    (Real.continuous_cos.prodMk Real.continuous_sin).intervalIntegrable _ _
  change (∫ θ in -Real.pi..Real.pi,coordinatesToPlane.toContinuousLinearMap (Real.cos θ,Real.sin θ))=0
  rw [coordinatesToPlane.toContinuousLinearMap.intervalIntegral_comp_comm hp]
  have hz : (∫ θ in -Real.pi..Real.pi,(Real.cos θ,Real.sin θ))=((0,0):ℝ×ℝ) := by
    apply Prod.ext
    · change ContinuousLinearMap.fst ℝ ℝ ℝ (∫ θ in -Real.pi..Real.pi,(Real.cos θ,Real.sin θ))=0
      rw [← (ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm hp]
      change (∫ θ in -Real.pi..Real.pi,Real.cos θ)=0
      simp only [integral_cos,Real.sin_pi,Real.sin_neg,neg_zero,sub_self]
    · change ContinuousLinearMap.snd ℝ ℝ ℝ (∫ θ in -Real.pi..Real.pi,(Real.cos θ,Real.sin θ))=0
      rw [← (ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm hp]
      change (∫ θ in -Real.pi..Real.pi,Real.sin θ)=0
      simp only [integral_sin,Real.cos_neg,sub_self]
  rw [hz]
  exact map_zero coordinatesToPlane.toContinuousLinearMap

def circleStressFlux (ξ : E) (R : ℝ) (A B : E→E) : E :=
  R • ∫ θ in -Real.pi..Real.pi,
    crossStress (A (ξ+R • circleNormal θ)) (B (ξ+R • circleNormal θ)) (circleNormal θ)

theorem crossStress_continuous {A B N : ℝ→E}
    (hA : Continuous A) (hB : Continuous B) (hN : Continuous N) :
    Continuous (fun θ => crossStress (A θ) (B θ) (N θ)) := by
  unfold crossStress
  exact (((hB.inner (𝕜:=ℝ) hN).smul hA).add ((hA.inner (𝕜:=ℝ) hN).smul hB)).sub
    ((hA.inner (𝕜:=ℝ) hB).smul hN)

/-- The exact circle integral has no singular quadratic contribution.
Only the two regular averages and the regular stress remain. -/
theorem circle_radial_stress_integral (a b : ℝ) {U V : ℝ→E}
    (hU : Continuous U) (hV : Continuous V) :
    (∫ θ in -Real.pi..Real.pi,
      crossStress (a • circleNormal θ+U θ) (b • circleNormal θ+V θ) (circleNormal θ)) =
      a • (∫ θ in -Real.pi..Real.pi,V θ)+b • (∫ θ in -Real.pi..Real.pi,U θ)+
        ∫ θ in -Real.pi..Real.pi,crossStress (U θ) (V θ) (circleNormal θ) := by
  have hs : IntervalIntegrable (fun θ=>crossStress (U θ) (V θ) (circleNormal θ)) volume (-Real.pi) Real.pi :=
    (crossStress_continuous hU hV circleNormal_continuous).intervalIntegrable _ _
  have he : (fun θ => crossStress (a • circleNormal θ+U θ)
      (b • circleNormal θ+V θ) (circleNormal θ)) =
      fun θ => (a*b) • circleNormal θ+a • V θ+b • U θ+
        crossStress (U θ) (V θ) (circleNormal θ) := by
    funext θ
    exact crossStress_radial_decomposition a b _ _ _ (circleNormal_norm θ)
  rw [he]
  have hN : IntervalIntegrable (fun θ => (a*b) • circleNormal θ) volume (-Real.pi) Real.pi :=
    (circleNormal_continuous.const_smul (a*b)).intervalIntegrable _ _
  have hAV : IntervalIntegrable (fun θ => a • V θ) volume (-Real.pi) Real.pi :=
    (hV.const_smul a).intervalIntegrable _ _
  have hBU : IntervalIntegrable (fun θ => b • U θ) volume (-Real.pi) Real.pi :=
    (hU.const_smul b).intervalIntegrable _ _
  rw [intervalIntegral.integral_add
    ((hN.add hAV).add hBU) hs]
  rw [intervalIntegral.integral_add
    (hN.add hAV) hBU]
  rw [intervalIntegral.integral_add
    hN hAV]
  simp only [intervalIntegral.integral_smul,integral_circleNormal,smul_zero,zero_add]

end RadialPower.ReducedEquations
