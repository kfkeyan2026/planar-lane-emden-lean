import ReducedActualForceMultiplier
import LinearTestingWeightSmooth

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff BigOperators
namespace RadialPower.ReducedEquations
open ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem disk_coordinate_integral_zero {F : E → ℝ} {ξ : E} {R : ℝ} (hR : 0 < R)
    (hF : ∀ x∈closedBall ξ R,ContDiffAt ℝ 1 F x)
    (hz : ∀ θ,F (physicalCircle ξ R θ)=0) (i : Fin 2) :
    (∫ x in closedBall ξ R,coordinatePartial F i x)=0 := by
  have hd0 (x : E) : fderiv ℝ (fun _ : E => (0:ℝ)) x=0 :=
    (hasFDerivAt_const (0:ℝ) x).fderiv
  fin_cases i
  · change (∫ x in closedBall ξ R,coordinatePartial F 0 x)=0
    have hd := physical_disk_divergence (F := F) (G := fun _ => 0) hR hF
      (fun _ _ => contDiffAt_const)
    simpa only [coordinatePartial,hd0,_root_.zero_apply,
      add_zero,hz,zero_mul,mul_zero,zero_add,intervalIntegral.integral_zero] using hd
  · change (∫ x in closedBall ξ R,coordinatePartial F 1 x)=0
    have hd := physical_disk_divergence (F := fun _ => 0) (G := F) hR
      (fun _ _ => contDiffAt_const) hF
    simpa only [coordinatePartial,hd0,_root_.zero_apply,
      zero_add,hz,zero_mul,mul_zero,add_zero,intervalIntegral.integral_zero] using hd

theorem coordinatePartial_mul {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 2) :
    coordinatePartial (fun y => f y*g y) i x=
      coordinatePartial f i x*g x+f x*coordinatePartial g i x := by
  unfold coordinatePartial
  erw [(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  ring

theorem coordinatePartial_continuousOn {f : E → ℝ} {A : Set E}
    (hf : ∀ x∈A,ContDiffAt ℝ 1 f x) (i : Fin 2) :
    ContinuousOn (coordinatePartial f i) A := by
  intro x hx
  exact (((hf x hx).continuousAt_fderiv (by norm_num)).clm_apply
    continuousAt_const).continuousWithinAt

/-- Real disk integration by parts; the boundary term vanishes because
the actual weight is zero on the circle. -/
theorem disk_weight_integration_by_parts {Q w : E → ℝ} {ξ : E} {R : ℝ}
    (hR : 0 < R) (hQ : ∀ x∈closedBall ξ R,ContDiffAt ℝ 1 Q x)
    (hw : ∀ x∈closedBall ξ R,ContDiffAt ℝ 1 w x)
    (hz : ∀ θ,Q (physicalCircle ξ R θ)=0) (i : Fin 2) :
    (∫ x in closedBall ξ R,Q x*coordinatePartial w i x)=
      -(∫ x in closedBall ξ R,coordinatePartial Q i x*w x) := by
  have hQc : ContinuousOn Q (closedBall ξ R) := fun x hx => (hQ x hx).continuousAt.continuousWithinAt
  have hwc : ContinuousOn w (closedBall ξ R) := fun x hx => (hw x hx).continuousAt.continuousWithinAt
  have h1 : IntegrableOn (fun x => coordinatePartial Q i x*w x) (closedBall ξ R) :=
    ((coordinatePartial_continuousOn hQ i).mul hwc).integrableOn_compact (isCompact_closedBall _ _)
  have h2 : IntegrableOn (fun x => Q x*coordinatePartial w i x) (closedBall ξ R) :=
    (hQc.mul (coordinatePartial_continuousOn hw i)).integrableOn_compact (isCompact_closedBall _ _)
  have hzprod := disk_coordinate_integral_zero hR (fun x hx => (hQ x hx).mul (hw x hx))
    (fun θ => by rw [hz θ,zero_mul]) i
  have he : (∫ x in closedBall ξ R,coordinatePartial (fun y => Q y*w y) i x)=
      (∫ x in closedBall ξ R,coordinatePartial Q i x*w x)+
        ∫ x in closedBall ξ R,Q x*coordinatePartial w i x := by
    rw [← integral_add h1 h2]
    apply setIntegral_congr_fun measurableSet_closedBall
    intro x hx
    exact coordinatePartial_mul ((hQ x hx).differentiableAt (by norm_num))
      ((hw x hx).differentiableAt (by norm_num)) i
  linarith

theorem disk_weight_derivative_bound {Q w : E → ℝ} {ξ : E} {R M : ℝ}
    (hR : 0 < R) (hQ : ∀ x∈closedBall ξ R,ContDiffAt ℝ 1 Q x)
    (hw : ∀ x∈closedBall ξ R,ContDiffAt ℝ 1 w x)
    (hz : ∀ θ,Q (physicalCircle ξ R θ)=0)
    (hwM : ∀ x∈closedBall ξ R,|w x| ≤ M) (i : Fin 2) :
    |∫ x in closedBall ξ R,Q x*coordinatePartial w i x| ≤
      M*(∫ x in closedBall ξ R,|coordinatePartial Q i x|) := by
  have hwc : ContinuousOn w (closedBall ξ R) := fun x hx => (hw x hx).continuousAt.continuousWithinAt
  have hd : IntegrableOn (coordinatePartial Q i) (closedBall ξ R) :=
    (coordinatePartial_continuousOn hQ i).integrableOn_compact (isCompact_closedBall _ _)
  have hi : IntegrableOn (fun x => coordinatePartial Q i x*w x) (closedBall ξ R) :=
    ((coordinatePartial_continuousOn hQ i).mul hwc).integrableOn_compact (isCompact_closedBall _ _)
  rw [disk_weight_integration_by_parts hR hQ hw hz i,abs_neg]
  calc
    _ ≤ ∫ x in closedBall ξ R,|coordinatePartial Q i x*w x| := abs_integral_le_integral_abs
    _ ≤ ∫ x in closedBall ξ R,M*|coordinatePartial Q i x| := by
      apply integral_mono_ae hi.abs (hd.abs.const_mul M)
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
      rw [abs_mul,mul_comm M]
      exact mul_le_mul_of_nonneg_left (hwM x hx) (abs_nonneg _)
    _ = _ := integral_const_mul _ _

theorem translation_weight_correction_bound {ρ δ M : ℝ} (hρ : 0 < ρ) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hnear : ∀ᶠ s in 𝓝 (0:ℝ),χ s=1)
    (hcut : ∀ s,2*ρ ≤ s → χ s=0) (ξ : E) (l i : Fin 2) {w : E → ℝ}
    (hw : ∀ x∈closedBall ξ (3*ρ),ContDiffAt ℝ 1 w x)
    (hwM : ∀ x∈closedBall ξ (3*ρ),|w x| ≤ M) :
    |∫ x in closedBall ξ (3*ρ),translationTestingWeight χ δ ξ l x*coordinatePartial w i x| ≤
      M*(∫ x in closedBall ξ (3*ρ),|coordinatePartial (translationTestingWeight χ δ ξ l) i x|) := by
  apply disk_weight_derivative_bound (by positivity)
    (fun _ _ => (translationTestingWeight_contDiff hχ hnear δ ξ l).contDiffAt) hw
    (fun θ => ?_) hwM i
  have hd := physicalCircle_radius ξ (show 0 ≤ 3*ρ by positivity) θ
  simp only [translationTestingWeight,hd,hcut (3*ρ) (by linarith),zero_mul]

end RadialPower.ReducedEquations
