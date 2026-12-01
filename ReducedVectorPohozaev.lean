import ReducedStressCoordinates

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set MeasureTheory
open scoped Topology ContDiff BigOperators RealInnerProductSpace
namespace RadialPower.ReducedEquations
open ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

def nonlinearForce (p q : ℝ) (u v : E → ℝ) (ξ : E) (R : ℝ) : E :=
  R • ∫ θ in -Real.pi..Real.pi,
    crossStress (DeGiorgi.smoothGradField u (ξ+R • circleNormal θ))
      (DeGiorgi.smoothGradField v (ξ+R • circleNormal θ)) (circleNormal θ)+
        nonlinearEnergy p q u v (ξ+R • circleNormal θ) • circleNormal θ

theorem smoothGradField_continuousAt_of_contDiffAt {u : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 1 u x) : ContinuousAt (DeGiorgi.smoothGradField u) x := by
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).continuousAt.comp
    (continuousAt_pi.mpr (fun i => (hu.continuousAt_fderiv (by norm_num)).clm_apply
      continuousAt_const))

theorem circlePoint_mem_closedBall (ξ : E) {R : ℝ} (hR : 0 ≤ R) (θ : ℝ) :
    ξ+R • circleNormal θ ∈ Metric.closedBall ξ R := by
  rw [← physicalCircle_eq_circle]
  simpa only [Metric.mem_closedBall,dist_eq_norm] using (physicalCircle_radius ξ hR θ).le

theorem smoothGradField_circle_continuous {u : E → ℝ} {ξ : E} {R : ℝ} (hR : 0 ≤ R)
    (hu : ∀ x∈Metric.closedBall ξ R,ContDiffAt ℝ 1 u x) :
    Continuous (fun θ => DeGiorgi.smoothGradField u (ξ+R • circleNormal θ)) := by
  apply continuous_iff_continuousAt.mpr
  intro θ
  have hc : Continuous (fun θ => ξ+R • circleNormal θ) :=
    continuous_const.add (circleNormal_continuous.const_smul R)
  exact (smoothGradField_continuousAt_of_contDiffAt
    (hu _ (circlePoint_mem_closedBall ξ hR θ))).comp (f := fun t : ℝ => ξ+R • circleNormal t)
      hc.continuousAt

theorem nonlinearEnergy_circle_continuous {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {u v : E → ℝ} {ξ : E} {R : ℝ} (hR : 0 ≤ R)
    (hu : ∀ x∈Metric.closedBall ξ R,ContDiffAt ℝ 1 u x)
    (hv : ∀ x∈Metric.closedBall ξ R,ContDiffAt ℝ 1 v x) :
    Continuous (fun θ => nonlinearEnergy p q u v (ξ+R • circleNormal θ)) := by
  apply continuous_iff_continuousAt.mpr
  intro θ
  have hc : Continuous (fun θ => ξ+R • circleNormal θ) :=
    continuous_const.add (circleNormal_continuous.const_smul R)
  exact (nonlinearEnergy_contDiffAt hp hq (hu _ (circlePoint_mem_closedBall ξ hR θ))
    (hv _ (circlePoint_mem_closedBall ξ hR θ))).continuousAt.comp (f := fun t : ℝ => ξ+R • circleNormal t)
      hc.continuousAt

theorem nonlinearForce_split {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {u v : E → ℝ} {ξ : E} {R : ℝ} (hR : 0 ≤ R)
    (hu : ∀ x∈Metric.closedBall ξ R,ContDiffAt ℝ 1 u x)
    (hv : ∀ x∈Metric.closedBall ξ R,ContDiffAt ℝ 1 v x) :
    nonlinearForce p q u v ξ R = circleStressFlux ξ R (DeGiorgi.smoothGradField u)
      (DeGiorgi.smoothGradField v)+R • ∫ θ in -Real.pi..Real.pi,
        nonlinearEnergy p q u v (ξ+R • circleNormal θ) • circleNormal θ := by
  have hs := (crossStress_continuous (smoothGradField_circle_continuous hR hu)
    (smoothGradField_circle_continuous hR hv) circleNormal_continuous).intervalIntegrable
      (μ := volume) (-Real.pi) Real.pi
  have he := ((nonlinearEnergy_circle_continuous hp hq hR hu hv).smul
    circleNormal_continuous).intervalIntegrable (μ := volume) (-Real.pi) Real.pi
  unfold nonlinearForce circleStressFlux
  erw [intervalIntegral.integral_add hs he]
  exact smul_add _ _ _

/-- The vector force on the genuine geometric circle is exactly the
common source paired with the sum of the two original gradients. -/
theorem local_cross_pohozaev_vector {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {u v W : E → ℝ} {ξ : E} {R : ℝ} (hR : 0 < R)
    (hu : ∀ x∈Metric.closedBall ξ R,ContDiffAt ℝ 2 u x)
    (hv : ∀ x∈Metric.closedBall ξ R,ContDiffAt ℝ 2 v x)
    (hW : ContinuousOn W (Metric.closedBall ξ R))
    (hpu : ∀ x∈Metric.closedBall ξ R,
      -Laplacian.laplacian u x = (max (v x) 0)^p+W x)
    (hpv : ∀ x∈Metric.closedBall ξ R,
      -Laplacian.laplacian v x = (max (u x) 0)^q+W x) :
    nonlinearForce p q u v ξ R =
      -(∫ x in Metric.closedBall ξ R,
        W x • (DeGiorgi.smoothGradField u x+DeGiorgi.smoothGradField v x)) := by
  have hu1 x hx := (hu x hx).of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)
  have hv1 x hx := (hv x hx).of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)
  have hb := ((crossStress_continuous (smoothGradField_circle_continuous hR.le hu1)
    (smoothGradField_circle_continuous hR.le hv1) circleNormal_continuous).add
      ((nonlinearEnergy_circle_continuous hp hq hR.le hu1 hv1).smul
        circleNormal_continuous)).intervalIntegrable (μ := volume) (-Real.pi) Real.pi
  have hDu : ContinuousOn (DeGiorgi.smoothGradField u) (Metric.closedBall ξ R) :=
    fun x hx => (smoothGradField_continuousAt_of_contDiffAt (hu1 x hx)).continuousWithinAt
  have hDv : ContinuousOn (DeGiorgi.smoothGradField v) (Metric.closedBall ξ R) :=
    fun x hx => (smoothGradField_continuousAt_of_contDiffAt (hv1 x hx)).continuousWithinAt
  have hs : IntegrableOn (fun x => W x •
      (DeGiorgi.smoothGradField u x+DeGiorgi.smoothGradField v x)) (Metric.closedBall ξ R) :=
    (hW.smul (hDu.add hDv)).integrableOn_compact (isCompact_closedBall ξ R)
  ext i
  have hbi := (EuclideanSpace.proj i : E →L[ℝ] ℝ).intervalIntegral_comp_comm hb
  have hsi := (EuclideanSpace.proj i : E →L[ℝ] ℝ).integral_comp_comm hs
  change (∫ θ in -Real.pi..Real.pi,
    (crossStress (DeGiorgi.smoothGradField u (ξ+R • circleNormal θ))
      (DeGiorgi.smoothGradField v (ξ+R • circleNormal θ)) (circleNormal θ)+
        nonlinearEnergy p q u v (ξ+R • circleNormal θ) • circleNormal θ) i)=
      (∫ θ in -Real.pi..Real.pi,
        crossStress (DeGiorgi.smoothGradField u (ξ+R • circleNormal θ))
          (DeGiorgi.smoothGradField v (ξ+R • circleNormal θ)) (circleNormal θ)+
            nonlinearEnergy p q u v (ξ+R • circleNormal θ) • circleNormal θ) i at hbi
  change (∫ x in Metric.closedBall ξ R,
    W x*(coordinatePartial u i x+coordinatePartial v i x))=
      (∫ x in Metric.closedBall ξ R,
        W x • (DeGiorgi.smoothGradField u x+DeGiorgi.smoothGradField v x)) i at hsi
  change R * (∫ θ in -Real.pi..Real.pi,
    crossStress (DeGiorgi.smoothGradField u (ξ+R • circleNormal θ))
      (DeGiorgi.smoothGradField v (ξ+R • circleNormal θ)) (circleNormal θ)+
        nonlinearEnergy p q u v (ξ+R • circleNormal θ) • circleNormal θ) i = _
  rw [← hbi]
  change _ = -(∫ x in Metric.closedBall ξ R,
    W x • (DeGiorgi.smoothGradField u x+DeGiorgi.smoothGradField v x)) i
  rw [← hsi,← intervalIntegral.integral_const_mul]
  have hi := local_cross_pohozaev hp hq hR hu hv hpu hpv i
  rw [← hi]
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [physicalCircle_eq_circle,nonlinearStress_normal_coordinate]

end RadialPower.ReducedEquations
