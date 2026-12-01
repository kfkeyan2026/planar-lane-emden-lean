import ReducedPhysicalAnnulusDivergence
import ReducedVectorPohozaev
import ReducedActualPoleStress

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff BigOperators
namespace RadialPower.ReducedEquations
open ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem smoothGradField_circle_continuous_of_circle {u : E → ℝ} {ξ : E} {R : ℝ}
    (hu : ∀ θ,ContDiffAt ℝ 1 u (ξ+R • circleNormal θ)) :
    Continuous (fun θ => DeGiorgi.smoothGradField u (ξ+R • circleNormal θ)) := by
  have hc : Continuous (fun θ => ξ+R • circleNormal θ) :=
    continuous_const.add (circleNormal_continuous.const_smul R)
  apply continuous_iff_continuousAt.mpr
  intro θ
  exact (smoothGradField_continuousAt_of_contDiffAt (hu θ)).comp
    (f := fun t : ℝ => ξ+R • circleNormal t) hc.continuousAt

theorem circleStressFlux_coordinate {u v : E → ℝ} {ξ : E} {R : ℝ}
    (hu : ∀ θ,ContDiffAt ℝ 1 u (ξ+R • circleNormal θ))
    (hv : ∀ θ,ContDiffAt ℝ 1 v (ξ+R • circleNormal θ)) (i : Fin 2) :
    circleStressFlux ξ R (DeGiorgi.smoothGradField u) (DeGiorgi.smoothGradField v) i=
      ∫ θ in -Real.pi..Real.pi,R *
        (coordinateCrossStress u v i 0 (physicalCircle ξ R θ)*Real.cos θ+
          coordinateCrossStress u v i 1 (physicalCircle ξ R θ)*Real.sin θ) := by
  have hi := (crossStress_continuous (smoothGradField_circle_continuous_of_circle hu)
    (smoothGradField_circle_continuous_of_circle hv) circleNormal_continuous).intervalIntegrable
      (μ := volume) (-Real.pi) Real.pi
  have he := (EuclideanSpace.proj i : E →L[ℝ] ℝ).intervalIntegral_comp_comm hi
  change (∫ θ in -Real.pi..Real.pi,
      crossStress (DeGiorgi.smoothGradField u (ξ+R • circleNormal θ))
        (DeGiorgi.smoothGradField v (ξ+R • circleNormal θ)) (circleNormal θ) i)=
    (∫ θ in -Real.pi..Real.pi,
      crossStress (DeGiorgi.smoothGradField u (ξ+R • circleNormal θ))
        (DeGiorgi.smoothGradField v (ξ+R • circleNormal θ)) (circleNormal θ)) i at he
  change R * (∫ θ in -Real.pi..Real.pi,
      crossStress (DeGiorgi.smoothGradField u (ξ+R • circleNormal θ))
        (DeGiorgi.smoothGradField v (ξ+R • circleNormal θ)) (circleNormal θ)) i=_
  rw [← he,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [physicalCircle_eq_circle,crossStress_smoothGradField_coordinate]
  simp only [Fin.sum_univ_two,circleNormal_zero,circleNormal_one]

/-- Actual harmonicity and annulus divergence imply radius independence.
No flux identity or constancy is assumed. -/
theorem harmonic_circleStressFlux_eq {u v : E → ℝ} {ξ : E} {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R)
    (hu : ∀ x,‖x-ξ‖∈Icc r R → ContDiffAt ℝ 2 u x)
    (hv : ∀ x,‖x-ξ‖∈Icc r R → ContDiffAt ℝ 2 v x)
    (hlu : ∀ x,‖x-ξ‖∈Icc r R → Laplacian.laplacian u x=0)
    (hlv : ∀ x,‖x-ξ‖∈Icc r R → Laplacian.laplacian v x=0) :
    circleStressFlux ξ R (DeGiorgi.smoothGradField u) (DeGiorgi.smoothGradField v)=
      circleStressFlux ξ r (DeGiorgi.smoothGradField u) (DeGiorgi.smoothGradField v) := by
  have hmem (s : ℝ) (hs : s∈Icc r R) (θ : ℝ) :
      ‖ξ+s • circleNormal θ-ξ‖∈Icc r R := by
    have hn : ‖ξ+s • circleNormal θ-ξ‖=s := by
      simpa only [dist_eq_norm] using circlePoint_dist ξ (hr.le.trans hs.1) θ
    rwa [hn]
  have huR θ := (hu _ (hmem R ⟨hrR,le_rfl⟩ θ)).of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)
  have hvR θ := (hv _ (hmem R ⟨hrR,le_rfl⟩ θ)).of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)
  have hur θ := (hu _ (hmem r ⟨le_rfl,hrR⟩ θ)).of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)
  have hvr θ := (hv _ (hmem r ⟨le_rfl,hrR⟩ θ)).of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)
  ext i
  rw [circleStressFlux_coordinate huR hvR,circleStressFlux_coordinate hur hvr]
  have hh := physical_annulus_divergence hr hrR
    (fun x hx => coordinateCrossStress_contDiffAt (hu x hx) (hv x hx) i 0)
    (fun x hx => coordinateCrossStress_contDiffAt (hu x hx) (hv x hx) i 1)
  have hz : (∫ x in {x:E | ‖x-ξ‖∈Icc r R},
      fderiv ℝ (coordinateCrossStress u v i 0) x (EuclideanSpace.single 0 1)+
        fderiv ℝ (coordinateCrossStress u v i 1) x (EuclideanSpace.single 1 1))=0 := by
    calc
      _ = ∫ x in {x:E | ‖x-ξ‖∈Icc r R},(0:ℝ) := by
        apply setIntegral_congr_fun (measurableSet_Icc.preimage
          (continuous_id.sub continuous_const).norm.measurable)
        intro x hx
        have hd := coordinateCrossStress_divergence (hu x hx) (hv x hx) i
        simpa only [Fin.sum_univ_two,coordinatePartial,hlu x hx,hlv x hx,mul_zero,zero_add] using hd
      _ = 0 := integral_zero _ _
  exact sub_eq_zero.mp (hh.symm.trans hz)

end RadialPower.ReducedEquations
