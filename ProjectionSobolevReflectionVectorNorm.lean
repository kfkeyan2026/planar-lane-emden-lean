import ProjectionHalfPlaneSobolevReflection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace RadialPower.ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem evenReflectionWitness_gradient_norm_ae {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → ℝ}
    (w : DeGiorgi.MemW1pWitness p f UpperHalfPlane) :
    (fun x => ‖(evenReflectionWitness hp w).weakGrad x‖) =ᵐ[volume]
      evenExtension (fun x => ‖w.weakGrad x‖) := by
  filter_upwards [ae_not_boundaryLine] with x hx
  have hn : x 1 ≠ 0 := hx
  rcases lt_or_gt_of_ne hn with hl | hu
  · have he : (evenReflectionWitness hp w).weakGrad x = normalReflection (w.weakGrad (normalReflection x)) := by
      ext i
      fin_cases i
      · change w.weakGrad (foldNormal x) 0 = w.weakGrad (normalReflection x) 0
        rw [foldNormal_eq_reflection hl.le]
      · change oddExtension (fun y => w.weakGrad y 1) x = -w.weakGrad (normalReflection x) 1
        simp only [oddExtension,not_lt.mpr hl.le,if_false,hl,if_true]
    change ‖(evenReflectionWitness hp w).weakGrad x‖ = ‖w.weakGrad (foldNormal x)‖
    rw [he,normalReflection.norm_map,foldNormal_eq_reflection hl.le]
  · have he : (evenReflectionWitness hp w).weakGrad x = w.weakGrad x := by
      ext i
      fin_cases i
      · change w.weakGrad (foldNormal x) 0 = w.weakGrad x 0
        rw [foldNormal_eq_self hu.le]
      · change oddExtension (fun y => w.weakGrad y 1) x = w.weakGrad x 1
        simp only [oddExtension,hu,if_true]
    change ‖(evenReflectionWitness hp w).weakGrad x‖ = ‖w.weakGrad (foldNormal x)‖
    rw [he,foldNormal_eq_self hu.le]

theorem evenReflectionWitness_vector_eLpNorm_le {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → ℝ}
    (w : DeGiorgi.MemW1pWitness p f UpperHalfPlane) :
    eLpNorm (evenReflectionWitness hp w).weakGrad p volume ≤
      2*eLpNorm w.weakGrad p (volume.restrict UpperHalfPlane) := by
  have hb := evenExtension_eLpNorm_le hp w.weakGrad_norm_memLp
  rw [← eLpNorm_congr_ae (evenReflectionWitness_gradient_norm_ae hp w)] at hb
  simpa only [eLpNorm_norm] using hb

end RadialPower.ProjectionBoundaryRegularity
