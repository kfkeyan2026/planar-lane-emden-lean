import ProjectionHalfPlaneReflectionGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace RadialPower.ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem evenExtension_memLp {p : ℝ≥0∞} {f : E → ℝ}
    (hf : MemLp f p (volume.restrict UpperHalfPlane)) :
    MemLp (evenExtension f) p volume := by
  have hu := (memLp_indicator_iff_restrict upperHalfPlane_measurable).mpr hf
  have hl := (memLp_indicator_iff_restrict lowerHalfPlane_measurable).mpr
    (hf.comp_measurePreserving normalReflection_lower_to_upper)
  exact (hu.add hl).ae_eq (evenExtension_eq_ae_indicators f).symm

theorem oddExtension_memLp {p : ℝ≥0∞} {f : E → ℝ}
    (hf : MemLp f p (volume.restrict UpperHalfPlane)) :
    MemLp (oddExtension f) p volume := by
  have hu := (memLp_indicator_iff_restrict upperHalfPlane_measurable).mpr hf
  have hl := (memLp_indicator_iff_restrict lowerHalfPlane_measurable).mpr
    (hf.comp_measurePreserving normalReflection_lower_to_upper)
  rw [oddExtension_eq_indicators]
  exact hu.sub hl

theorem evenExtension_eLpNorm_le {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → ℝ}
    (hf : MemLp f p (volume.restrict UpperHalfPlane)) :
    eLpNorm (evenExtension f) p volume ≤
      2 * eLpNorm f p (volume.restrict UpperHalfPlane) := by
  have hu := (memLp_indicator_iff_restrict upperHalfPlane_measurable).mpr hf
  have hl := (memLp_indicator_iff_restrict lowerHalfPlane_measurable).mpr
    (hf.comp_measurePreserving normalReflection_lower_to_upper)
  rw [eLpNorm_congr_ae (evenExtension_eq_ae_indicators f)]
  calc
    _ ≤ eLpNorm (UpperHalfPlane.indicator f) p volume +
        eLpNorm (LowerHalfPlane.indicator (f ∘ normalReflection)) p volume :=
      eLpNorm_add_le hu.aestronglyMeasurable hl.aestronglyMeasurable hp
    _ = _ := by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict upperHalfPlane_measurable,
        eLpNorm_indicator_eq_eLpNorm_restrict lowerHalfPlane_measurable,
        eLpNorm_comp_measurePreserving hf.aestronglyMeasurable
          normalReflection_lower_to_upper, two_mul]

theorem oddExtension_eLpNorm_le {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → ℝ}
    (hf : MemLp f p (volume.restrict UpperHalfPlane)) :
    eLpNorm (oddExtension f) p volume ≤
      2 * eLpNorm f p (volume.restrict UpperHalfPlane) := by
  have hu := (memLp_indicator_iff_restrict upperHalfPlane_measurable).mpr hf
  have hl := (memLp_indicator_iff_restrict lowerHalfPlane_measurable).mpr
    (hf.comp_measurePreserving normalReflection_lower_to_upper)
  rw [oddExtension_eq_indicators]
  calc
    _ ≤ eLpNorm (UpperHalfPlane.indicator f) p volume +
        eLpNorm (LowerHalfPlane.indicator (f ∘ normalReflection)) p volume :=
      eLpNorm_sub_le hu.aestronglyMeasurable hl.aestronglyMeasurable hp
    _ = _ := by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict upperHalfPlane_measurable,
        eLpNorm_indicator_eq_eLpNorm_restrict lowerHalfPlane_measurable,
        eLpNorm_comp_measurePreserving hf.aestronglyMeasurable
          normalReflection_lower_to_upper, two_mul]

end RadialPower.ProjectionBoundaryRegularity
