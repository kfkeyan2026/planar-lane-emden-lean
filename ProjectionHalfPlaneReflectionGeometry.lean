import ProjectionTangentialTranslation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory
open scoped Topology ENNReal InnerProductSpace
noncomputable section
namespace RadialPower.ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Reflection in the actual boundary x1=0 of UpperHalfPlane. -/
def normalReflectionFun (x : E) : E := WithLp.toLp 2 ![x 0,-x 1]

@[simp] theorem normalReflectionFun_zero (x : E) : normalReflectionFun x 0 = x 0 := rfl
@[simp] theorem normalReflectionFun_one (x : E) : normalReflectionFun x 1 = -x 1 := rfl

@[simp] theorem normalReflectionFun_involutive (x : E) : normalReflectionFun (normalReflectionFun x) = x := by
  ext i
  fin_cases i <;> simp

def normalReflection : E ≃ₗᵢ[ℝ] E where
  toLinearEquiv := {
    toFun := normalReflectionFun
    invFun := normalReflectionFun
    left_inv := normalReflectionFun_involutive
    right_inv := normalReflectionFun_involutive
    map_add' := by
      intro x y
      ext i
      fin_cases i <;> simp [add_comm]
    map_smul' := by
      intro c x
      ext i
      fin_cases i <;> simp }
  norm_map' x := by
    rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]

@[simp] theorem normalReflection_apply (x : E) : normalReflection x = normalReflectionFun x := rfl
@[simp] theorem normalReflection_symm_apply (x : E) : normalReflection.symm x = normalReflectionFun x := rfl

def LowerHalfPlane : Set E := {x | x 1 < 0}
def BoundaryLine : Set E := {x | x 1 = 0}

theorem upperHalfPlane_measurable : MeasurableSet UpperHalfPlane :=
  (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)).measurableSet

theorem lowerHalfPlane_measurable : MeasurableSet LowerHalfPlane :=
  (isOpen_lt (PiLp.continuous_apply 2 _ 1) continuous_const).measurableSet

theorem normalReflection_preimage_upper : normalReflection ⁻¹' UpperHalfPlane = LowerHalfPlane := by
  ext x
  change 0 < -x 1 ↔ x 1 < 0
  exact neg_pos

theorem normalReflection_preimage_lower : normalReflection ⁻¹' LowerHalfPlane = UpperHalfPlane := by
  ext x
  change -x 1 < 0 ↔ 0 < x 1
  exact neg_neg_iff_pos

theorem normalReflection_measurePreserving : MeasurePreserving normalReflection volume volume :=
  normalReflection.measurePreserving

theorem normalReflection_lower_to_upper :
    MeasurePreserving normalReflection (volume.restrict LowerHalfPlane) (volume.restrict UpperHalfPlane) := by
  simpa only [normalReflection_preimage_upper] using
    normalReflection_measurePreserving.restrict_preimage upperHalfPlane_measurable

theorem normalReflection_upper_to_lower :
    MeasurePreserving normalReflection (volume.restrict UpperHalfPlane) (volume.restrict LowerHalfPlane) := by
  simpa only [normalReflection_preimage_lower] using
    normalReflection_measurePreserving.restrict_preimage lowerHalfPlane_measurable

theorem boundaryLine_volume_zero : volume BoundaryLine = 0 := by
  let L : E →ₗ[ℝ] ℝ := (EuclideanSpace.proj 1 : E →L[ℝ] ℝ).toLinearMap
  have he : BoundaryLine = (LinearMap.ker L : Set E) := by
    ext x
    rfl
  rw [he]
  apply Measure.addHaar_submodule volume (LinearMap.ker L)
  intro ht
  have hh : (EuclideanSpace.single 1 1 : E) ∈ LinearMap.ker L := by
    rw [ht]
    exact Submodule.mem_top
  simp [L,LinearMap.mem_ker] at hh

theorem ae_not_boundaryLine : ∀ᵐ x : E ∂volume, x ∉ BoundaryLine := by
  apply (ae_iff).mpr
  simpa only [not_not, Set.ofPred_mem_eq] using boundaryLine_volume_zero

def foldNormal (x : E) : E := WithLp.toLp 2 ![x 0,|x 1|]

@[simp] theorem foldNormal_zero (x : E) : foldNormal x 0 = x 0 := rfl
@[simp] theorem foldNormal_one (x : E) : foldNormal x 1 = |x 1| := rfl

theorem foldNormal_eq_self {x : E} (hx : 0 ≤ x 1) : foldNormal x = x := by
  ext i
  fin_cases i
  · rfl
  · exact abs_of_nonneg hx

theorem foldNormal_eq_reflection {x : E} (hx : x 1 ≤ 0) : foldNormal x = normalReflection x := by
  ext i
  fin_cases i
  · rfl
  · exact abs_of_nonpos hx

def evenExtension (f : E → ℝ) (x : E) : ℝ := f (foldNormal x)

def oddExtension (f : E → ℝ) (x : E) : ℝ :=
  if 0 < x 1 then f x else if x 1 < 0 then -f (normalReflection x) else 0

theorem evenExtension_eq_ae_indicators (f : E → ℝ) : evenExtension f =ᵐ[volume]
    (fun x => UpperHalfPlane.indicator f x + LowerHalfPlane.indicator (f ∘ normalReflection) x) := by
  filter_upwards [ae_not_boundaryLine] with x hx
  have hn : x 1 ≠ 0 := hx
  rcases lt_or_gt_of_ne hn with hl | hu
  · simp only [evenExtension,foldNormal_eq_reflection hl.le,
      indicator_of_mem (show x ∈ LowerHalfPlane from hl),
      indicator_of_notMem (show x ∉ UpperHalfPlane from not_lt.mpr hl.le),zero_add,Function.comp_apply]
  · simp only [evenExtension,foldNormal_eq_self hu.le,
      indicator_of_mem (show x ∈ UpperHalfPlane from hu),
      indicator_of_notMem (show x ∉ LowerHalfPlane from not_lt.mpr hu.le),add_zero]

theorem oddExtension_eq_indicators (f : E → ℝ) : oddExtension f =
    (fun x => UpperHalfPlane.indicator f x - LowerHalfPlane.indicator (f ∘ normalReflection) x) := by
  funext x
  by_cases hu : 0 < x 1
  · simp [oddExtension,UpperHalfPlane,LowerHalfPlane,hu,not_lt.mpr hu.le]
  · by_cases hl : x 1 < 0
    · simp [oddExtension,UpperHalfPlane,LowerHalfPlane,hu,hl]
    · simp [oddExtension,UpperHalfPlane,LowerHalfPlane,hu,hl]

end RadialPower.ProjectionBoundaryRegularity
