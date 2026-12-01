import RobinMinimumActualTransport

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff NNReal ENNReal
namespace PlanarPDE.RobinMinimum
local notation "E" => EuclideanSpace ℝ (Fin 2)
namespace AreaTransport
variable {Ω : Set E} {a b : E} (T : AreaTransport Ω a b)

theorem image_domain : T.map '' Ω=Ω := by
  apply Subset.antisymm
  · rintro x ⟨y,hy,rfl⟩
    exact T.mapsTo hy
  · intro x hx
    exact ⟨T.map.symm x,T.inverse_mapsTo hx,T.map.apply_symm_apply x⟩

theorem inverse_image_domain : T.map.symm '' Ω=Ω := by
  apply Subset.antisymm
  · rintro x ⟨y,hy,rfl⟩
    exact T.inverse_mapsTo hy
  · intro x hx
    exact ⟨T.map x,T.mapsTo hx,T.map.symm_apply_apply x⟩

theorem preserves_domain : MeasurePreserving T.map (volume.restrict Ω) (volume.restrict Ω) := by
  simpa only [T.image_domain] using
    T.preserves.restrict_image_emb T.map.measurableEmbedding Ω

theorem inverse_preserves_domain :
    MeasurePreserving T.map.symm (volume.restrict Ω) (volume.restrict Ω) :=
  MeasurePreserving.symm T.map.toMeasurableEquiv T.preserves_domain

theorem integral_comp_domain (f : E → ℝ) :
    (∫x in Ω,f (T.map x))=∫x in Ω,f x :=
  T.preserves_domain.integral_comp T.map.measurableEmbedding f

theorem integral_comp_inverse_domain (f : E → ℝ) :
    (∫x in Ω,f (T.map.symm x))=∫x in Ω,f x :=
  T.inverse_preserves_domain.integral_comp T.map.symm.measurableEmbedding f

/-- Exact change of variables for both transported sources and the actual
two-variable kernel; no formal determinant argument is assumed. -/
theorem double_integral_pullback (K : E → E → ℝ) (f g : E → ℝ) :
    (∫x in Ω,∫y in Ω,K x y*f (T.map.symm x)*g (T.map.symm y)) =
      ∫x in Ω,∫y in Ω,K (T.map x) (T.map y)*f x*g y := by
  rw [←T.integral_comp_domain (fun x => ∫y in Ω,K x y*f (T.map.symm x)*g (T.map.symm y))]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [←T.integral_comp_domain (fun y => K (T.map x) y*f (T.map.symm (T.map x))*g (T.map.symm y))]
  simp only [T.map.symm_apply_apply]

end AreaTransport
end PlanarPDE.RobinMinimum
