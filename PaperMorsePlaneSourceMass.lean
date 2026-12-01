import PaperMorseBoundedSourceMass
import LinearPhysicalDiskChart

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarArxiv.MorseSphere
open RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem bounded_plane_source_mass_zero {u f:E→ℝ} {M:ℝ}
    (hu:ContDiff ℝ 2 u) (hPDE:∀x,-Laplacian.laplacian u x=f x)
    (hb:∀x,|u x|≤M) (hf:Integrable f)
    (hlog:Integrable (fun x=>Real.log ‖x‖*f x)) : (∫x,f x)=0 := by
  let J:=complexPlaneIsometry
  have hfi:Integrable (fun z:ℂ=>f (J z)):=
    (J.measurePreserving.integrable_comp_emb J.toHomeomorph.measurableEmbedding).mpr hf
  have hli:Integrable (fun z:ℂ=>Real.log ‖z‖*f (J z)):=by
    have hh:=(J.measurePreserving.integrable_comp_emb J.toHomeomorph.measurableEmbedding).mpr hlog
    change Integrable (fun z:ℂ=>Real.log ‖J z‖*f (J z)) at hh
    simpa only [J.norm_map] using hh
  have hh:=bounded_entire_source_mass_zero (u:=fun z:ℂ=>u (J z))
    (hu.comp J.toContinuousLinearEquiv.contDiff) (fun z=>by
      change -Laplacian.laplacian (u ∘ J) z=f (J z)
      rw [J.laplacian_comp]
      exact hPDE (J z)) (fun z=>hb (J z)) hfi hli
  have he:(∫z:ℂ,f (J z))=∫x:E,f x:=
    J.measurePreserving.integral_comp J.toHomeomorph.measurableEmbedding f
  rwa [he] at hh

end PlanarArxiv.MorseSphere
