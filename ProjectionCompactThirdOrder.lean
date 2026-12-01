import ProjectionCompactSecondOrder
import ProjectionWeakSecondLocalization

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set MeasureTheory
open scoped Topology ENNReal
namespace RadialPower.ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)
open RadialPower.ProjectionBoundaryGeometry

theorem compactC3MultiplyWitness_gradient_memW2 {Ω : Set E} (hΩ : IsOpen Ω)
    {u η : E → ℝ} (w : DeGiorgi.MemW1pWitness 2 u Ω)
    (hw : ∀ i : Fin 2, MemW2 (fun x => w.weakGrad x i) Ω)
    (hη : ContDiff ℝ 3 η) (hc : HasCompactSupport η) :
    ∀ i : Fin 2, MemW2
      (fun x => (compactC1MultiplyWitness hΩ w (hη.of_le (by norm_num)) hc).weakGrad x i) Ω := by
  intro i
  have hu : MemW2 u Ω := ⟨w,fun j => (hw j).memW1p⟩
  have hd : ContDiff ℝ 2 (fun x => fderiv ℝ η x (EuclideanSpace.single i 1)) :=
    (hη.fderiv_right (by norm_num)).clm_apply contDiff_const
  exact ((hw i).compactC2_mul hΩ (hη.of_le (by norm_num)) hc).add
    (hu.compactC2_mul hΩ hd (hc.fderiv_apply (𝕜 := ℝ) _))

theorem gradient_memW2_of_ae {Ω : Set E} (hΩ : IsOpen Ω)
    {u v : E → ℝ} (wu : DeGiorgi.MemW1pWitness 2 u Ω)
    (wv : DeGiorgi.MemW1pWitness 2 v Ω) (he : u =ᵐ[volume.restrict Ω] v)
    (hw : ∀ i : Fin 2, MemW2 (fun x => wu.weakGrad x i) Ω) :
    ∀ i : Fin 2, MemW2 (fun x => wv.weakGrad x i) Ω := by
  intro i
  have hd := weakPartial_congr_ae he (Filter.Eventually.of_forall (fun _ => rfl)) (wu.isWeakGrad i)
  exact (hw i).congr_ae (hd.ae_eq hΩ (wv.isWeakGrad i)
    ((wu.weakGrad_component_memLp i).locallyIntegrable (by norm_num))
    ((wv.weakGrad_component_memLp i).locallyIntegrable (by norm_num)))

end RadialPower.ProjectionBoundaryRegularity
