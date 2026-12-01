import ProjectionSobolevSecondOrder
import ProjectionCompactC1SobolevMultiplier
import ProjectionGraphCompactTests

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set MeasureTheory
open scoped Topology ENNReal
namespace RadialPower.ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)
open RadialPower.ProjectionBoundaryGeometry

theorem compactC2MultiplyWitness_gradient_memW12 {Ω : Set E} (hΩ : IsOpen Ω)
    {u η : E → ℝ} (w : DeGiorgi.MemW1pWitness 2 u Ω)
    (hw : ∀ i : Fin 2, DeGiorgi.MemW1p 2 (fun x => w.weakGrad x i) Ω)
    (hη : ContDiff ℝ 2 η) (hc : HasCompactSupport η) :
    ∀ i : Fin 2, DeGiorgi.MemW1p 2
      (fun x => (compactC1MultiplyWitness hΩ w (hη.of_le (by norm_num)) hc).weakGrad x i) Ω := by
  intro i
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by norm_num)
  have hd : ContDiff ℝ 1 (fun x => fderiv ℝ η x (EuclideanSpace.single i 1)) :=
    (hη.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hdc : HasCompactSupport (fun x => fderiv ℝ η x (EuclideanSpace.single i 1)) :=
    hc.fderiv_apply (𝕜 := ℝ) _
  let wa := compactC1MultiplyWitness hΩ (hw i).someWitness hη1 hc
  let wb := compactC1MultiplyWitness hΩ w hd hdc
  exact (wa.add wb).memW1p

theorem MemW2.compactC2_mul {Ω : Set E} (hΩ : IsOpen Ω)
    {u η : E → ℝ} (hu : MemW2 u Ω) (hη : ContDiff ℝ 2 η) (hc : HasCompactSupport η) :
    MemW2 (fun x => η x*u x) Ω := by
  obtain ⟨w,hw⟩ := hu
  exact ⟨compactC1MultiplyWitness hΩ w (hη.of_le (by norm_num)) hc,
    compactC2MultiplyWitness_gradient_memW12 hΩ w hw hη hc⟩

theorem compactC2_memW2 {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : ContDiff ℝ 2 u) (hc : HasCompactSupport u) : MemW2 u Ω := by
  let w := compactC1SobolevWitness hΩ (hu.of_le (by norm_num)) hc
  refine ⟨w,?_⟩
  intro i
  have hd : ContDiff ℝ 1 (fun x => fderiv ℝ u x (EuclideanSpace.single i 1)) :=
    (hu.fderiv_right (by norm_num)).clm_apply contDiff_const
  exact (compactC1SobolevWitness hΩ hd (hc.fderiv_apply (𝕜 := ℝ) _)).memW1p

end RadialPower.ProjectionBoundaryRegularity
