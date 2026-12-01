import LinearDilationFixedAnnulus
import ResidualProjectionPositiveActual
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PlanarArxiv.GroundStateEnergy
open RadialPower RadialPower.ProjectedLinear RadialPower.Geometric
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem matched_dilations_continuous {N:ℕ} (p κ:ℝ) (hp:1<p) (hq:1<κ*p)
    (ξ:Fin N→E) (z:Fin N→ℝ×ℝ) (i:Fin N) :
    Continuous (matchedDilationU p κ hp hq (z i).2 (z i).1 (ξ i)) ∧
    Continuous (matchedDilationV p κ hp hq (z i).2 (z i).1 (ξ i)) := by
  obtain ⟨hu,hv⟩:=RadialPower.Residual.matched_cells_contDiff_two p κ hp hq ξ z i
  constructor
  · change Continuous (fun x=>p*(DiskRadialFamily.scalingAlpha p (κ*p)*
      matchedCellU p κ hp hq ξ z i x+fderiv ℝ (matchedCellU p κ hp hq ξ z i) x (x-ξ i)))
    exact ((hu.continuous.const_mul _).add
      ((hu.continuous_fderiv (by norm_num)).clm_apply (continuous_id.sub continuous_const))).const_mul p
  · change Continuous (fun x=>p*(DiskRadialFamily.scalingBeta p (κ*p)*
      matchedCellV p κ hp hq ξ z i x+fderiv ℝ (matchedCellV p κ hp hq ξ z i) x (x-ξ i)))
    exact ((hv.continuous.const_mul _).add
      ((hv.continuous_fderiv (by norm_num)).clm_apply (continuous_id.sub continuous_const))).const_mul p

end PlanarArxiv.GroundStateEnergy
