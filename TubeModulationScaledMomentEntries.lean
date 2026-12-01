import TubeModulationColumnScaling
import TubeModulationPhysicalCoordinates
import NonlinearBCFAugmentedMap

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace RadialPower.TubeModulation
open Matching NonlinearFixedPoint
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The original row-normalized tangent moments become the actual
column-scaled derivative of the background along physical center motion. -/
theorem physical_scaled_background_moment_entries {N:ℕ} {S:Type*} [TopologicalSpace S]
    (I:(S→ᵇℝ)→L[ℝ]ℝ)
    (Q:(Fin N→E)→(Fin N×Fin 2)→S→ᵇℝ)
    (W:(Fin N→E)→(S→ᵇℝ)×(S→ᵇℝ))
    (δ₀ δ:Fin N→ℝ) (ξ₀:Fin N→E) (t:Fin N×Fin 2→ℝ)
    {p g e R q G:ℝ} (hp:0<p) (hδ₀:∀i,0<δ₀ i) (hδ:∀i,0<δ i)
    (he:0≤e) (hq:0≤q) (hG:0≤G) (habs:|g|≤G)
    (hratio:∀i j,δ₀ i/δ j≤R) (hclose:∀i,|δ₀ i/δ i-1|≤q)
    (hW:DifferentiableAt ℝ W (physicalCenterMap p δ₀ ξ₀ t))
    (hMom:∀μ ν:Fin N×Fin 2,
      |p*δ μ.1*I (Q (physicalCenterMap p δ₀ ξ₀ t) μ*
        ((fderiv ℝ W (physicalCenterMap p δ₀ ξ₀ t) (configurationCoordinateDirection ν.1 ν.2)).1+
         (fderiv ℝ W (physicalCenterMap p δ₀ ξ₀ t) (configurationCoordinateDirection ν.1 ν.2)).2))+
         (if μ=ν then g else 0)|≤e) :
    ∀μ ν:Fin N×Fin 2,
      |I (Q (physicalCenterMap p δ₀ ξ₀ t) μ*
        ((fderiv ℝ (W ∘ physicalCenterMap p δ₀ ξ₀) t (Pi.single ν 1)).1+
         (fderiv ℝ (W ∘ physicalCenterMap p δ₀ ξ₀) t (Pi.single ν 1)).2))+
         (if μ=ν then g else 0)|≤R*e+q*G := by
  classical
  let ξ:=physicalCenterMap p δ₀ ξ₀ t
  let A:=fun μ ν:Fin N×Fin 2=>I (Q ξ μ*
    ((fderiv ℝ W ξ (configurationCoordinateDirection ν.1 ν.2)).1+
     (fderiv ℝ W ξ (configurationCoordinateDirection ν.1 ν.2)).2))
  have hb:=column_scaled_entry_error A (fun ν:Fin N×Fin 2=>δ₀ ν.1) (fun μ:Fin N×Fin 2=>δ μ.1)
    hp (fun ν=>hδ₀ ν.1) (fun μ=>hδ μ.1) he hq hG habs
    (fun μ ν=>hratio ν.1 μ.1) (fun μ=>hclose μ.1) hMom
  intro μ ν
  rw [physicalCenterMap_comp_fderiv_single p δ₀ ξ₀ W t hW ν,map_smul]
  have heq:I (Q ξ μ*
      (((p*δ₀ ν.1) • fderiv ℝ W ξ (configurationCoordinateDirection ν.1 ν.2)).1+
       ((p*δ₀ ν.1) • fderiv ℝ W ξ (configurationCoordinateDirection ν.1 ν.2)).2))=
      (p*δ₀ ν.1)*A μ ν := by
    change bcfFiniteMoment I (Q ξ) ((p*δ₀ ν.1) •
      fderiv ℝ W ξ (configurationCoordinateDirection ν.1 ν.2)) μ=_
    rw [map_smul]
    rfl
  change |I (Q ξ μ*
      (((p*δ₀ ν.1) • fderiv ℝ W ξ (configurationCoordinateDirection ν.1 ν.2)).1+
       ((p*δ₀ ν.1) • fderiv ℝ W ξ (configurationCoordinateDirection ν.1 ν.2)).2))+
       (if μ=ν then g else 0)|≤_
  rw [heq]
  exact hb μ ν

end RadialPower.TubeModulation
