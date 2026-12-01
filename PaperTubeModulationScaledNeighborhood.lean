import TubeModulationGramEquiv
import TubeModulationPhysicalCoordinates
import PaperTubeModulationActualScaleRatios

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Metric
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
namespace PlanarArxiv.Construction
open RadialPower RadialPower.TubeModulation
open ConstructedNondegenerate
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem physical_scaled_ball_distance {N:ℕ} {p D R:ℝ}
    (hp:0<p) (hD:0≤D) (_hR:0≤R) {δ:Fin N→ℝ}
    (hδ:∀i,0≤δ i) (hδD:∀i,δ i≤D/p) (ξ₀:Fin N→E)
    {t:Fin N×Fin 2→ℝ} (ht:‖t‖≤R/p) :
    ‖physicalCenterMap p δ ξ₀ t-ξ₀‖≤
      (‖(nativeConfigurationCoordinates N).toContinuousLinearMap‖*D*R)/p := by
  have hh:=physicalCenterMap_norm_bound hp.le (div_nonneg hD hp.le) hδ hδD ξ₀ t
  have hh':=mul_le_mul_of_nonneg_left ht
    (show 0≤‖(nativeConfigurationCoordinates N).toContinuousLinearMap‖*p*(D/p) by positivity)
  calc
    _ ≤ ‖(nativeConfigurationCoordinates N).toContinuousLinearMap‖*p*(D/p)*‖t‖:=hh
    _ ≤ ‖(nativeConfigurationCoordinates N).toContinuousLinearMap‖*p*(D/p)*(R/p):=hh'
    _ = _:=by field_simp [hp.ne']

/-- Uniform room inside the original neighbourhood and arbitrarily small
physical displacement follow from the actual shrinking scales. -/
theorem uniform_scaled_ball_inside {N:ℕ} {K₀ O:Set (Fin N→E)}
    (hK₀:IsCompact K₀) (hO:IsOpen O) (hKO:K₀⊆O)
    {D R η:ℝ} (hD:0≤D) (hR:0≤R) (hη:0<η) :
    ∃P:ℝ,0<P ∧∀p≥P,∀δ:Fin N→ℝ,(∀i,0≤δ i)→(∀i,δ i≤D/p)→
      ∀ξ₀∈K₀,∀t:Fin N×Fin 2→ℝ,‖t‖≤R/p→
        physicalCenterMap p δ ξ₀ t∈O ∧‖physicalCenterMap p δ ξ₀ t-ξ₀‖≤η := by
  obtain ⟨r,hr,hthick⟩:=hK₀.exists_cthickening_subset_open hO hKO
  let a:=min r η
  have ha:0<a:=lt_min hr hη
  let C:=‖(nativeConfigurationCoordinates N).toContinuousLinearMap‖*D*R
  have hC:0≤C:=by dsimp only [C]; positivity
  refine ⟨max 1 (C/a),(by linarith [le_max_left (1:ℝ) (C/a)]),?_⟩
  intro p hp δ hδ hδD ξ₀ hξ₀ t ht
  have hp0:0<p:=lt_of_lt_of_le (by norm_num : (0:ℝ)<1) ((le_max_left _ _).trans hp)
  have hc:C/p≤a:=by
    apply (div_le_iff₀ hp0).mpr
    have hh:=(div_le_iff₀ ha).mp ((le_max_right _ _).trans hp)
    nlinarith
  have hd:‖physicalCenterMap p δ ξ₀ t-ξ₀‖≤a:=
    (physical_scaled_ball_distance hp0 hD hR hδ hδD ξ₀ ht).trans hc
  refine ⟨hthick (mem_cthickening_of_dist_le _ ξ₀ r K₀ hξ₀ ?_),hd.trans (min_le_right _ _)⟩
  simpa only [dist_eq_norm] using hd.trans (min_le_left _ _)

end PlanarArxiv.Construction
