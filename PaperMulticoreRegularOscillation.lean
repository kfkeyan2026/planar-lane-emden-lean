import PaperTransportGreenRegular

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

/-- Symmetry puts the compact interior observation variable into the
pole slot of the actual Perron regular-part bound. Thus the source may
range over the whole original domain, including near its boundary. -/
theorem regularValue_compact_observation_bound (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {L : Set Plane} (hL : IsCompact L) (hLD : L⊆D.region) :
    ∃C>0,∀x∈L,∀z∈D.region,|Perron.regularValue D hg x z|≤C := by
  obtain ⟨C,hC,hbound⟩ := regularValue_compact_pole_bound D hg hL hLD
  refine ⟨C,hC,?_⟩
  intro x hx z hz
  rw [Perron.regularValue_symmetric D hg (hLD hx) hz]
  exact hbound z (subset_closure hz) x hx

/-- The center-subtracted actual Green kernel differs from its exact
logarithmic difference by a uniformly bounded regular-part oscillation.
The identity includes the total diagonal convention. -/
theorem centered_green_kernel_regular_error (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {L : Set Plane} (hL : IsCompact L) (hLD : L⊆D.region) :
    ∃C>0,∀x∈L,∀ξ∈L,∀z∈D.region,
      |(Perron.green D hg x z-Perron.green D hg ξ z)-
        (Real.log ‖ξ-z‖-Real.log ‖x-z‖)/(2*Real.pi)|≤C := by
  obtain ⟨C,hC,hbound⟩ := regularValue_compact_observation_bound D hg hL hLD
  refine ⟨2*C,by positivity,?_⟩
  intro x hx ξ hξ z hz
  rw [Perron.green_eq_fundamental_sub_regularValue,Perron.green_eq_fundamental_sub_regularValue]
  have he : (-Real.log ‖x-z‖/(2*Real.pi)-Perron.regularValue D hg x z-
      (-Real.log ‖ξ-z‖/(2*Real.pi)-Perron.regularValue D hg ξ z))-
      (Real.log ‖ξ-z‖-Real.log ‖x-z‖)/(2*Real.pi)=
      Perron.regularValue D hg ξ z-Perron.regularValue D hg x z := by ring
  rw [he]
  exact (abs_sub _ _).trans (by linarith [hbound x hx z hz,hbound ξ hξ z hz])

end PlanarArxiv.Multicore
