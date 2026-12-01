import PaperIdentificationActualSourceMoments

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary RadialPower
local notation "Plane" => PlanarPDE.Plane

theorem MulticoreEntry.actual_core_source_bounds {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {p q:ℕ→ℝ} {Z:∀n,Solution D (p n) (q n)}
    {F:Finset (closure D.region)} {ξ:closure D.region→ℕ→Plane} {ρ k₀ k₁ m:ℝ}
    (H:MulticoreEntry D hg p q Z F ξ ρ k₀ k₁)
    (hp:∀n,0<p n) (hq:∀n,0<q n) (hm:2 < m)
    (hmass:∀t∈Icc k₀ k₁,m<2*(1+t) ∧ m<2*(1+t⁻¹))
    {a:closure D.region} (ha:a∈F) (hρ:0<ρ)
    (hball:closedBall (a:Plane) (8*ρ)⊆D.region) {r:ℝ} (hr:r≤ρ) :
    ∃C>0,∀ᶠn in atTop,
      AEStronglyMeasurable (actualCoreSourceU Z (ξ a) r n) volume ∧
      AEStronglyMeasurable (actualCoreSourceV Z (ξ a) r n) volume ∧
      ∀y:Plane,|actualCoreSourceU Z (ξ a) r n y|≤C*(1+‖y‖)^(-m) ∧
        |actualCoreSourceV Z (ξ a) r n y|≤C*(1+‖y‖)^(-m) := by
  obtain ⟨C,_hC,hbounds⟩:=H.tails m hm hmass
  refine ⟨Real.exp C,Real.exp_pos C,?_⟩
  filter_upwards [hbounds,H.normalization a ha,H.normalized_fields_core_continuous ha hρ hball hr]
    with n hb hN hc
  have hU:ContinuousOn (fun y=>powerSource (p n) (peakNormalizedV Z (ξ a) n y))
      (ball (0:Plane) (r/peakScale Z (ξ a) n)):=
    ((powerSource_continuous (hp n)).comp_continuousOn hc.2).mono ball_subset_closedBall
  have hV:ContinuousOn (fun y=>powerSource (q n) (peakNormalizedU Z (ξ a) n y))
      (ball (0:Plane) (r/peakScale Z (ξ a) n)):=
    ((powerSource_continuous (hq n)).comp_continuousOn hc.1).mono ball_subset_closedBall
  refine ⟨(aestronglyMeasurable_indicator_iff measurableSet_ball).mpr
    (hU.aestronglyMeasurable measurableSet_ball),
    (aestronglyMeasurable_indicator_iff measurableSet_ball).mpr
    (hV.aestronglyMeasurable measurableSet_ball),?_⟩
  intro y
  by_cases hy:y∈ball (0:Plane) (r/peakScale Z (ξ a) n)
  · have hyρ:‖y‖≤ρ/peakScale Z (ξ a) n:=
      (mem_ball_zero_iff.mp hy).le.trans (div_le_div_of_nonneg_right hr hN.2.2.1.le)
    dsimp only [actualCoreSourceU,actualCoreSourceV]
    rw [indicator_of_mem hy,indicator_of_mem hy]
    exact ⟨power_source_decay_of_log (hp n) (hb a ha y hyρ).2.1,
      power_source_decay_of_log (hq n) (hb a ha y hyρ).1⟩
  · simp only [actualCoreSourceU,actualCoreSourceV,indicator_of_notMem hy,abs_zero]
    exact ⟨by positivity,by positivity⟩

end PlanarArxiv.Multicore
