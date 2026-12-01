import PaperIdentificationActualCoefficients

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary RadialPower
local notation "Plane" => PlanarPDE.Plane

theorem truncatedMeanSlope_measurable {p R:ℝ} (hp:1<p) {b a:Plane→ℝ}
    (hb:ContinuousOn b (closedBall 0 R)) (ha:ContinuousOn a (closedBall 0 R)) :
    Measurable (truncatedMeanSlope p R b a) := by
  classical
  have hc := ((normalizedMeanSlope_continuous hp).comp_continuousOn (hb.prodMk ha)).mono ball_subset_closedBall
  exact hc.measurable_piecewise continuousOn_const measurableSet_ball

theorem MulticoreEntry.normalized_fields_core_continuous {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {p q:ℕ→ℝ} {Z:∀n,Solution D (p n) (q n)}
    {F:Finset (closure D.region)} {ξ:closure D.region→ℕ→Plane} {ρ k₀ k₁:ℝ}
    (H:MulticoreEntry D hg p q Z F ξ ρ k₀ k₁)
    {a:closure D.region} (ha:a∈F) (hρ:0<ρ)
    (hb:closedBall (a:Plane) (8*ρ)⊆D.region) {r:ℝ} (hr:r≤ρ) :
    ∀ᶠn in atTop,
      ContinuousOn (peakNormalizedU Z (ξ a) n) (closedBall (0:Plane) (r/peakScale Z (ξ a) n)) ∧
      ContinuousOn (peakNormalizedV Z (ξ a) n) (closedBall (0:Plane) (r/peakScale Z (ξ a) n)) := by
  filter_upwards [H.normalization a ha,(H.centers a ha).eventually (ball_mem_nhds (a:Plane) hρ)] with n hn hc
  have hball : closedBall (ξ a n) r⊆D.region := by
    intro x hx
    apply hb
    have ht := dist_triangle x (ξ a n) (a:Plane)
    have hx' := mem_closedBall.mp hx
    have hc' := mem_ball.mp hc
    exact mem_closedBall.mpr (by linarith)
  exact ⟨normalized_field_core_continuous (Z n).continuous_u hn.2.2.1 hball,
    normalized_field_core_continuous (Z n).continuous_v hn.2.2.1 hball⟩

theorem MulticoreEntry.coefficients_measurable {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {p q:ℕ→ℝ} {Z:∀n,Solution D (p n) (q n)}
    {F:Finset (closure D.region)} {ξ:closure D.region→ℕ→Plane} {ρ k₀ k₁:ℝ}
    (H:MulticoreEntry D hg p q Z F ξ ρ k₀ k₁)
    (hp:∀n,1<p n) (hq:∀n,1<q n) {a:closure D.region} (ha:a∈F)
    (hρ:0<ρ) (hb:closedBall (a:Plane) (8*ρ)⊆D.region) {r:ℝ} (hr:r≤ρ) :
    ∀ᶠn in atTop,Measurable (actualRadialCoefficientU Z (ξ a) hp hq r n) ∧
      Measurable (actualRadialCoefficientV Z (ξ a) hp hq r n) := by
  filter_upwards [H.normalized_fields_core_continuous ha hρ hb hr] with n hn
  have hru : Continuous (fun y:Plane=>(sameCenterRadial Z (ξ a) hp hq n).u ‖y‖) :=
    continuousOn_univ.mp ((sameCenterRadial Z (ξ a) hp hq n).equation_u.continuous.comp
      continuous_norm.continuousOn (fun y _=>norm_nonneg y))
  have hrv : Continuous (fun y:Plane=>(sameCenterRadial Z (ξ a) hp hq n).v ‖y‖) :=
    continuousOn_univ.mp ((sameCenterRadial Z (ξ a) hp hq n).equation_v.continuous.comp
      continuous_norm.continuousOn (fun y _=>norm_nonneg y))
  exact ⟨truncatedMeanSlope_measurable (hp n) hrv.continuousOn hn.2,
    truncatedMeanSlope_measurable (hq n) hru.continuousOn hn.1⟩

end PlanarArxiv.Multicore
