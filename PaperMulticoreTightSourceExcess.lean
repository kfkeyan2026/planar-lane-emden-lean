import PaperMulticoreTightSourceData

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary RadialPower.LocalDefects
local notation "Plane" => PlanarPDE.Plane

/-- Any slope strictly below both actual limiting masses is eventually
below core mass minus tail mass, simultaneously for the two sources. -/
theorem TightPeakLimit.core_excess_mass {D : Domain}
    {hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {p q : ℕ→ℝ} {hp : ∀n,0<p n} {hq : ∀n,0<q n}
    {Z : ∀n,Solution D (p n) (q n)} {A : EnergyAtoms D p q hp hq Z}
    {ξ : ℕ→Plane} {k₀ k₁ R : ℝ}
    (T : TightPeakLimit D hg p q hp hq Z A ξ k₀ k₁ R)
    {m : ℝ} (hmU : m<2*(1+T.κ)) (hmV : m<2*(1+T.κ⁻¹)) :
    ∃K≥1,∀ᶠn in atTop,
      2*Real.pi*m≤2*(∫z in closedBall (0:Plane) K,T.localSequence.sourceU n z)-
        (∫z,T.localSequence.sourceU n z) ∧
      2*Real.pi*m≤2*(∫z in closedBall (0:Plane) K,T.localSequence.sourceV n z)-
        (∫z,T.localSequence.sourceV n z) := by
  let ε := min (2*Real.pi*(2*(1+T.κ)-m)) (2*Real.pi*(2*(1+T.κ⁻¹)-m))/4
  have hε : 0<ε := by dsimp [ε]; positivity
  obtain ⟨K,hK,ht⟩ := T.core_tail_masses hε
  have hεU : 4*ε≤2*Real.pi*(2*(1+T.κ)-m) := by
    dsimp [ε]
    linarith [min_le_left (2*Real.pi*(2*(1+T.κ)-m)) (2*Real.pi*(2*(1+T.κ⁻¹)-m))]
  have hεV : 4*ε≤2*Real.pi*(2*(1+T.κ⁻¹)-m) := by
    dsimp [ε]
    linarith [min_le_right (2*Real.pi*(2*(1+T.κ)-m)) (2*Real.pi*(2*(1+T.κ⁻¹)-m))]
  refine ⟨K,hK,?_⟩
  filter_upwards [ht] with n hn
  have hsU := integral_add_compl (s:=closedBall (0:Plane) K) measurableSet_closedBall
    (T.localSequence.truncated_sources_integrable n).1
  have hsV := integral_add_compl (s:=closedBall (0:Plane) K) measurableSet_closedBall
    (T.localSequence.truncated_sources_integrable n).2
  exact ⟨by nlinarith [hn.1,hn.2.2.1],by nlinarith [hn.2.1,hn.2.2.2]⟩

theorem peakSource_log_integrals {D : Domain} {p q : ℕ→ℝ}
    (Z : ∀n,Solution D (p n) (q n)) (ξ : ℕ→Plane) (r : ℝ) (n : ℕ) (y : Plane) :
    (∫z,(Real.log ‖z‖-Real.log ‖y-z‖)*peakSourceU Z ξ r n z)=
      (∫z in ball (0:Plane) (r/peakScale Z ξ n),
        (Real.log ‖z‖-Real.log ‖y-z‖)*RadialPower.powerSource (p n) (peakNormalizedV Z ξ n z)) ∧
    (∫z,(Real.log ‖z‖-Real.log ‖y-z‖)*peakSourceV Z ξ r n z)=
      (∫z in ball (0:Plane) (r/peakScale Z ξ n),
        (Real.log ‖z‖-Real.log ‖y-z‖)*RadialPower.powerSource (q n) (peakNormalizedU Z ξ n z)) := by
  constructor
  · rw [←integral_indicator measurableSet_ball]
    apply integral_congr_ae
    exact Eventually.of_forall fun z=>by
      by_cases hz : z∈ball (0:Plane) (r/peakScale Z ξ n)
      · simp only [peakSourceU,indicator_of_mem hz]
      · simp only [peakSourceU,indicator_of_notMem hz,mul_zero]
  · rw [←integral_indicator measurableSet_ball]
    apply integral_congr_ae
    exact Eventually.of_forall fun z=>by
      by_cases hz : z∈ball (0:Plane) (r/peakScale Z ξ n)
      · simp only [peakSourceV,indicator_of_mem hz]
      · simp only [peakSourceV,indicator_of_notMem hz,mul_zero]

end PlanarArxiv.Multicore
