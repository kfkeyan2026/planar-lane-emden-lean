import PDEEnergyGrowth
import PDEEnergyPeakLimit
import PDEEnergyBigOBounds

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace PlanarPDE.EnergyGrowth
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- All three sequence conclusions follow from the original energy bound
for the same positive classical solutions. No peak or logarithmic growth
estimate is an additional hypothesis. -/
theorem actual_energy_sequence_consequences (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C4GraphBoundaryAt D.region x)
    {E0 : ℝ} (hE0 : 0 < E0) {p q : ℕ → ℝ}
    (s : ∀ n, Solution D (p n) (q n))
    (hp2 : ∀ n, 2 ≤ p n) (hpq : ∀ n, p n ≤ q n)
    (hE : ∀ n, p n*(∫ x in D.region,
      ⟪DeGiorgi.smoothGradField (s n).u x,
        DeGiorgi.smoothGradField (s n).v x⟫_ℝ) ≤ E0) :
    (Tendsto p atTop atTop → Tendsto q atTop atTop →
      Tendsto (fun n => q n/p n) atTop atTop →
      Tendsto (fun n => peak D (s n).u) atTop (𝓝 1)) ∧
    (Tendsto (fun n => peak D (s n).v) atTop atTop →
      Tendsto (fun n => Real.log ((q n+1)/(p n+1))/p n) atTop atTop) ∧
    (Asymptotics.IsBigO atTop (fun n => Real.log ((q n+1)/(p n+1))) p →
      ∃ B : ℝ, 0 < B ∧ ∀ n,
        peak D (s n).u ≤ B ∧ peak D (s n).v ≤ B) := by
  obtain ⟨C,hC,hbound⟩ := actual_pde_energy_maximum_growth D hg hE0
  have hb (n : ℕ) := hbound (s n) (hp2 n) (hpq n) (hE n)
  have hM : ∀ᶠ n in atTop, peak D (s n).u ≤ C :=
    Eventually.of_forall (fun n => (hb n).1)
  have hN : ∀ᶠ n in atTop,
      peak D (s n).v ≤ C*(1+Real.log ((q n+1)/(p n+1))/p n) :=
    Eventually.of_forall (fun n => (hb n).2)
  refine ⟨?_,?_,?_⟩
  · intro hp hq hr
    exact first_peak_tendsto_one_from_growth D hg s hp hq hr hC hN
  · exact diverging_peak_forces_budget (by linarith : 0 < C) hN
  · intro hO
    exact peaks_bounded_of_bigO_budget (by linarith : 0 ≤ C)
      (Eventually.of_forall (fun n => by linarith [hp2 n] : ∀ n, 0 < p n)) hM hN hO

end PlanarPDE.EnergyGrowth
