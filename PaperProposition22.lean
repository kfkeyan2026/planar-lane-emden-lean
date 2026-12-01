import PaperGrowth
import PaperPeakBarrier
import PaperClassicalEnergy
import PDEEnergyBigOBounds

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory PlanarPDE PlanarPDE.EnergyGrowth
open scoped Topology InnerProductSpace
namespace PlanarArxiv.Growth

theorem growth_from_cross_energy (D : Domain)
    {E0 : ℝ} (hE0 : 0 < E0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {p q : ℝ} (s : Solution D p q),
      2 ≤ p → p ≤ q →
      p*(∫ x in D.region, ⟪DeGiorgi.smoothGradField s.u x,
        DeGiorgi.smoothGradField s.v x⟫_ℝ) ≤ E0 →
      peak D s.u ≤ C ∧
        peak D s.v ≤ C*(1+Real.log ((q+1)/(p+1))/p) := by
  obtain ⟨C,hC,hbound⟩ := growth_from_powers D hE0
  refine ⟨C,hC,?_⟩
  intro p q s hp hpq hE
  have hp0 : 0 < p := by linarith
  have hi := PlanarArxiv.LevelTest.solution_energy D (by linarith : 1 < p)
    (by linarith : 1 < q) s
  have hEv : (∫ x in D.region, (s.v x)^(p+1)) ≤ E0/p := by
    apply (le_div_iff₀ hp0).mpr
    rw [← hi.2.1]
    simpa only [mul_comm] using hE
  have hEu : (∫ x in D.region, (s.u x)^(q+1)) ≤ E0/p :=
    hi.2.2 ▸ hEv
  exact hbound s hp hpq hEu hEv

theorem sequence_consequences (D : Domain)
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
  obtain ⟨C,hC,hbound⟩ := growth_from_cross_energy D hE0
  have hb (n : ℕ) := hbound (s n) (hp2 n) (hpq n) (hE n)
  have hM : ∀ᶠ n in atTop, peak D (s n).u ≤ C :=
    Eventually.of_forall (fun n => (hb n).1)
  have hN : ∀ᶠ n in atTop,
      peak D (s n).v ≤ C*(1+Real.log ((q n+1)/(p n+1))/p n) :=
    Eventually.of_forall (fun n => (hb n).2)
  refine ⟨?_,?_,?_⟩
  · intro hp hq hr
    exact peak_limit D s hp hq hr hC hN
  · exact diverging_peak_forces_budget (by linarith : 0 < C) hN
  · intro hO
    exact peaks_bounded_of_bigO_budget (by linarith : 0 ≤ C)
      (Eventually.of_forall (fun n => by linarith [hp2 n] : ∀ n, 0 < p n)) hM hN hO

/-- Proposition 2.2 under its original hypotheses, including all three sequence conclusions. -/
theorem proposition_2_2 (D : Domain)
    {E0 : ℝ} (hE0 : 0 < E0) :
    ∃ C : ℝ, 1 ≤ C ∧
      (∀ {p q : ℝ} (s : Solution D p q), 2 ≤ p → p ≤ q →
        p*(∫ x in D.region, ⟪DeGiorgi.smoothGradField s.u x,
          DeGiorgi.smoothGradField s.v x⟫_ℝ) ≤ E0 →
        peak D s.u ≤ C ∧
          peak D s.v ≤ C*(1+Real.log ((q+1)/(p+1))/p)) ∧
      (∀ {p q : ℕ → ℝ} (s : ∀ n, Solution D (p n) (q n)),
        (∀ n, 2 ≤ p n) → (∀ n, p n ≤ q n) →
        (∀ n, p n*(∫ x in D.region,
          ⟪DeGiorgi.smoothGradField (s n).u x,
            DeGiorgi.smoothGradField (s n).v x⟫_ℝ) ≤ E0) →
        (Tendsto p atTop atTop → Tendsto q atTop atTop →
          Tendsto (fun n => q n/p n) atTop atTop →
          Tendsto (fun n => peak D (s n).u) atTop (𝓝 1)) ∧
        (Tendsto (fun n => peak D (s n).v) atTop atTop →
          Tendsto (fun n => Real.log ((q n+1)/(p n+1))/p n) atTop atTop) ∧
        (Asymptotics.IsBigO atTop (fun n => Real.log ((q n+1)/(p n+1))) p →
          ∃ B : ℝ, 0 < B ∧ ∀ n,
            peak D (s n).u ≤ B ∧ peak D (s n).v ≤ B)) := by
  obtain ⟨C,hC,hbound⟩ := growth_from_cross_energy D hE0
  refine ⟨C,hC,hbound,?_⟩
  intro p q s hp2 hpq hE
  exact sequence_consequences D hE0 s hp2 hpq hE

end PlanarArxiv.Growth
