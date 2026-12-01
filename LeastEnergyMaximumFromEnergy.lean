import PDEEnergyOriginalStatement
import LeastEnergyAttainedIdentification

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology
namespace PlanarPDE.LeastEnergy
open Actual EnergyGrowth RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

theorem solutionEnergy_exchange {D : Domain} {p q : ℝ} (u : Solution D p q) :
    solutionEnergy u.exchange = solutionEnergy u := by
  unfold solutionEnergy
  apply integral_congr_ae
  filter_upwards with x
  exact real_inner_comm _ _

/-- A bound by the smaller exponent supplies both true PDE peak estimates,
with the same constant for both exponent orderings. -/
theorem minimum_energy_ordered_peak_bounds (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    {E0 : ℝ} (hE0 : 0 < E0) :
    ∃C : ℝ, 1 ≤ C ∧ ∀ {p q : ℝ} (u : Solution D p q),
      2 ≤ p → 2 ≤ q → (min p q)*solutionEnergy u ≤ E0 →
      (p ≤ q → peak D u.u ≤ C ∧
        peak D u.v ≤ C*(1+Real.log ((q+1)/(p+1))/p)) ∧
      (q ≤ p → peak D u.v ≤ C ∧
        peak D u.u ≤ C*(1+Real.log ((p+1)/(q+1))/q)) := by
  obtain ⟨C,hC,hbound,_⟩ := original_pde_energy_maximum_growth D hg hE0
  refine ⟨C,hC,?_⟩
  intro p q u hp hq hE
  constructor
  · intro hpq
    apply hbound u hp hpq
    simpa only [min_eq_left hpq,solutionEnergy] using hE
  · intro hqp
    apply hbound u.exchange hq hqp
    have he : q*solutionEnergy u.exchange ≤ E0 := by
      rw [solutionEnergy_exchange]
      simpa only [min_eq_right hqp] using hE
    exact he

/-- The ordered logarithmic budget is controlled by log of the larger
exponent. This permits arbitrary changes of exponent ordering along a path. -/
theorem ordered_ratio_log_le_max {p q : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hpq : p ≤ q) : Real.log ((q+1)/(p+1)) ≤ Real.log (max p q) := by
  rw [max_eq_right hpq]
  apply Real.log_le_log (by positivity)
  apply (div_le_iff₀ (by linarith : 0 < p+1)).mpr
  nlinarith

theorem two_order_peak_envelope {D : Domain} {p q C : ℝ}
    (u : Solution D p q) (hp : 2 ≤ p) (hq : 2 ≤ q) (hC : 0 ≤ C)
    (hordered :
      (p ≤ q → peak D u.u ≤ C ∧ peak D u.v ≤ C*(1+Real.log ((q+1)/(p+1))/p)) ∧
      (q ≤ p → peak D u.v ≤ C ∧ peak D u.u ≤ C*(1+Real.log ((p+1)/(q+1))/q))) :
    max (peak D u.u) (peak D u.v) ≤
      C*(1+Real.log (max p q)/(min p q)) := by
  have hl : 0 ≤ Real.log (max p q)/(min p q) := by
    apply div_nonneg (Real.log_nonneg
      ((show 1 ≤ p by linarith).trans (le_max_left p q)))
    exact le_trans (by norm_num) (le_min hp hq)
  have hbase : C ≤ C*(1+Real.log (max p q)/(min p q)) := by nlinarith
  rcases le_total p q with hpq | hqp
  · have hh := hordered.1 hpq
    have hb : C*(1+Real.log ((q+1)/(p+1))/p) ≤
        C*(1+Real.log (max p q)/(min p q)) := by
      rw [min_eq_left hpq]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (le_refl 1) (div_le_div_of_nonneg_right
          (ordered_ratio_log_le_max hp hq hpq) (by linarith : 0 ≤ p))) hC
    exact max_le (hh.1.trans hbase) (hh.2.trans hb)
  · have hh := hordered.2 hqp
    have hb : C*(1+Real.log ((p+1)/(q+1))/q) ≤
        C*(1+Real.log (max p q)/(min p q)) := by
      rw [min_eq_right hqp]
      have he := ordered_ratio_log_le_max hq hp hqp
      rw [max_comm q p] at he
      exact mul_le_mul_of_nonneg_left
        (add_le_add (le_refl 1) (div_le_div_of_nonneg_right he (by linarith : 0 ≤ q))) hC
    exact max_le (hh.2.trans hb) (hh.1.trans hbase)

/-- All sequence consequences use the same actual solutions and a uniform
minimum-exponent energy bound. Neither endpoint assumes the other peak is
bounded, and the big-O clause does not impose a fixed exponent ordering. -/
theorem minimum_energy_peak_sequence_consequences (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    {E0 : ℝ} (hE0 : 0 < E0) {p q : ℕ → ℝ}
    (u : ∀n, Solution D (p n) (q n))
    (hp : ∀n, 2 ≤ p n) (hq : ∀n, 2 ≤ q n)
    (hE : ∀n, (min (p n) (q n))*solutionEnergy (u n) ≤ E0) :
    (Asymptotics.IsBigO atTop (fun n => Real.log (max (p n) (q n)))
      (fun n => min (p n) (q n)) →
      ∃B : ℝ, 0 < B ∧ ∀n, peak D (u n).u ≤ B ∧ peak D (u n).v ≤ B) ∧
    (Tendsto p atTop atTop → Tendsto q atTop atTop →
      Tendsto (fun n => q n/p n) atTop atTop →
      Tendsto (fun n => peak D (u n).u) atTop (𝓝 1)) ∧
    (Tendsto p atTop atTop → Tendsto q atTop atTop →
      Tendsto (fun n => q n/p n) atTop (𝓝 0) →
      Tendsto (fun n => peak D (u n).v) atTop (𝓝 1)) := by
  obtain ⟨C,hC,hbound⟩ := minimum_energy_ordered_peak_bounds D hg hE0
  have hb (n : ℕ) := hbound (u n) (hp n) (hq n) (hE n)
  refine ⟨?_,?_,?_⟩
  · intro hO
    have hmax : ∀ᶠ n in atTop, max (peak D (u n).u) (peak D (u n).v) ≤
        C*(1+Real.log (max (p n) (q n))/(min (p n) (q n))) :=
      Eventually.of_forall (fun n => two_order_peak_envelope (u n) (hp n) (hq n)
        (by linarith) (hb n))
    obtain ⟨B,hB,hBB⟩ := peaks_bounded_of_bigO_budget (M := fun _ => 0)
      (by linarith : 0 ≤ C)
      (Eventually.of_forall (fun n => by have hh := le_min (hp n) (hq n); linarith))
      (Eventually.of_forall (fun _ => by linarith : ∀n : ℕ, (0 : ℝ) ≤ C)) hmax hO
    exact ⟨B,hB,fun n => ⟨(le_max_left _ _).trans (hBB n).2,
      (le_max_right _ _).trans (hBB n).2⟩⟩
  · intro hpt hqt hr
    apply first_peak_tendsto_one_from_growth D hg u hpt hqt hr hC
    filter_upwards [hr.eventually_ge_atTop 1] with n hn
    exact ((hb n).1 ((one_le_div (by linarith [hp n] : 0 < p n)).mp hn)).2
  · intro hpt hqt hr
    have hri := inverse_ratio_tendsto_atTop_of_ratio_zero hpt hqt hr
    apply first_peak_tendsto_one_from_growth D hg (fun n => (u n).exchange) hqt hpt hri hC
    filter_upwards [hri.eventually_ge_atTop 1] with n hn
    exact ((hb n).2 ((one_le_div (by linarith [hq n] : 0 < q n)).mp hn)).2

end PlanarPDE.LeastEnergy
