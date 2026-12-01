import LeastEnergyOriginalExistence

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarPDE.LeastEnergy
open Actual GreenQuotient
  RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- Original least-energy proposition, with one constant before every real
exponent pair and every solution, and no restriction on the exponent ratio. -/
theorem original_least_energy_all_exponents (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C4GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region) :
    ∃ C : ℝ, 0 < C ∧
      (∀ p q : ℝ, ∀ hp : 2 ≤ p, ∀ hq : 2 ≤ q,
        ∃ w : Solution D p q, IsLeastEnergy w ∧
          solutionEnergy w = quotientEnergy D hg p q hp hq) ∧
      (∀ p q : ℝ, ∀ _hp : 2 ≤ p, ∀ _hq : 2 ≤ q, ∀ w : Solution D p q,
        solutionEnergy w = (∫ x in D.region, (w.u x)^(q+1)) ∧
        solutionEnergy w = (∫ x in D.region, (w.v x)^(p+1)) ∧
        8*Real.pi*Real.exp 1-C*Real.log (min p q)/(min p q) ≤
          (2*p*q/(p+q))*solutionEnergy w) ∧
      (∀ p q : ℝ, ∀ _hp : 2 ≤ p, ∀ _hq : 2 ≤ q, ∀ w : Solution D p q,
        IsLeastEnergy w → (min p q)*solutionEnergy w ≤ C ∧
          |(2*p*q/(p+q))*solutionEnergy w-8*Real.pi*Real.exp 1| ≤
            C*Real.log (min p q)/(min p q)) ∧
      (∀ p q : ℕ → ℝ, ∀ _hp : ∀ n, 2 ≤ p n, ∀ _hq : ∀ n, 2 ≤ q n,
        Tendsto p atTop atTop → Tendsto q atTop atTop →
        ∀ w : ∀ n, Solution D (p n) (q n),
          ((8*Real.pi*Real.exp 1 : ℝ) : EReal) ≤
            liminf (fun n => (((2*p n*q n/(p n+q n))*solutionEnergy (w n) : ℝ) : EReal)) atTop) ∧
      (∀ p q : ℕ → ℝ, ∀ _hp : ∀ n, 2 ≤ p n, ∀ _hq : ∀ n, 2 ≤ q n,
        Tendsto p atTop atTop → Tendsto q atTop atTop →
        ∀ w : ∀ n, Solution D (p n) (q n), (∀ n, IsLeastEnergy (w n)) →
          Tendsto (fun n => (2*p n*q n/(p n+q n))*solutionEnergy (w n))
            atTop (𝓝 (8*Real.pi*Real.exp 1))) := by
  obtain ⟨C0,hC0,hall⟩ := all_positive_energy_quantitative D hg
  obtain ⟨C1,hC1,hmin⟩ := solution_energy_quantitative_of_quotient D hg
  refine ⟨C0+C1,by positivity,?_,?_,?_,?_,?_⟩
  · intro p q hp hq
    obtain ⟨w,he,hw,_⟩ := actual_least_solution_exists D hg hconn p q hp hq
    exact ⟨w,hw,he⟩
  · intro p q hp hq w
    obtain ⟨_,_,_,hEv,hvu⟩ := EnergyGrowth.classical_solution_energy_identity D hg
      (by linarith : 1 < p) (by linarith : 1 < q) w
    refine ⟨hEv.trans hvu,hEv,?_⟩
    have hh := hall p q hp hq w
    have hr := (log_minimum_rate_bounds (le_min hp hq)).1
    have hrate : C0*Real.log (min p q)/(min p q) ≤
        (C0+C1)*Real.log (min p q)/(min p q) := by
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_right
        (show C0 ≤ C0+C1 by linarith) hr
    linarith
  · intro p q hp hq w hw
    obtain ⟨hb,he⟩ := hmin p q hp hq w (actual_least_energy_eq_quotient D hg hconn hp hq w hw)
    refine ⟨hb.trans (by linarith),he.trans ?_⟩
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_right
      (show C1 ≤ C0+C1 by linarith) (log_minimum_rate_bounds (le_min hp hq)).1
  · intro p q hp hq hpt hqt w
    exact all_positive_energy_liminf D hg hp hq hpt hqt w
  · intro p q hp hq hpt hqt w hw
    have he := actual_quotient_energy_tendsto D hg hp hq hpt hqt
    apply he.congr
    intro n
    rw [actual_least_energy_eq_quotient D hg hconn (hp n) (hq n) (w n) (hw n)]

end PlanarPDE.LeastEnergy
