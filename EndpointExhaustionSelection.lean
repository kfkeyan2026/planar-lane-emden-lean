import EndpointExhaustionDatum
import EndpointExhaustionScheduler

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators
namespace RadialPower.ReducedEquations
open ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

structure EndpointExhaustionSupply {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x) (ξstar : Fin N → E) where
  growth : ℝ → ℝ
  growth_monotone : Monotone growth
  growth_unbounded : Tendsto growth atTop atTop
  P : ℝ
  hP : 0 < P
  growth_bounds : ∀ p, P ≤ p → 1 ≤ growth p ∧ growth p ≤ Real.sqrt p
  data : (p : ℝ) → P ≤ p → (κ : Icc (1/growth p) (growth p)) →
    EndpointPositiveDatum Ω N p κ
  scalar_uniform : ∀ ε > 0, ∃ Q : ℝ, P ≤ Q ∧ ∀ p hp, Q ≤ p →
    ∀ κ, EndpointScalarAccuracy (data p hp κ) ξstar ε
  outer_uniform : ∀ r > 0, ∀ ε > 0, ∃ Q : ℝ, P ≤ Q ∧ ∀ p hp, Q ≤ p →
    ∀ κ, EndpointOuterAccuracy hΩ hb hg (data p hp κ) ξstar r ε
  measures_uniform : ∀ ε > 0, ∃ Q : ℝ, P ≤ Q ∧ ∀ p hp, Q ≤ p →
    ∀ κ, EndpointMeasureAccuracy (data p hp κ) ξstar ε

/-- Diagonal selection from actual data on each compact ratio interval.
All errors are attached to the same chosen datum at a given exponent and ratio. -/
theorem endpoint_exhaustion_of_compact_data {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x) (ξstar : Fin N → E)
    (hstage : ∀ n : ℕ, 2 ≤ n → ∃ T : ℝ, 0 < T ∧
      ∀ p : ℝ, T ≤ p → ∀ κ : Icc (1/(n : ℝ)) (n : ℝ),
        ∃ D : EndpointPositiveDatum Ω N p κ,
          EndpointScalarAccuracy D ξstar (1/(n : ℝ)) ∧
          EndpointOuterAccuracy hΩ hb hg D ξstar (1/(n : ℝ)) (1/(n : ℝ)) ∧
          EndpointMeasureAccuracy D ξstar (1/(n : ℝ))) :
    Nonempty (EndpointExhaustionSupply hΩ hb hg ξstar) := by
  classical
  let T : ℕ → ℝ := fun n => if hn : 2 ≤ n then (hstage n hn).choose else 1
  have hT (n : ℕ) (hn : 2 ≤ n) :
      ∀ p : ℝ, T n ≤ p → ∀ κ : Icc (1/(n : ℝ)) (n : ℝ),
        ∃ D : EndpointPositiveDatum Ω N p κ,
          EndpointScalarAccuracy D ξstar (1/(n : ℝ)) ∧
          EndpointOuterAccuracy hΩ hb hg D ξstar (1/(n : ℝ)) (1/(n : ℝ)) ∧
          EndpointMeasureAccuracy D ξstar (1/(n : ℝ)) := by
    simpa only [T,dif_pos hn] using (hstage n hn).choose_spec.2
  obtain ⟨k,hkmono,hklim,P,hP,hkp⟩ := EndpointExhaustion.exists_exhaustion_schedule T
  have hex (p : ℝ) (hp : P ≤ p) (κ : Icc (1/(k p : ℝ)) (k p : ℝ)) :=
    hT (k p) (hkp p hp).1 p (hkp p hp).2.2 κ
  let D := fun p hp κ => (hex p hp κ).choose
  have hD (p : ℝ) (hp : P ≤ p) (κ : Icc (1/(k p : ℝ)) (k p : ℝ)) :
      EndpointScalarAccuracy (D p hp κ) ξstar (1/(k p : ℝ)) ∧
      EndpointOuterAccuracy hΩ hb hg (D p hp κ) ξstar (1/(k p : ℝ)) (1/(k p : ℝ)) ∧
      EndpointMeasureAccuracy (D p hp κ) ξstar (1/(k p : ℝ)) :=
    (hex p hp κ).choose_spec
  have hinv : Tendsto (fun p : ℝ => 1/(k p : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hklim
  refine ⟨{
    growth := fun p => (k p : ℝ)
    growth_monotone := fun p q hpq => by
      change (k p : ℝ) ≤ (k q : ℝ)
      exact_mod_cast hkmono hpq
    growth_unbounded := hklim
    P := P
    hP := hP
    growth_bounds := ?_
    data := D
    scalar_uniform := ?_
    outer_uniform := ?_
    measures_uniform := ?_
  }⟩
  · intro p hp
    have hh : (2 : ℝ) ≤ (k p : ℝ) := by exact_mod_cast (hkp p hp).1
    exact ⟨by linarith,Real.le_sqrt_of_sq_le (hkp p hp).2.1⟩
  · intro ε hε
    obtain ⟨Q,hQ⟩ := eventually_atTop.mp (hinv.eventually (gt_mem_nhds hε))
    refine ⟨max P Q,le_max_left _ _,?_⟩
    intro p hp hpQ κ
    have hsmall := hQ p ((le_max_right P Q).trans hpQ)
    obtain ⟨hc,hpeak,hscale⟩ := (hD p hp κ).1
    exact ⟨hc.trans hsmall,fun i => (hpeak i).trans hsmall,
      fun i => (hscale i).trans hsmall⟩
  · intro r hr ε hε
    obtain ⟨Q,hQ⟩ := eventually_atTop.mp
      (hinv.eventually (gt_mem_nhds (lt_min hr hε)))
    refine ⟨max P Q,le_max_left _ _,?_⟩
    intro p hp hpQ κ
    have hsmall := hQ p ((le_max_right P Q).trans hpQ)
    intro x hx hfar
    have hh := (hD p hp κ).2.1 x hx
      (fun i => (hsmall.trans_le (min_le_left r ε)).le.trans (hfar i))
    exact ⟨hh.1,hh.2.1,fun n hn => (hh.2.2 n hn).trans
      (hsmall.trans_le (min_le_right r ε))⟩
  · intro ε hε
    obtain ⟨Q,hQ⟩ := eventually_atTop.mp (hinv.eventually (gt_mem_nhds hε))
    refine ⟨max P Q,le_max_left _ _,?_⟩
    intro p hp hpQ κ f hf j
    exact ((hD p hp κ).2.2 f hf j).trans (hQ p ((le_max_right P Q).trans hpQ))

end RadialPower.ReducedEquations
