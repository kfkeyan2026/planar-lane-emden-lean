import FiniteExpansionUniformCutoff
import FinitePowerLogGrowth
import FinitePowerGlobalLogLimit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter PlanarRadial RadialShooting
open scoped Topology
noncomputable section

namespace RadialPower

theorem ExpansionParameterInterval.uniform_bounds {k₀ k₁ m l u : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hm : 2 < m) :
    ∃ P C K : ℝ, 0 < P ∧ 0 < C ∧ 0 < K ∧ ∀ p k s : ℝ,
      P ≤ p → k ∈ Icc k₀ k₁ → s ∈ Icc l u →
      1 < p ∧ 1 < k*p ∧ -(k*p) < s ∧
      (∀ a : PowerSolution p (k*p) s, ∀ r ≥ 0,
        powerSource p (a.v r)+powerSource (k*p) (a.u r) ≤ C*(1+r)^(-m) ∧
        |a.u r|+|a.v r| ≤ K*radialLogWeight r) := by
  obtain ⟨δ₁,C,hδ₁,hC,hdec⟩ := finite_power_uniform_source_decay globalSolution
    hJ.endpoints.1 hJ.endpoints.2 (show 0 ≤ m by linarith) hJ.marginA hJ.marginB
  obtain ⟨δ₂,K,hδ₂,hK,hgrow⟩ := finite_power_uniform_log_growth globalSolution
    hJ.endpoints.1 hJ.endpoints.2 hm hJ.marginA hJ.marginB
  obtain ⟨P,hP,hcut⟩ := expansion_uniform_power_cutoff hk₀ (lt_min hδ₁ hδ₂) l
  refine ⟨P,C,K,hP,hC,hK,?_⟩
  intro p k s hp hk hs
  obtain ⟨hp1,hq1,hpd,hqd,hsp⟩ := hcut p k s hp hk.1 hs.1
  refine ⟨hp1,hq1,hsp,?_⟩
  intro a r hr
  exact ⟨hdec p (k*p) s (zero_lt_one.trans hp1) (zero_lt_one.trans hq1)
      (hpd.trans (min_le_left _ _)) (hqd.trans (min_le_left _ _)) hs a r hr,
    hgrow p (k*p) s (zero_lt_one.trans hp1) (zero_lt_one.trans hq1)
      (hpd.trans (min_le_right _ _)) (hqd.trans (min_le_right _ _)) hs a r hr⟩

theorem ExpansionParameterInterval.uniform_global_log_limit {k₀ k₁ m l u : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hm : 2 < m)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℝ, 0 < P ∧ ∀ p k s : ℝ,
      P ≤ p → k ∈ Icc k₀ k₁ → s ∈ Icc l u →
      1 < p ∧ 1 < k*p ∧ -(k*p) < s ∧
      (∀ a : PowerSolution p (k*p) s,
        radialLogNorm (fun r => a.u r-(globalSolution s).u r)+
          radialLogNorm (fun r => a.v r-(globalSolution s).v r) ≤ ε) := by
  obtain ⟨δ,hδ,hlim⟩ := finite_power_global_log_limit globalSolution
    hJ.endpoints.1 hJ.endpoints.2 hm hJ.marginA hJ.marginB hε
  obtain ⟨P,hP,hcut⟩ := expansion_uniform_power_cutoff hk₀ hδ l
  refine ⟨P,hP,?_⟩
  intro p k s hp hk hs
  obtain ⟨hp1,hq1,hpd,hqd,hsp⟩ := hcut p k s hp hk.1 hs.1
  exact ⟨hp1,hq1,hsp,fun a => hlim p (k*p) s (zero_lt_one.trans hp1)
    (zero_lt_one.trans hq1) hpd hqd hs a⟩

/-- The interval and all endpoint mass margins are constructed from the
original compact kappa interval and the prescribed exponent m. -/
theorem finite_expansion_actual_uniform_family {k₀ k₁ m : ℝ}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hm : 2 < m)
    (hmA : m < 2*(1+k₀)) (hmB : m < 2*(1+1/k₁)) :
    ∃ l u : ℝ, ExpansionParameterInterval k₀ k₁ m l u ∧
      (∃ P C K : ℝ, 0 < P ∧ 0 < C ∧ 0 < K ∧ ∀ p k s : ℝ,
        P ≤ p → k ∈ Icc k₀ k₁ → s ∈ Icc l u →
        1 < p ∧ 1 < k*p ∧ -(k*p) < s ∧
        (∀ a : PowerSolution p (k*p) s, ∀ r ≥ 0,
          powerSource p (a.v r)+powerSource (k*p) (a.u r) ≤ C*(1+r)^(-m) ∧
          |a.u r|+|a.v r| ≤ K*radialLogWeight r)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ P : ℝ, 0 < P ∧ ∀ p k s : ℝ,
        P ≤ p → k ∈ Icc k₀ k₁ → s ∈ Icc l u →
        1 < p ∧ 1 < k*p ∧ -(k*p) < s ∧
        (∀ a : PowerSolution p (k*p) s,
          radialLogNorm (fun r => a.u r-(globalSolution s).u r)+
            radialLogNorm (fun r => a.v r-(globalSolution s).v r) ≤ ε)) := by
  obtain ⟨l,u,hJ⟩ := expansion_parameter_interval_exists hk₀ hk hm hmA hmB
  exact ⟨l,u,hJ,hJ.uniform_bounds hk₀ hm,fun _ hε => hJ.uniform_global_log_limit hk₀ hm hε⟩

end RadialPower

#print axioms RadialPower.ExpansionParameterInterval.uniform_bounds
#print axioms RadialPower.ExpansionParameterInterval.uniform_global_log_limit
#print axioms RadialPower.finite_expansion_actual_uniform_family
