import FiniteExpansionUniformFamily

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set PlanarRadial RadialShooting
noncomputable section

namespace RadialPower

theorem ExpansionParameterInterval.larger_exponent {k₀ k₁ m l u : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) :
    ∃ m' : ℝ, m < m' ∧ ExpansionParameterInterval k₀ k₁ m' l u := by
  let A := shootingMassA globalSolution u
  let B := shootingMassB globalSolution l
  let m' := (m+min A B)/2
  have hmin : m < min A B := lt_min hJ.marginA hJ.marginB
  have hm' : m < m' := by dsimp [m']; linarith
  have hmA : m' < A := by dsimp [m']; linarith [min_le_left A B]
  have hmB : m' < B := by dsimp [m']; linarith [min_le_right A B]
  exact ⟨m',hm',⟨hJ.ordered,hJ.compact,hJ.finite,hJ.contains,hmA,hmB⟩⟩

/-- Nonvacuous original-ratio form: for every sufficiently large p, an
actual constructed unique IVP solution satisfies the uniform bounds. -/
theorem finite_expansion_constructed_uniform_bounds {k₀ k₁ m : ℝ}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hm : 2 < m)
    (hmUpper : m < min (2*(1+k₀)) (2*(1+1/k₁))) :
    ∃ l u P C K : ℝ, ExpansionParameterInterval k₀ k₁ m l u ∧
      0 < P ∧ 0 < C ∧ 0 < K ∧ ∀ p k s : ℝ,
      P ≤ p → k ∈ Icc k₀ k₁ → s ∈ Icc l u →
      ∃ a : PowerSolution p (k*p) s,
        (∀ other : PowerSolution p (k*p) s, ∀ r ≥ 0,
          a.u r=other.u r ∧ a.v r=other.v r) ∧
        (∀ r ≥ 0,
          powerSource p (a.v r)+powerSource (k*p) (a.u r) ≤ C*(1+r)^(-m) ∧
          |a.u r|+|a.v r| ≤ K*radialLogWeight r) := by
  obtain ⟨l,u,hJ⟩ := expansion_parameter_interval_exists hk₀ hk hm
    (lt_min_iff.mp hmUpper).1 (lt_min_iff.mp hmUpper).2
  obtain ⟨P,C,K,hP,hC,hK,hbound⟩ := hJ.uniform_bounds hk₀ hm
  refine ⟨l,u,P,C,K,hJ,hP,hC,hK,?_⟩
  intro p k s hp hkI hs
  obtain ⟨hp1,hq1,_hs,ha⟩ := hbound p k s hp hkI hs
  let a := globalPowerSolution p (k*p) s hp1 hq1
  exact ⟨a,fun other => power_solution_unique hp1 hq1 a other,ha a⟩

end RadialPower

#print axioms RadialPower.ExpansionParameterInterval.larger_exponent
#print axioms RadialPower.finite_expansion_constructed_uniform_bounds
