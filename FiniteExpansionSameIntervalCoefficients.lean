import FiniteExpansionFiniteCoefficientSmooth

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

/-- The original-p coefficient assertion on the already chosen interval J.
No new shooting interval is selected in this interface. -/
theorem ExpansionParameterInterval.uniform_actual_coefficient_C1_p
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) :
    ∃ P C D : ℝ, 0 < P ∧ 0 < C ∧ 0 < D ∧ ∀ p κ s : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → s ∈ Icc l u →
      ∃ hp : 1 < p, ∃ hq : 1 < κ*p,
      let a := globalPowerSolution p (κ*p) s hp hq
      (∀ other : PowerSolution p (κ*p) s, ∀ r ≥ 0,
        a.u r=other.u r ∧ a.v r=other.v r) ∧
      IntegrableOn (fun r => r*powerSource p (a.v r)) (Ioi 0) ∧
      IntegrableOn (fun r => r*powerSource (κ*p) (a.u r)) (Ioi 0) ∧
      IntegrableOn (fun r => r*Real.log r*powerSource p (a.v r)) (Ioi 0) ∧
      IntegrableOn (fun r => r*Real.log r*powerSource (κ*p) (a.u r)) (Ioi 0) ∧
      finiteCoefficientMap (1/p) κ s=((massA a,massB a),(tailC a,tailD a)) ∧
      DifferentiableAt ℝ (finiteCoefficientMap (1/p) κ) s ∧
      coefficientC1Remainder globalSolution (κ,s) (1/p) ≤ C*(1/p)^2 ∧
      coefficientC1Distance globalSolution (κ,s) (1/p) ≤ D*(1/p) := by
  obtain ⟨δ,C,D,hδ,hC,hD,hbound⟩ := hJ.uniform_coefficient_C1_expansion hk₀
  obtain ⟨P,hP,hcut⟩ := expansion_uniform_power_cutoff hk₀ hδ l
  refine ⟨P,C,D,hP,hC,hD,?_⟩
  intro p κ s hp hκ hs
  obtain ⟨hp1,hq1,hrho,_hrhoq,hstart⟩ := hcut p κ s hp hκ.1 hs.1
  let a := globalPowerSolution p (κ*p) s hp1 hq1
  have htail := a.exact_logarithmic_tail (zero_lt_one.trans hp1) (zero_lt_one.trans hq1) hstart
  have hρ0 : 0 < 1/p := one_div_pos.mpr (zero_lt_one.trans hp1)
  obtain ⟨_hp',_hq',hfd,hR,hL⟩ := hbound κ hκ s hs (1/p) ⟨hρ0,hrho⟩
  exact ⟨hp1,hq1,fun other => power_solution_unique hp1 hq1 a other,
    htail.1,htail.2.1,htail.2.2.1,htail.2.2.2.1,
    finiteCoefficientMap_eq_power_named p κ s hp1 hq1,hfd,hR,hL⟩

end RadialPower

#print axioms RadialPower.ExpansionParameterInterval.uniform_actual_coefficient_C1_p
