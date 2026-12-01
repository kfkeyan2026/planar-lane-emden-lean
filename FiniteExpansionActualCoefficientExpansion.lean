import FiniteExpansionCoefficientBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

theorem finiteCoefficientMap_eq_power_named (p κ s : ℝ) (hp : 1 < p) (hq : 1 < κ*p) :
    let a := globalPowerSolution p (κ*p) s hp hq
    finiteCoefficientMap (1/p) κ s=((massA a,massB a),(tailC a,tailD a)) := by
  have hp' : 1 < 1/(1/p) := by simpa using hp
  have hq' : 1 < κ/(1/p) := by simpa [div_div] using hq
  have htransport (x y : ℝ) (hx : x=p) (hy : y=κ*p) (hx1 : 1<x) (hy1 : 1<y) :
      ((massA (globalPowerSolution x y s hx1 hy1),massB (globalPowerSolution x y s hx1 hy1)),
       (tailC (globalPowerSolution x y s hx1 hy1),tailD (globalPowerSolution x y s hx1 hy1)))=
      ((massA (globalPowerSolution p (κ*p) s hp hq),massB (globalPowerSolution p (κ*p) s hp hq)),
       (tailC (globalPowerSolution p (κ*p) s hp hq),tailD (globalPowerSolution p (κ*p) s hp hq))) := by
    subst x
    subst y
    rfl
  exact (finiteCoefficientMap_eq_named (1/p) κ s hp' hq').trans
    (htransport _ _ (by simp) (by simp) hp' hq')

/-- Original p-parameter form for the actual constructed global IVP solution.
The four literal integrals are integrable and give the named mass/tail tuple;
the first-order expansion and its actual s derivative have common O(p^-2)
constants throughout both compact parameter intervals. -/
theorem finite_expansion_actual_coefficient_C1 {k₀ k₁ m : ℝ}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hm : 2 < m)
    (hmUpper : m < min (2*(1+k₀)) (2*(1+1/k₁))) :
    ∃ l u P C D : ℝ, ExpansionParameterInterval k₀ k₁ m l u ∧
      0 < P ∧ 0 < C ∧ 0 < D ∧ ∀ p κ s : ℝ,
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
  obtain ⟨l,u,hJ⟩ := expansion_parameter_interval_exists hk₀ hk hm
    (lt_min_iff.mp hmUpper).1 (lt_min_iff.mp hmUpper).2
  obtain ⟨δ,C,D,hδ,hC,hD,hbound⟩ := hJ.uniform_coefficient_C1_expansion hk₀
  obtain ⟨P,hP,hcut⟩ := expansion_uniform_power_cutoff hk₀ hδ l
  refine ⟨l,u,P,C,D,hJ,hP,hC,hD,?_⟩
  intro p κ s hp hκ hs
  obtain ⟨hp1,hq1,hrho,_hrhoq,hstart⟩ := hcut p κ s hp hκ.1 hs.1
  let a := globalPowerSolution p (κ*p) s hp1 hq1
  have htail := a.exact_logarithmic_tail (zero_lt_one.trans hp1) (zero_lt_one.trans hq1) hstart
  have hρ0 : 0 < 1/p := one_div_pos.mpr (zero_lt_one.trans hp1)
  obtain ⟨_hp',_hq',hfd,hR,hL⟩ := hbound κ hκ s hs (1/p) ⟨hρ0,hrho⟩
  refine ⟨hp1,hq1,fun other => power_solution_unique hp1 hq1 a other,
    htail.1,htail.2.1,htail.2.2.1,htail.2.2.2.1,?_,hfd,hR,hL⟩
  exact finiteCoefficientMap_eq_power_named p κ s hp1 hq1

end RadialPower

#print axioms RadialPower.finiteCoefficientMap_eq_power_named
#print axioms RadialPower.finite_expansion_actual_coefficient_C1

