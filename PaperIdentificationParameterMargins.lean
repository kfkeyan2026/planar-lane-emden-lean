import FiniteExpansionConstructedFamily

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set RadialShooting RadialPower
namespace PlanarArxiv.Multicore

theorem identification_parameter_margins {k₀ k₁ m l u:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hm:2 < m) :
    ∃m₀ γ:ℝ,m < m₀ ∧ 0<γ ∧ γ≤1 ∧ 2 < m-γ ∧
      ∀t∈Icc k₀ k₁,m₀<2*(1+t) ∧ m₀<2*(1+t⁻¹) := by
  obtain ⟨m₀,hmm,J⟩:=hJ.larger_exponent
  let γ:=min 1 ((m-2)/2)
  have hγ:0<γ:=lt_min zero_lt_one (by linarith)
  have hγm:γ≤(m-2)/2:=min_le_right _ _
  refine ⟨m₀,γ,hmm,hγ,min_le_left _ _,by linarith,?_⟩
  intro t ht
  have ht0:=hk₀.trans_le ht.1
  have hs:=(massRatioParameter_spec globalSolution ht0).1
  have hA:=(shooting_masses_strict globalSolution).1 hs hJ.endpoints.2 (hJ.contains t ht).2
  have hB:=(shooting_masses_strict globalSolution).2 hJ.endpoints.1 hs (hJ.contains t ht).1
  rw [(massRatioParameter_masses globalSolution ht0).1] at hA
  rw [(massRatioParameter_masses globalSolution ht0).2] at hB
  exact ⟨J.marginA.trans hA,by simpa only [one_div] using J.marginB.trans hB⟩

end PlanarArxiv.Multicore
