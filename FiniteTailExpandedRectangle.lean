import FiniteTailSourceCompact

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Filter RadialShooting
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

/-- Strict mass margins persist when the already chosen central interval
is enlarged at both ends. The original J is retained as a strict subset. -/
theorem ExpansionParameterInterval.enlarge_central_interval
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u) :
    ∃ L U : ℝ, L < l ∧ u < U ∧ ExpansionParameterInterval k₀ k₁ m L U := by
  have hl := hJ.endpoints.1
  have hu := hJ.endpoints.2
  have hleft : ∀ᶠ x in 𝓝 l,
      x ∈ finiteMassParameters globalSolution ∧ m < shootingMassB globalSolution x :=
    Filter.Eventually.and ((finite_mass_parameters_isOpen globalSolution).mem_nhds hl)
      ((shooting_masses_continuousAt globalSolution hl).2.eventually (Ioi_mem_nhds hJ.marginB))
  have hright : ∀ᶠ x in 𝓝 u,
      x ∈ finiteMassParameters globalSolution ∧ m < shootingMassA globalSolution x :=
    Filter.Eventually.and ((finite_mass_parameters_isOpen globalSolution).mem_nhds hu)
      ((shooting_masses_continuousAt globalSolution hu).1.eventually (Ioi_mem_nhds hJ.marginA))
  obtain ⟨ε,hε,hleft⟩ := Metric.eventually_nhds_iff.mp hleft
  obtain ⟨η,hη,hright⟩ := Metric.eventually_nhds_iff.mp hright
  have hL := hleft (y := l-ε/2) (by rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith,by linarith⟩)
  have hU := hright (y := u+η/2) (by rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith,by linarith⟩)
  refine ⟨l-ε/2,u+η/2,by linarith,by linarith,?_⟩
  refine ⟨by linarith [hJ.ordered],isCompact_Icc,
    (finite_mass_parameters_ordConnected globalSolution).out hL.1 hU.1,?_,hU.2,hL.2⟩
  intro κ hκ
  have hc := hJ.contains κ hκ
  exact ⟨by linarith [hc.1],by linarith [hc.2]⟩

/-- The entire original compact parameter rectangle lies strictly inside
a larger admissible rectangle, including both central and ratio endpoints. -/
theorem ExpansionParameterInterval.enlarge_rectangle
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) :
    ∃ a b L U : ℝ, 0 < a ∧ a < k₀ ∧ k₁ < b ∧ L < l ∧ u < U ∧
      ExpansionParameterInterval a b m L U := by
  obtain ⟨L,U,hLl,huU,hI⟩ := hJ.enlarge_central_interval
  have hk₁ : 0 < k₁ := hk₀.trans_le hk
  have hleft : ∀ᶠ x in 𝓝 k₀, 0 < x ∧ massRatioParameter globalSolution x ∈ Ioo L U :=
    Filter.Eventually.and (Ioi_mem_nhds hk₀) ((massRatioParameter_continuousAt globalSolution hk₀).eventually
      (isOpen_Ioo.mem_nhds (hI.contains k₀ ⟨le_rfl,hk⟩)))
  have hright : ∀ᶠ x in 𝓝 k₁, 0 < x ∧ massRatioParameter globalSolution x ∈ Ioo L U :=
    Filter.Eventually.and (Ioi_mem_nhds hk₁) ((massRatioParameter_continuousAt globalSolution hk₁).eventually
      (isOpen_Ioo.mem_nhds (hI.contains k₁ ⟨hk,le_rfl⟩)))
  obtain ⟨ε,hε,hleft⟩ := Metric.eventually_nhds_iff.mp hleft
  obtain ⟨η,hη,hright⟩ := Metric.eventually_nhds_iff.mp hright
  let a := k₀-ε/2
  let b := k₁+η/2
  have hα := hleft (y := a) (by dsimp [a]; rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith,by linarith⟩)
  have hβ := hright (y := b) (by dsimp [b]; rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith,by linarith⟩)
  refine ⟨a,b,L,U,hα.1,by dsimp [a]; linarith,by dsimp [b]; linarith,hLl,huU,?_⟩
  refine ⟨hI.ordered,hI.compact,hI.finite,?_,hI.marginA,hI.marginB⟩
  intro κ hκ
  have hkpos : 0 < κ := hα.1.trans_le hκ.1
  have hlow := (massRatioParameter_strictAnti globalSolution).antitoneOn hkpos hβ.1 hκ.2
  have hhigh := (massRatioParameter_strictAnti globalSolution).antitoneOn hα.1 hkpos hκ.1
  exact ⟨hβ.2.1.trans_le hlow,hhigh.trans_lt hα.2.2⟩

end RadialPower

#print axioms RadialPower.ExpansionParameterInterval.enlarge_central_interval
#print axioms RadialPower.ExpansionParameterInterval.enlarge_rectangle
