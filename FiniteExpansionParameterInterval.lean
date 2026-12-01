import RadialMassRatioDerivative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter RadialShooting
open scoped Topology
noncomputable section

namespace RadialPower

/-- A compact shooting interval with the prescribed strict mass margin.
Every field refers to the constructed entire solution family. -/
structure ExpansionParameterInterval (k₀ k₁ m l u : ℝ) : Prop where
  ordered : l < u
  compact : IsCompact (Icc l u)
  finite : Icc l u ⊆ finiteMassParameters globalSolution
  contains : ∀ k ∈ Icc k₀ k₁, massRatioParameter globalSolution k ∈ Ioo l u
  marginA : m < shootingMassA globalSolution u
  marginB : m < shootingMassB globalSolution l

theorem expansion_parameter_interval_exists {k₀ k₁ m : ℝ}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hm : 2 < m)
    (hmA : m < 2*(1+k₀)) (hmB : m < 2*(1+1/k₁)) :
    ∃ l u : ℝ, ExpansionParameterInterval k₀ k₁ m l u := by
  have hk₁ : 0 < k₁ := hk₀.trans_le hk
  let a : ℝ := (k₀+(m/2-1))/2
  let b : ℝ := (k₁+2/(m-2))/2
  have ha : 0 < a := by dsimp [a]; linarith
  have hak : a < k₀ := by dsimp [a]; linarith
  have ham : m < 2*(1+a) := by dsimp [a]; linarith
  have ht : (m/2-1)*k₁ < 1 :=
    (lt_div_iff₀ hk₁).mp (by linarith : m/2-1 < 1/k₁)
  have hkcap : k₁ < 2/(m-2) :=
    (lt_div_iff₀ (by linarith : 0 < m-2)).mpr (by nlinarith)
  have hkb : k₁ < b := by dsimp [b]; linarith
  have hb : 0 < b := hk₁.trans hkb
  have hbcap : b < 2/(m-2) := by dsimp [b]; linarith
  have hprod : b*(m-2) < 2 := (lt_div_iff₀ (by linarith : 0 < m-2)).mp hbcap
  have hmb : m < 2*(1+1/b) := by
    have hh : m/2-1 < 1/b := (lt_div_iff₀ hb).mpr (by nlinarith)
    linarith
  let l := massRatioParameter globalSolution b
  let u := massRatioParameter globalSolution a
  have hl : l ∈ finiteMassParameters globalSolution := (massRatioParameter_spec globalSolution hb).1
  have hu : u ∈ finiteMassParameters globalSolution := (massRatioParameter_spec globalSolution ha).1
  have hlu : l < u := massRatioParameter_strictAnti globalSolution ha hb (by linarith)
  refine ⟨l,u,⟨hlu,isCompact_Icc,?_,?_,?_,?_⟩⟩
  · exact (finite_mass_parameters_ordConnected globalSolution).out hl hu
  · intro k hkI
    have hkpos : 0 < k := hk₀.trans_le hkI.1
    exact ⟨massRatioParameter_strictAnti globalSolution hkpos hb (by linarith [hkI.2]),
      massRatioParameter_strictAnti globalSolution ha hkpos (by linarith [hkI.1])⟩
  · change m < shootingMassA globalSolution (massRatioParameter globalSolution a)
    rw [(massRatioParameter_masses globalSolution ha).1]
    exact ham
  · change m < shootingMassB globalSolution (massRatioParameter globalSolution b)
    rw [(massRatioParameter_masses globalSolution hb).2]
    exact hmb

theorem ExpansionParameterInterval.endpoints {k₀ k₁ m l u : ℝ}
    (h : ExpansionParameterInterval k₀ k₁ m l u) :
    FiniteMass (globalSolution l) ∧ FiniteMass (globalSolution u) :=
  ⟨h.finite ⟨le_rfl,h.ordered.le⟩,h.finite ⟨h.ordered.le,le_rfl⟩⟩

end RadialPower

#print axioms RadialPower.expansion_parameter_interval_exists
#print axioms RadialPower.ExpansionParameterInterval.endpoints
