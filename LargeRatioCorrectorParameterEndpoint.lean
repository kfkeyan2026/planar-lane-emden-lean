import RadialMassInverseSmooth

set_option autoImplicit false
set_option maxHeartbeats 10000000

noncomputable section

open Set Filter MeasureTheory PlanarRadial
open scoped Topology

namespace RadialShooting.LargeRatioCorrector

theorem actual_mass_ratio_parameter_atTop (family : ∀ s : ℝ, Solution s) :
    Tendsto (massRatioParameter family) atTop (𝓝 (-shootingEndpoint family)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let S : ℝ := shootingEndpoint family
  have hS : 0 < S := (finite_mass_parameters_interval family).1
  let d : ℝ := min S (ε / 2)
  have hd : 0 < d := lt_min hS (by linarith)
  have hdS : d ≤ S := min_le_left _ _
  have hdε : d ≤ ε / 2 := min_le_right _ _
  let t : ℝ := -S + d
  have htleft : -S < t := by
    dsimp [t]
    linarith
  have htright : t < S := by
    dsimp [t]
    linarith
  have htε : t < -S + ε := by
    dsimp [t]
    linarith
  have ht : t ∈ finiteMassParameters family := by
    rw [(finite_mass_parameters_interval family).2]
    exact ⟨htleft, htright⟩
  let k₀ : ℝ := shootingMassRatio family t
  have hk₀ : 0 < k₀ := shooting_ratio_pos family ht
  have hinv : t = massRatioParameter family k₀ :=
    massRatioParameter_unique family hk₀ ht rfl
  filter_upwards [eventually_ge_atTop (max 1 k₀)] with k hk
  have hkpos : 0 < k := by
    have h : (1 : ℝ) ≤ k := (le_max_left _ _).trans hk
    linarith
  have hk₀k : k₀ ≤ k := (le_max_right _ _).trans hk
  have hupper : massRatioParameter family k ≤ t := by
    have h := (massRatioParameter_strictAnti family).antitoneOn
      hk₀ hkpos hk₀k
    rw [← hinv] at h
    exact h
  have hs := (massRatioParameter_spec family hkpos).1
  rw [(finite_mass_parameters_interval family).2] at hs
  have hlower : -S < massRatioParameter family k := hs.1
  rw [Real.dist_eq]
  apply abs_lt.mpr
  constructor <;> dsimp [S] at * <;> linarith

theorem actual_mass_ratio_parameter_atZero (family : ∀ s : ℝ, Solution s) :
    Tendsto (massRatioParameter family) (𝓝[>] 0) (𝓝 (shootingEndpoint family)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let S : ℝ := shootingEndpoint family
  have hS : 0 < S := (finite_mass_parameters_interval family).1
  let d : ℝ := min S (ε / 2)
  have hd : 0 < d := lt_min hS (by linarith)
  have hdS : d ≤ S := min_le_left _ _
  have hdε : d ≤ ε / 2 := min_le_right _ _
  let t : ℝ := S - d
  have htleft : -S < t := by
    dsimp [t]
    linarith
  have htright : t < S := by
    dsimp [t]
    linarith
  have htε : S - ε < t := by
    dsimp [t]
    linarith
  have ht : t ∈ finiteMassParameters family := by
    rw [(finite_mass_parameters_interval family).2]
    exact ⟨htleft, htright⟩
  let k₀ : ℝ := shootingMassRatio family t
  have hk₀ : 0 < k₀ := shooting_ratio_pos family ht
  have hinv : t = massRatioParameter family k₀ :=
    massRatioParameter_unique family hk₀ ht rfl
  have hevent : ∀ᶠ k : ℝ in 𝓝[>] 0, k < k₀ :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hk₀)
  filter_upwards [self_mem_nhdsWithin, hevent] with k hkpos hkk₀
  have hk : 0 < k := hkpos
  have hlower : t < massRatioParameter family k := by
    have h := massRatioParameter_strictAnti family hk hk₀ hkk₀
    rw [← hinv] at h
    exact h
  have hs := (massRatioParameter_spec family hk).1
  rw [(finite_mass_parameters_interval family).2] at hs
  have hupper : massRatioParameter family k < S := hs.2
  rw [Real.dist_eq]
  apply abs_lt.mpr
  constructor <;> dsimp [S] at * <;> linarith

end RadialShooting.LargeRatioCorrector
