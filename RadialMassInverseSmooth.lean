import RadialMassSmooth

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting

/-- The actual inverse mass-ratio parameter is C-infinity. Its equality
with the inverse-function-theorem local inverse follows from the proved
global injectivity and actual ratio identities. -/
theorem massRatioParameter_contDiffAt (family : ∀ s, Solution s) {k : ℝ} (hk : 0<k) :
    ContDiffAt ℝ ∞ (massRatioParameter family) k := by
  let a := massRatioParameter family k
  have ha := (massRatioParameter_spec family hk).1
  have hfa : shootingMassRatio family a=k := (massRatioParameter_spec family hk).2
  have hf := shooting_ratio_contDiffAt family ha
  have hd := shooting_ratio_derivative family ha
  have he := hd.1.differentiableAt.hasDerivAt.hasFDerivAt_equiv hd.2.ne
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hstrict := hf.hasStrictFDerivAt' he hn
  have hleft : ∀ᶠ s in 𝓝 a, massRatioParameter family (shootingMassRatio family s)=s := by
    filter_upwards [(finite_mass_parameters_isOpen family).mem_nhds ha] with s hs
    exact (massRatioParameter_unique family (shooting_ratio_pos family hs) hs rfl).symm
  have hinv := hf.to_localInverse he hn
  have heq := hstrict.localInverse_unique hleft
  have hg : ContDiffAt ℝ ∞ (massRatioParameter family) (shootingMassRatio family a) :=
    hinv.congr_of_eventuallyEq heq
  rwa [hfa] at hg

theorem massRatioParameter_contDiffOn (family : ∀ s, Solution s) :
    ContDiffOn ℝ ∞ (massRatioParameter family) (Ioi 0) :=
  fun _ hk => (massRatioParameter_contDiffAt family hk).contDiffWithinAt

end RadialShooting

#print axioms RadialShooting.massRatioParameter_contDiffAt
