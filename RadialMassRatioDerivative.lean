import RadialMassDerivative
import RadialMassRatioBijection
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Analysis.Calculus.Deriv.Inverse

set_option autoImplicit false
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
noncomputable section

namespace RadialShooting

/-- The actual ratio has the printed quotient derivative, strictly negative
at every finite-mass parameter. -/
theorem shooting_ratio_derivative (family : ∀ s, Solution s) {s : ℝ}
    (hs : s ∈ finiteMassParameters family) :
    HasDerivAt (shootingMassRatio family)
      ((deriv (shootingMassA family) s*shootingMassB family s-
        shootingMassA family s*deriv (shootingMassB family) s)/(shootingMassB family s)^2) s ∧
      deriv (shootingMassRatio family) s < 0 := by
  have hm := shooting_masses_identity family hs
  have hA : 0 < shootingMassA family s := by linarith [hm.1]
  have hB : 0 < shootingMassB family s := by linarith [hm.2.1]
  have hd := shooting_masses_hasDerivAt family hs
  have ha : HasDerivAt (shootingMassA family) (deriv (shootingMassA family) s) s :=
    hd.1.differentiableAt.hasDerivAt
  have hb : HasDerivAt (shootingMassB family) (deriv (shootingMassB family) s) s :=
    hd.2.1.differentiableAt.hasDerivAt
  have hq : HasDerivAt (shootingMassRatio family)
      ((deriv (shootingMassA family) s*shootingMassB family s-
        shootingMassA family s*deriv (shootingMassB family) s)/(shootingMassB family s)^2) s :=
    ha.div hb hB.ne'
  have hsign := (shooting_mass_derivatives family hs).2.2
  have hnum : deriv (shootingMassA family) s*shootingMassB family s-
      shootingMassA family s*deriv (shootingMassB family) s < 0 := by
    have hu := mul_neg_of_neg_of_pos hsign.1 hB
    have hv := mul_pos hA hsign.2
    linarith
  refine ⟨hq,?_⟩
  rw [hq.deriv]
  exact div_neg_of_neg_of_pos hnum (pow_pos hB 2)

theorem massRatioParameter_strictAnti (family : ∀ s, Solution s) :
    StrictAntiOn (massRatioParameter family) (Ioi 0) := by
  intro a ha b hb hab
  have hA := massRatioParameter_spec family ha
  have hB := massRatioParameter_spec family hb
  by_contra h
  have hh := (shooting_ratio_strictAnti family).antitoneOn hA.1 hB.1 (le_of_not_gt h)
  rw [hA.2,hB.2] at hh
  linarith

theorem massRatioParameter_image (family : ∀ s, Solution s) :
    massRatioParameter family '' Ioi 0 = finiteMassParameters family := by
  ext s
  constructor
  · rintro ⟨k,hk,rfl⟩
    exact (massRatioParameter_spec family hk).1
  · intro hs
    refine ⟨shootingMassRatio family s,shooting_ratio_pos family hs,?_⟩
    exact (massRatioParameter_unique family (shooting_ratio_pos family hs) hs rfl).symm

/-- Continuity of the already constructed inverse follows from strict
ordering and its open image; it is proved before inverse differentiation. -/
theorem massRatioParameter_continuousAt (family : ∀ s, Solution s) {k : ℝ} (hk : 0 < k) :
    ContinuousAt (massRatioParameter family) k := by
  have hmono := (massRatioParameter_strictAnti family).dual_right
  apply hmono.continuousAt_of_image_mem_nhds (Ioi_mem_nhds hk)
  change massRatioParameter family '' Ioi 0 ∈ 𝓝 (massRatioParameter family k)
  rw [massRatioParameter_image]
  exact (finite_mass_parameters_isOpen family).mem_nhds (massRatioParameter_spec family hk).1

theorem massRatioParameter_hasDerivAt (family : ∀ s, Solution s) {k : ℝ} (hk : 0 < k) :
    HasDerivAt (massRatioParameter family)
      (deriv (shootingMassRatio family) (massRatioParameter family k))⁻¹ k := by
  have hs := (massRatioParameter_spec family hk).1
  have hd := shooting_ratio_derivative family hs
  apply HasDerivAt.of_local_left_inverse (massRatioParameter_continuousAt family hk)
    hd.1.differentiableAt.hasDerivAt hd.2.ne
  filter_upwards [Ioi_mem_nhds hk] with t ht
  exact (massRatioParameter_spec family ht).2

end RadialShooting

#print axioms RadialShooting.shooting_ratio_derivative
#print axioms RadialShooting.massRatioParameter_continuousAt
#print axioms RadialShooting.massRatioParameter_hasDerivAt
