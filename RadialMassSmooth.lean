import RadialComplexMassAnalytic
import RadialMassRatioDerivative
import Mathlib.Analysis.Complex.RealDeriv

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting

theorem ComplexPotentialData.mass_of_source_eq (d : ComplexPotentialData)
    (y : LogProfileSpace) (f : ℝ → ℝ)
    (he : ∀ r > 0, d.source y r=(Real.exp (f r):ℂ)) :
    d.mass y=((∫ r in Ioi 0,r*Real.exp (f r):ℝ):ℂ) := by
  rw [ComplexPotentialData.mass,←integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [he r hr,Complex.ofReal_mul]

theorem complexBranch_mass_matches_family (family : ∀ s, Solution s) {s : ℝ}
    (hs : s ∈ finiteMassParameters family) :
    ∀ᶠ t in 𝓝 s,
      ((family s).complexPotentialDataV hs).mass (((family s).complexBranch hs ((t-s:ℝ):ℂ)).2)=
        (shootingMassA family t:ℂ) ∧
      ((family s).complexPotentialDataU hs).mass (((family s).complexBranch hs ((t-s:ℝ):ℂ)).1)=
        (shootingMassB family t:ℂ) := by
  filter_upwards [complexBranch_matches_family family hs] with t ht
  constructor
  · apply ComplexPotentialData.mass_of_source_eq
    intro r hr
    exact ((family s).complexPotentialDataV hs).source_of_weighted_difference (family t).v
      (((family s).complexBranch hs ((t-s:ℝ):ℂ)).2) (fun r => (ht r).2) hr.le
  · apply ComplexPotentialData.mass_of_source_eq
    intro r hr
    exact ((family s).complexPotentialDataU hs).source_of_weighted_difference (family t).u
      (((family s).complexBranch hs ((t-s:ℝ):ℂ)).1) (fun r => (ht r).1) hr.le

/-- Both actual mass integrals are C-infinity throughout the finite-mass
interval. The proof constructs complex analytic profiles and integrals,
identifies their real restrictions with the actual family, and then uses
complex analyticity to obtain every real derivative. -/
theorem shooting_masses_contDiffAt (family : ∀ s, Solution s) {s : ℝ}
    (hs : s ∈ finiteMassParameters family) :
    ContDiffAt ℝ ∞ (shootingMassA family) s ∧ ContDiffAt ℝ ∞ (shootingMassB family) s := by
  have hp := (family s).complexBranch_analyticAt hs
  have hp0 := (family s).complexBranch_zero hs
  have hU := ((family s).complexPotentialDataU hs).mass_analytic_along
    (analyticAt_fst.comp hp) (congrArg Prod.fst hp0)
  have hV := ((family s).complexPotentialDataV hs).mass_analytic_along
    (analyticAt_snd.comp hp) (congrArg Prod.snd hp0)
  have hshift : ContDiffAt ℝ ∞ (fun t : ℝ => t-s) s := contDiffAt_id.sub contDiffAt_const
  have hUr : ContDiffAt ℝ ∞
      (fun t : ℝ => (((family s).complexPotentialDataU hs).mass
        (((family s).complexBranch hs (t:ℂ)).1)).re) 0 := by
    simpa only [Complex.ofReal_zero,Function.comp_apply] using (hU.contDiffAt (n := ∞)).real_of_complex (z := 0)
  have hVr : ContDiffAt ℝ ∞
      (fun t : ℝ => (((family s).complexPotentialDataV hs).mass
        (((family s).complexBranch hs (t:ℂ)).2)).re) 0 := by
    simpa only [Complex.ofReal_zero,Function.comp_apply] using (hV.contDiffAt (n := ∞)).real_of_complex (z := 0)
  have hUrs : ContDiffAt ℝ ∞
      (fun t : ℝ => (((family s).complexPotentialDataU hs).mass
        (((family s).complexBranch hs ((t-s:ℝ):ℂ)).1)).re) s :=
    (show ContDiffAt ℝ ∞
      (fun t : ℝ => (((family s).complexPotentialDataU hs).mass
        (((family s).complexBranch hs (t:ℂ)).1)).re) (s-s) by simpa only [sub_self] using hUr).comp s (f := fun t : ℝ => t-s) hshift
  have hVrs : ContDiffAt ℝ ∞
      (fun t : ℝ => (((family s).complexPotentialDataV hs).mass
        (((family s).complexBranch hs ((t-s:ℝ):ℂ)).2)).re) s :=
    (show ContDiffAt ℝ ∞
      (fun t : ℝ => (((family s).complexPotentialDataV hs).mass
        (((family s).complexBranch hs (t:ℂ)).2)).re) (s-s) by simpa only [sub_self] using hVr).comp s (f := fun t : ℝ => t-s) hshift
  constructor
  · apply hVrs.congr_of_eventuallyEq
    filter_upwards [complexBranch_mass_matches_family family hs] with t ht
    rw [ht.1,Complex.ofReal_re]
  · apply hUrs.congr_of_eventuallyEq
    filter_upwards [complexBranch_mass_matches_family family hs] with t ht
    rw [ht.2,Complex.ofReal_re]

theorem shooting_masses_contDiffOn (family : ∀ s, Solution s) :
    ContDiffOn ℝ ∞ (shootingMassA family) (finiteMassParameters family) ∧
    ContDiffOn ℝ ∞ (shootingMassB family) (finiteMassParameters family) :=
  ⟨fun _ hs => (shooting_masses_contDiffAt family hs).1.contDiffWithinAt,
    fun _ hs => (shooting_masses_contDiffAt family hs).2.contDiffWithinAt⟩

theorem shooting_ratio_contDiffAt (family : ∀ s, Solution s) {s : ℝ}
    (hs : s ∈ finiteMassParameters family) : ContDiffAt ℝ ∞ (shootingMassRatio family) s := by
  have hm := shooting_masses_contDiffAt family hs
  apply hm.1.div hm.2
  have hB := (shooting_masses_identity family hs).2.1
  linarith

theorem shooting_ratio_contDiffOn (family : ∀ s, Solution s) :
    ContDiffOn ℝ ∞ (shootingMassRatio family) (finiteMassParameters family) :=
  fun _ hs => (shooting_ratio_contDiffAt family hs).contDiffWithinAt

end RadialShooting

#print axioms RadialShooting.shooting_masses_contDiffAt
#print axioms RadialShooting.shooting_ratio_contDiffOn

