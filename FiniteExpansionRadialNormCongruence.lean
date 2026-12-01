import FiniteExpansionCoefficientIdentification
import FinitePowerGlobalLogLimit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter PlanarRadial
open scoped Topology
noncomputable section

namespace RadialShooting

theorem radialLogNorm_congr_on_nonnegative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E}
    (he : EqOn f g (Ici 0)) : radialLogNorm f=radialLogNorm g := by
  unfold radialLogNorm
  congr 1
  · congr 1
    exact Set.image_congr (fun r hr => by rw [he hr])
  · congr 1
    apply Set.image_congr
    intro r hr
    by_cases hr0 : r=0
    · simp only [hr0,zero_mul]
    · have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
      have heq : f =ᶠ[𝓝 r] g := by
        filter_upwards [Ioi_mem_nhds hrp] with x hx
        exact he (show 0 ≤ x from le_of_lt hx)
      rw [heq.deriv_eq]

theorem ComplexPotentialData.weightedProfile_log_norm_of_potential_equation
    (d : ComplexPotentialData) {y : LogProfileSpace} {Z : ℝ → ℝ}
    (hZ : ContinuousOn Z (Ici 0))
    (hi : MeasureTheory.IntegrableOn (fun r => radialSourceWeight r*|Z r|) (Ioi 0))
    (he : y+d.banachPotential (fun r => Complex.ofReal (Z r))=0) :
    radialLogNorm (weightedProfileReal d y) ≤
      2*(∫ r in Ioi 0,radialSourceWeight r*|Z r|) := by
  have hid : EqOn (weightedProfileReal d y) (fun r => -evenPotential Z r) (Ici 0) :=
    fun r hr => d.weightedProfile_eq_neg_potential hZ hi he hr
  rw [radialLogNorm_congr_on_nonnegative hid]
  have hh := ((regularEquation_evenPotential hZ).neg).log_norm_of_majorant
    (fun r _ => abs_nonneg (Z r)) hi (fun r _ => by simp)
  simpa only [evenPotential_initial,neg_zero,abs_zero,zero_add] using hh

end RadialShooting

#print axioms RadialShooting.radialLogNorm_congr_on_nonnegative
#print axioms RadialShooting.ComplexPotentialData.weightedProfile_log_norm_of_potential_equation
