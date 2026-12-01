import FiniteExpansionBanachSourceControl
import FiniteExpansionRadialNormCongruence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
noncomputable section

namespace RadialShooting.ComplexPotentialData

theorem full_log_remainder_of_potential_equations (d : ComplexPotentialData)
    {f g Z : ℝ → ℝ} {y z c w : LogProfileSpace}
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0)) (hZ : ContinuousOn Z (Ici 0))
    (hfi : IntegrableOn (fun r => radialSourceWeight r*|f r|) (Ioi 0))
    (hgi : IntegrableOn (fun r => radialSourceWeight r*|g r|) (Ioi 0))
    (hZi : IntegrableOn (fun r => radialSourceWeight r*|Z r|) (Ioi 0))
    (hy : y+d.banachPotential (fun r => Complex.ofReal (f r))=w)
    (hz : z+d.banachPotential (fun r => Complex.ofReal (g r))=w)
    (hc : c+d.banachPotential (fun r => Complex.ofReal (Z r))=0) (ρ : ℝ)
    (herror : IntegrableOn (fun r => radialSourceWeight r*|f r-g r-ρ*Z r|) (Ioi 0)) :
    radialLogNorm (weightedProfileReal d (y-z-ρ • c)) ≤
      2*(∫ r in Ioi 0,radialSourceWeight r*|f r-g r-ρ*Z r|) := by
  apply d.weightedProfile_log_norm_of_potential_equation
    ((hf.sub hg).sub (continuousOn_const.mul hZ)) herror
  dsimp only [Pi.sub_apply,Pi.mul_apply]
  rw [d.banachPotential_real_sub_smul hf hg hZ hfi hgi hZi]
  calc
    _ = (y+d.banachPotential (fun r => Complex.ofReal (f r)))-
        (z+d.banachPotential (fun r => Complex.ofReal (g r)))-
        ρ • (c+d.banachPotential (fun r => Complex.ofReal (Z r))) := by module
    _ = 0 := by rw [hy,hz,hc]; simp

end RadialShooting.ComplexPotentialData

#print axioms RadialShooting.ComplexPotentialData.full_log_remainder_of_potential_equations
