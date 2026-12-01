import FiniteExpansionBanachSourceControl

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting.ComplexPotentialData

theorem banachPotential_hasDerivWithinAt_of_source_L1 (d : ComplexPotentialData)
    {f : ℝ → ℝ → ℝ} {Z : ℝ → ℝ} {δ C : ℝ} (hδ : 0 < δ)
    (hZ : ContinuousOn Z (Ici 0))
    (hZi : IntegrableOn (fun r => radialSourceWeight r*|Z r|) (Ioi 0))
    (hf : ∀ ρ ∈ Icc 0 δ, ContinuousOn (f ρ) (Ici 0))
    (hfi : ∀ ρ ∈ Icc 0 δ, IntegrableOn (fun r => radialSourceWeight r*|f ρ r|) (Ioi 0))
    (herror : ∀ ρ ∈ Icc 0 δ,
      IntegrableOn (fun r => radialSourceWeight r*|f ρ r-f 0 r-ρ*Z r|) (Ioi 0) ∧
      (∫ r in Ioi 0,radialSourceWeight r*|f ρ r-f 0 r-ρ*Z r|) ≤ C*ρ^2) :
    HasDerivWithinAt (fun ρ => d.banachPotential (fun r => Complex.ofReal (f ρ r)))
      (d.banachPotential (fun r => Complex.ofReal (Z r))) (Ici 0) 0 := by
  apply RadialPower.hasDerivWithinAt_of_quadratic_remainder hδ
  intro ρ hρ
  rw [←d.banachPotential_real_sub_smul (hf ρ hρ) (hf 0 ⟨le_rfl,hδ.le⟩) hZ
    (hfi ρ hρ) (hfi 0 ⟨le_rfl,hδ.le⟩) hZi ρ]
  exact (d.norm_banachPotential_real_le (herror ρ hρ).1).trans (herror ρ hρ).2

end RadialShooting.ComplexPotentialData

#print axioms RadialShooting.ComplexPotentialData.banachPotential_hasDerivWithinAt_of_source_L1
