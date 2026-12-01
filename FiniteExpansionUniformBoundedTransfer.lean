import FiniteExpansionUniformNormTransfer
import FiniteExpansionRadialLogBounded

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

open Set Filter MeasureTheory PlanarRadial
open scoped Topology

noncomputable section

namespace RadialShooting.ComplexPotentialData

theorem full_log_remainder_bounded_of_potential_equations (d : ComplexPotentialData)
    {f g Z : ℝ → ℝ} {y z c w : LogProfileSpace}
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (hZ : ContinuousOn Z (Ici 0))
    (hfi : IntegrableOn (fun r => radialSourceWeight r*|f r|) (Ioi 0))
    (hgi : IntegrableOn (fun r => radialSourceWeight r*|g r|) (Ioi 0))
    (hZi : IntegrableOn (fun r => radialSourceWeight r*|Z r|) (Ioi 0))
    (hy : y+d.banachPotential (fun r => Complex.ofReal (f r))=w)
    (hz : z+d.banachPotential (fun r => Complex.ofReal (g r))=w)
    (hc : c+d.banachPotential (fun r => Complex.ofReal (Z r))=0) (ρ : ℝ)
    (herror : IntegrableOn
      (fun r => radialSourceWeight r*|f r-g r-ρ*Z r|) (Ioi 0)) :
    RadialLogBounded (weightedProfileReal d (y-z-ρ • c)) ∧
      radialLogNorm (weightedProfileReal d (y-z-ρ • c)) ≤
        2*(∫ r in Ioi 0, radialSourceWeight r*|f r-g r-ρ*Z r|) := by
  have hcont : ContinuousOn (fun r => f r-g r-ρ*Z r) (Ici 0) :=
    (hf.sub hg).sub (continuousOn_const.mul hZ)
  have he :
      (y-z-ρ • c)+
        d.banachPotential (fun r => Complex.ofReal (f r-g r-ρ*Z r))=0 := by
    rw [d.banachPotential_real_sub_smul hf hg hZ hfi hgi hZi]
    calc
      _ = (y+d.banachPotential (fun r => Complex.ofReal (f r)))-
          (z+d.banachPotential (fun r => Complex.ofReal (g r)))-
          ρ • (c+d.banachPotential (fun r => Complex.ofReal (Z r))) := by
            module
      _ = 0 := by rw [hy,hz,hc]; simp
  exact ⟨d.weightedProfile_log_bounded_of_potential_equation hcont herror he,
    d.weightedProfile_log_norm_of_potential_equation hcont herror he⟩

theorem full_log_remainder_bounded_of_source_and_value_bounds (d : ComplexPotentialData)
    {f : ℝ → ℝ → ℝ} {Z : ℝ → ℝ} {y : ℝ → LogProfileSpace}
    {c w : LogProfileSpace} {δ C D : ℝ} (hδ : 0 < δ)
    (hy : ∀ ρ ∈ Icc 0 δ, ‖y ρ-y 0-ρ • c‖ ≤ D*ρ^2)
    (hZ : ContinuousOn Z (Ici 0))
    (hZi : IntegrableOn (fun r => radialSourceWeight r*|Z r|) (Ioi 0))
    (hf : ∀ ρ ∈ Icc 0 δ, ContinuousOn (f ρ) (Ici 0))
    (hfi : ∀ ρ ∈ Icc 0 δ,
      IntegrableOn (fun r => radialSourceWeight r*|f ρ r|) (Ioi 0))
    (herror : ∀ ρ ∈ Icc 0 δ,
      IntegrableOn (fun r => radialSourceWeight r*|f ρ r-f 0 r-ρ*Z r|) (Ioi 0) ∧
      (∫ r in Ioi 0, radialSourceWeight r*|f ρ r-f 0 r-ρ*Z r|) ≤ C*ρ^2)
    (heq : ∀ ρ ∈ Icc 0 δ,
      y ρ+d.banachPotential (fun r => Complex.ofReal (f ρ r))=w) :
    ∀ ρ ∈ Icc 0 δ,
      RadialLogBounded (weightedProfileReal d (y ρ-y 0-ρ • c)) ∧
      radialLogNorm (weightedProfileReal d (y ρ-y 0-ρ • c)) ≤ (2*C)*ρ^2 := by
  have hyd := RadialPower.hasDerivWithinAt_of_quadratic_remainder hδ hy
  have hpd := d.banachPotential_hasDerivWithinAt_of_source_L1 hδ hZ hZi hf hfi herror
  have he : (fun _ : ℝ => w) =ᶠ[𝓝[Ici 0] 0]
      (fun ρ => y ρ+d.banachPotential (fun r => Complex.ofReal (f ρ r))) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with ρ hρ hρδ
    exact (heq ρ ⟨hρ,hρδ.le⟩).symm
  have hc : c+d.banachPotential (fun r => Complex.ofReal (Z r))=0 :=
    (uniqueDiffWithinAt_Ici (0:ℝ)).eq_deriv _
      ((hyd.add hpd).congr_of_eventuallyEq_of_mem he (by simp : (0:ℝ)∈Ici 0))
      (hasDerivWithinAt_const (0:ℝ) (Ici 0) w)
  intro ρ hρ
  have hbound := d.full_log_remainder_bounded_of_potential_equations (hf ρ hρ)
    (hf 0 ⟨le_rfl,hδ.le⟩) hZ (hfi ρ hρ) (hfi 0 ⟨le_rfl,hδ.le⟩) hZi
    (heq ρ hρ) (heq 0 ⟨le_rfl,hδ.le⟩) hc ρ (herror ρ hρ).1
  refine ⟨hbound.1, ?_⟩
  calc
    _ ≤ 2*(∫ r in Ioi 0, radialSourceWeight r*|f ρ r-f 0 r-ρ*Z r|) := hbound.2
    _ ≤ 2*(C*ρ^2) := mul_le_mul_of_nonneg_left (herror ρ hρ).2 (by norm_num)
    _ = (2*C)*ρ^2 := by ring

end RadialShooting.ComplexPotentialData

#print axioms RadialShooting.ComplexPotentialData.full_log_remainder_bounded_of_potential_equations
#print axioms RadialShooting.ComplexPotentialData.full_log_remainder_bounded_of_source_and_value_bounds
