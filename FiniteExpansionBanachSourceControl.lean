import FiniteExpansionCoefficientSources
import FiniteExpansionEvenRightDerivative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting.ComplexPotentialData

theorem norm_banachPotential_real_le (d : ComplexPotentialData) {f : ℝ → ℝ}
    (hi : IntegrableOn (fun r => radialSourceWeight r*|f r|) (Ioi 0)) :
    ‖d.banachPotential (fun r => Complex.ofReal (f r))‖ ≤
      ∫ r in Ioi 0,radialSourceWeight r*|f r| := by
  have hI := (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mp hi
  have hh := norm_integral_le_of_norm_le hI
    (f := fun r : Ioi (0:ℝ) => Complex.ofReal (f r) • d.positiveKernel r) (by
      apply Eventually.of_forall
      intro r
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
      simpa only [mul_comm,Function.comp_apply] using mul_le_mul_of_nonneg_left (d.positiveKernel_norm r) (abs_nonneg (f r)))
  change ‖d.banachPotential (fun r => Complex.ofReal (f r))‖ ≤
    ∫ r : Ioi (0:ℝ),radialSourceWeight r*|f r| ∂positiveRadiusMeasure at hh
  have hsub : (∫ r : Ioi (0:ℝ),radialSourceWeight r*|f r| ∂positiveRadiusMeasure)=
      ∫ r in Ioi 0,radialSourceWeight r*|f r| :=
    integral_subtype_comap measurableSet_Ioi (fun r => radialSourceWeight r*|f r|)
  rw [hsub] at hh
  exact hh

theorem banachPotential_real_sub_smul (d : ComplexPotentialData) {f g Z : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0)) (hZ : ContinuousOn Z (Ici 0))
    (hfi : IntegrableOn (fun r => radialSourceWeight r*|f r|) (Ioi 0))
    (hgi : IntegrableOn (fun r => radialSourceWeight r*|g r|) (Ioi 0))
    (hZi : IntegrableOn (fun r => radialSourceWeight r*|Z r|) (Ioi 0)) (ρ : ℝ) :
    d.banachPotential (fun r => Complex.ofReal (f r-g r-ρ*Z r))=
      d.banachPotential (fun r => Complex.ofReal (f r))-
        d.banachPotential (fun r => Complex.ofReal (g r))-
        ρ • d.banachPotential (fun r => Complex.ofReal (Z r)) := by
  have hF := d.banachPotential_integrable (Complex.continuous_ofReal.comp_continuousOn hf)
    (by simpa only [Function.comp_apply,Complex.norm_real,Real.norm_eq_abs] using hfi)
  have hG := d.banachPotential_integrable (Complex.continuous_ofReal.comp_continuousOn hg)
    (by simpa only [Function.comp_apply,Complex.norm_real,Real.norm_eq_abs] using hgi)
  have hZ' := d.banachPotential_integrable (Complex.continuous_ofReal.comp_continuousOn hZ)
    (by simpa only [Function.comp_apply,Complex.norm_real,Real.norm_eq_abs] using hZi)
  unfold banachPotential
  simp_rw [Complex.ofReal_sub,Complex.ofReal_mul,sub_smul,mul_smul]
  have hsub := integral_sub (hF.sub hG) (hZ'.smul (Complex.ofReal ρ))
  have hfg := integral_sub hF hG
  simp only [Pi.sub_apply,Pi.smul_apply,Function.comp_apply] at hsub hfg
  rw [hsub,hfg,integral_smul]
  rfl

end RadialShooting.ComplexPotentialData

namespace RadialPower
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem hasDerivWithinAt_of_quadratic_remainder {f : ℝ → E} {v : E}
    {δ C : ℝ} (hδ : 0 < δ)
    (hb : ∀ ρ ∈ Icc 0 δ, ‖f ρ-f 0-ρ • v‖ ≤ C*ρ^2) :
    HasDerivWithinAt f v (Ici 0) 0 := by
  have hO : (fun ρ => f ρ-f 0-ρ • v) =O[𝓝[Ici 0] 0] (fun ρ : ℝ => ρ^2) := by
    apply Asymptotics.IsBigO.of_bound C
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with ρ hρ hρδ
    simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ρ)] using hb ρ ⟨hρ,hρδ.le⟩
  apply HasDerivWithinAt.of_isLittleO
  simpa only [sub_zero] using hO.trans_isLittleO
    ((Asymptotics.isLittleO_pow_id (by norm_num : 1 < (2:ℕ)) (𝕜 := ℝ)).mono nhdsWithin_le_nhds)

end RadialPower

#print axioms RadialShooting.ComplexPotentialData.norm_banachPotential_real_le
#print axioms RadialShooting.ComplexPotentialData.banachPotential_real_sub_smul
#print axioms RadialPower.hasDerivWithinAt_of_quadratic_remainder
