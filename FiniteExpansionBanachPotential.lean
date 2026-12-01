import FiniteExpansionBanachKernel
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
noncomputable section

namespace RadialShooting

def positiveRadiusMeasure : Measure (Ioi (0:ℝ)) :=
  volume.comap (Subtype.val : Ioi (0:ℝ) → ℝ)

def ComplexPotentialData.banachPotential (d : ComplexPotentialData) (f : ℝ → ℂ) :
    LogProfileSpace := ∫ t : Ioi (0:ℝ), f t • d.positiveKernel t ∂positiveRadiusMeasure

theorem ComplexPotentialData.banachPotential_integrable (d : ComplexPotentialData)
    {f : ℝ → ℂ} (hf : ContinuousOn f (Ici 0))
    (hi : IntegrableOn (fun t => radialSourceWeight t*‖f t‖) (Ioi 0)) :
    Integrable (fun t : Ioi (0:ℝ) => f t • d.positiveKernel t) positiveRadiusMeasure := by
  have hc : Continuous (fun t : Ioi (0:ℝ) => f t • d.positiveKernel t) :=
    (hf.comp_continuous continuous_subtype_val (fun t => (show 0 < (t:ℝ) from t.property).le)).smul
      d.positiveKernel_continuous
  have hbound : Integrable (fun t : Ioi (0:ℝ) => radialSourceWeight t*‖f t‖) positiveRadiusMeasure :=
    (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mp hi
  apply hbound.mono' hc.aestronglyMeasurable
  apply Eventually.of_forall
  intro t
  rw [norm_smul]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left (d.positiveKernel_norm t) (norm_nonneg (f t))

theorem ComplexPotentialData.banachPotential_apply (d : ComplexPotentialData)
    {f : ℝ → ℂ} (hf : ContinuousOn f (Ici 0))
    (hi : IntegrableOn (fun t => radialSourceWeight t*‖f t‖) (Ioi 0))
    (r : Ici (0:ℝ)) :
    d.banachPotential f r=complexEvenPotential f r/(globalLogWeight d.B r:ℂ) := by
  have hInt := d.banachPotential_integrable hf hi
  have heval := (BoundedContinuousFunction.evalCLM ℂ r).integral_comp_comm hInt
  change (∫ t : Ioi (0:ℝ), f t*d.positiveKernel t r ∂positiveRadiusMeasure) = d.banachPotential f r at heval
  rw [←heval]
  simp_rw [d.positiveKernel_apply]
  rw [positiveRadiusMeasure,integral_subtype_comap measurableSet_Ioi
    (fun t : ℝ => f t*((t*positiveLogKernel r t/globalLogWeight d.B r:ℝ):ℂ))]
  let g : ℝ → ℂ := fun t => ((t*Real.log ((r:ℝ)/t):ℝ):ℂ)*f t/(globalLogWeight d.B r:ℂ)
  have heq : EqOn (fun t : ℝ => f t*((t*positiveLogKernel r t/globalLogWeight d.B r:ℝ):ℂ))
      ((Iic (r:ℝ)).indicator g) (Ioi 0) := by
    intro t ht
    change 0 < t at ht
    by_cases htr : t ≤ (r:ℝ)
    · rw [Set.indicator_of_mem (show t ∈ Iic (r:ℝ) from htr)]
      have hrp : 0 < (r:ℝ) := ht.trans_le htr
      dsimp [g,positiveLogKernel]
      change f t*((t*(Real.log (max r.val t)-Real.log t)/globalLogWeight d.B r.val:ℝ):ℂ)=
        ((t*Real.log (r.val/t):ℝ):ℂ)*f t/(globalLogWeight d.B r.val:ℂ)
      rw [max_eq_left htr,Real.log_div hrp.ne' ht.ne',Complex.ofReal_div,Complex.ofReal_mul]
      ring
    · rw [Set.indicator_of_notMem (show t ∉ Iic (r:ℝ) from htr)]
      dsimp [positiveLogKernel]
      change f t*((t*(Real.log (max r.val t)-Real.log t)/globalLogWeight d.B r.val:ℝ):ℂ)=0
      rw [max_eq_right (le_of_not_ge htr)]
      simp
  rw [setIntegral_congr_fun measurableSet_Ioi heq,setIntegral_indicator measurableSet_Iic]
  have hs : Ioi (0:ℝ) ∩ Iic (r:ℝ)=Ioc 0 (r:ℝ) := by ext t; simp
  rw [hs,←intervalIntegral.integral_of_le r.property]
  dsimp [g]
  rw [intervalIntegral.integral_div]
  change (∫ t in 0..r.val, ((t*Real.log (r.val/t):ℝ):ℂ)*f t)/(globalLogWeight d.B r.val:ℂ) =
    complexEvenPotential f r.val/(globalLogWeight d.B r.val:ℂ)
  rw [complexEvenPotential_volterra hf r.property]
  congr 1

theorem ComplexPotentialData.banachPotential_eq_existing (d : ComplexPotentialData)
    {f : ℝ → ℂ} (hf : ContinuousOn f (Ici 0))
    (hi : IntegrableOn (fun t => radialSourceWeight t*‖f t‖) (Ioi 0)) :
    d.banachPotential f = complexPotentialBCF d.B f d.B_continuous d.B_nonneg
      d.B_integrable hf hi := by
  apply BoundedContinuousFunction.ext
  intro r
  exact d.banachPotential_apply hf hi r

end RadialShooting

#print axioms RadialShooting.ComplexPotentialData.banachPotential_integrable
#print axioms RadialShooting.ComplexPotentialData.banachPotential_eq_existing
