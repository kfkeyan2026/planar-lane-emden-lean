import ReversePohozaevSubprobJensen
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace RadialPower.ReversePohozaev

theorem density_exp_integral_bound {α:Type*} [MeasurableSpace α]
    (μ:Measure α) {ρ g:α→ℝ} (hρ:Measurable ρ) (hn:∀x,0≤ρ x)
    (hi:Integrable ρ μ) (hm:(∫x,ρ x∂μ)≤1)
    (hg:Integrable (fun x=>ρ x*g x) μ)
    (he:Integrable (fun x=>ρ x*Real.exp (g x)) μ) :
    Real.exp (∫x,ρ x*g x∂μ)≤1+∫x,ρ x*Real.exp (g x)∂μ := by
  let ν : Measure α := μ.withDensity (fun x=>ENNReal.ofReal (ρ x))
  let : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
  have hmeas : Measurable (fun x=>ENNReal.ofReal (ρ x)) := hρ.ennreal_ofReal
  have hfinite : ∀ᵐx∂μ, ENNReal.ofReal (ρ x) < ∞ := Eventually.of_forall fun x=>ENNReal.ofReal_lt_top
  have hI (h:α→ℝ) : (∫x,h x∂ν)=∫x,ρ x*h x∂μ := by
    simpa only [ν,ENNReal.toReal_ofReal (hn _),smul_eq_mul] using
      integral_withDensity_eq_integral_toReal_smul hmeas hfinite h
  have hν : ν.real univ≤1 := by
    simpa only [integral_const,smul_eq_mul,mul_one] using
      (show (∫x,(1:ℝ)∂ν)≤1 by rw [hI]; simpa only [mul_one] using hm)
  have hgi : Integrable g ν := by
    apply (integrable_withDensity_iff_integrable_smul' hmeas hfinite).mpr
    simpa only [ENNReal.toReal_ofReal (hn _),smul_eq_mul] using hg
  have hei : Integrable (fun x=>Real.exp (g x)) ν := by
    apply (integrable_withDensity_iff_integrable_smul' hmeas hfinite).mpr
    simpa only [ENNReal.toReal_ofReal (hn _),smul_eq_mul] using he
  simpa only [hI] using exp_integral_le_one_add_integral_exp ν hν hgi hei

end RadialPower.ReversePohozaev
