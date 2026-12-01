import PDEEnergyScalarBudget

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarPDE.EnergyGrowth

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- Bounded nonnegative densities interpolate their true mass and height. -/
theorem integral_density_power_le {f : X → ℝ} {L t : ℝ}
    (hf : AEStronglyMeasurable f μ) (hf0 : 0 ≤ᵐ[μ] f)
    (hfL : ∀ᵐ x ∂μ, f x ≤ L) (ht : 1 < t) :
    Integrable (fun x => f x ^ t) μ ∧
      (∫ x, f x ^ t ∂μ) ≤ L ^ (t-1) * ∫ x, f x ∂μ := by
  have hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ L := by
    filter_upwards [hf0, hfL] with x hx0 hxL
    simpa only [Real.norm_of_nonneg hx0] using hxL
  have hLp : MemLp f (ENNReal.ofReal t) μ := MemLp.of_bound hf L hbound
  have hfi : Integrable f μ := (MemLp.of_bound hf L hbound : MemLp f 1 μ).integrable le_rfl
  have hpow : Integrable (fun x => f x ^ t) μ := by
    have hh := hLp.integrable_norm_rpow'
    simp only [ENNReal.toReal_ofReal (by linarith : 0 ≤ t)] at hh
    apply hh.congr
    filter_upwards [hf0] with x hx
    rw [Real.norm_of_nonneg hx]
  refine ⟨hpow, ?_⟩
  calc
    (∫ x, f x ^ t ∂μ) ≤ ∫ x, L^(t-1)*f x ∂μ := by
      apply integral_mono_ae hpow (hfi.const_mul _)
      filter_upwards [hf0, hfL] with x hx0 hxL
      change 0 ≤ f x at hx0
      rcases eq_or_lt_of_le hx0 with hx | hx
      · rw [← hx, Real.zero_rpow (by linarith : t ≠ 0), mul_zero]
      · have he : f x ^ t = f x ^ (t-1) * f x := by
          calc
            f x ^ t = f x ^ ((t-1)+1) := by congr 1; ring
            _ = _ := by rw [Real.rpow_add hx, Real.rpow_one]
        rw [he]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hx.le hxL (by linarith)) hx.le
    _ = _ := integral_const_mul _ _

/-- True Hölder interpolation using the actual mass, not an entropy bound. -/
theorem holder_potential_mass_height {f g : X → ℝ} {m L s K : ℝ}
    (hm : 0 < m) (hL : 0 < L) (hs : 1 < s) (hK : 0 ≤ K)
    (hf : AEStronglyMeasurable f μ) (hf0 : 0 ≤ᵐ[μ] f)
    (hfL : ∀ᵐ x ∂μ, f x ≤ L) (hmass : (∫ x, f x ∂μ) = m)
    (hg0 : 0 ≤ᵐ[μ] g) (hg : MemLp g (ENNReal.ofReal s) μ)
    (hgK : (∫ x, g x ^ s ∂μ) ^ (1/s) ≤ K) :
    (∫ x, g x * f x ∂μ) ≤ K*m*(L/m)^(1/s) := by
  let t := Real.conjExponent s
  have hst : s.HolderConjugate t := Real.HolderConjugate.conjExponent hs
  have ht : 1 < t := hst.symm.lt
  have ht0 : 0 < t := by linarith
  have hs0 : 0 < s := by linarith
  have hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ L := by
    filter_upwards [hf0, hfL] with x hx0 hxL
    simpa only [Real.norm_of_nonneg hx0] using hxL
  have hLp : MemLp f (ENNReal.ofReal t) μ := MemLp.of_bound hf L hbound
  have hpow := (integral_density_power_le hf hf0 hfL ht).2
  rw [hmass] at hpow
  have hroot : (∫ x, f x ^ t ∂μ)^(1/t) ≤ (L^(t-1)*m)^(1/t) :=
    Real.rpow_le_rpow (integral_nonneg_of_ae (hf0.mono fun x hx => Real.rpow_nonneg hx _))
      hpow (by positivity)
  have hex : (t-1)*(1/t) = 1/s := by
    have hh := hst.inv_add_inv_eq_one
    rw [one_div, one_div]
    calc
      (t-1)*t⁻¹ = 1-t⁻¹ := by field_simp
      _ = s⁻¹ := by linarith
  have hrootEq : (L^(t-1)*m)^(1/t) = m*(L/m)^(1/s) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hL.le _) hm.le,
      ← Real.rpow_mul hL.le, hex, Real.div_rpow hL.le hm.le]
    have hmexp : m^(1/t)*m^(1/s) = m := by
      rw [← Real.rpow_add hm]
      have hh := hst.inv_add_inv_eq_one
      have hh' : 1/t+1/s = 1 := by simpa only [one_div, add_comm] using hh
      rw [hh', Real.rpow_one]
    field_simp
    nlinarith only [hmexp]
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hst hg0 hf0 hg hLp
  calc
    (∫ x, g x*f x ∂μ) ≤
        (∫ x, g x^s ∂μ)^(1/s)*(∫ x, f x^t ∂μ)^(1/t) := hholder
    _ ≤ K*(L^(t-1)*m)^(1/t) := mul_le_mul hgK hroot
      (Real.rpow_nonneg (integral_nonneg_of_ae
        (hf0.mono fun x hx => Real.rpow_nonneg hx _)) _) hK
    _ = _ := by rw [hrootEq]; ring

/-- A linear-in-exponent kernel bound implies a genuine mass-height
logarithmic potential bound. The density is only measurable and bounded. -/
theorem logarithmic_potential_mass_height {f g : X → ℝ} {m L C : ℝ}
    (hm : 0 < m) (hL : 0 < L) (hC : 0 ≤ C)
    (hf : AEStronglyMeasurable f μ) (hf0 : 0 ≤ᵐ[μ] f)
    (hfL : ∀ᵐ x ∂μ, f x ≤ L) (hmass : (∫ x, f x ∂μ) = m)
    (hg0 : 0 ≤ᵐ[μ] g)
    (hg : ∀ s : ℝ, 2 ≤ s → MemLp g (ENNReal.ofReal s) μ ∧
      (∫ x, g x^s ∂μ)^(1/s) ≤ C*s) :
    (∫ x, g x*f x ∂μ) ≤ C*Real.exp 1*m*
      (2+max (Real.log L) 0+max (Real.log (1/m)) 0) := by
  let s := 2+max (Real.log (L/m)) 0
  obtain ⟨hs, hratio, hslog⟩ := optimized_holder_mass_ratio hm hL
  change 2 ≤ s at hs
  change (L/m)^(1/s) ≤ Real.exp 1 at hratio
  change s ≤ _ at hslog
  obtain ⟨hgs,hgb⟩ := hg s hs
  have h := holder_potential_mass_height hm hL (by linarith : 1 < s)
    (by positivity : 0 ≤ C*s) hf hf0 hfL hmass hg0 hgs hgb
  calc
    _ ≤ (C*s)*m*(L/m)^(1/s) := h
    _ ≤ (C*s)*m*Real.exp 1 := mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = (C*Real.exp 1*m)*s := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hslog (by positivity)

end PlanarPDE.EnergyGrowth
