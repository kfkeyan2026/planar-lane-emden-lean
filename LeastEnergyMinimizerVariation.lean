import LeastEnergyLpPowerVariation

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace PlanarPDE.LeastEnergy
open PlanarPDE.GreenQuotient

theorem normQuotientInf_mul_image_le
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : X →L[ℝ] Y) (hT : Function.Injective T) (z : X) :
    normQuotientInf T * ‖T z‖ ≤ ‖z‖ := by
  by_cases hz : z = 0
  · simp only [hz,map_zero,norm_zero,mul_zero,le_refl]
  · have hTz : 0 < ‖T z‖ := norm_pos_iff.mpr
      (fun h => hz (hT (h.trans T.map_zero.symm)))
    exact (le_div_iff₀ hTz).mp (normQuotientInf_le_trial T hz)

/-- The first variation is proved for every Lr direction from actual
minimality of the quotient and the dominated integral differentiation
theorem. No Euler identity is an input. -/
theorem normalized_minimizer_integral_euler
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {r s : ℝ} (hr : 1 < r) (hs : 1 < s)
    [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal s)]
    (T : Lp ℝ (ENNReal.ofReal r) μ →L[ℝ] Lp ℝ (ENNReal.ofReal s) μ)
    (hT : Function.Injective T)
    (f : Lp ℝ (ENNReal.ofReal r) μ)
    (hS : 0 < normQuotientInf T) (hfn : ‖f‖ = normQuotientInf T)
    (hun : ‖T f‖ = 1)
    (hf : ∀ᵐx∂μ, 0 ≤ f x) (hu : ∀ᵐx∂μ, 0 ≤ T f x)
    (h : Lp ℝ (ENNReal.ofReal r) μ) :
    (∫x, f x^(r-1)*h x ∂μ) =
      (normQuotientInf T)^r * (∫x, (T f x)^(s-1)*(T h x) ∂μ) := by
  let S := normQuotientInf T
  let I := ∫x, f x^(r-1)*h x ∂μ
  let J := ∫x, (T f x)^(s-1)*(T h x) ∂μ
  let a := fun t : ℝ => ‖f+t • h‖^r
  let b := fun t : ℝ => ‖T f+t • T h‖^s
  let F := fun t : ℝ => a t-S^r*(b t)^(r/s)
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hsr : s*(r/s) = r := by field_simp
  have hb0 : b 0 = 1 := by simp only [b,zero_smul,add_zero,hun,Real.one_rpow]
  have hF0 : F 0 = 0 := by
    simp only [F,a,hb0,zero_smul,add_zero,hfn,Real.one_rpow,mul_one,S,sub_self]
  have hFnonneg : ∀t, 0 ≤ F t := by
    intro t
    have hlin := normQuotientInf_mul_image_le T hT (f+t • h)
    have hpow := Real.rpow_le_rpow (mul_nonneg hS.le (norm_nonneg _)) hlin hr0.le
    rw [Real.mul_rpow hS.le (norm_nonneg _)] at hpow
    have hbe : (b t)^(r/s) = ‖T (f+t • h)‖^r := by
      dsimp [b]
      rw [←Real.rpow_mul (norm_nonneg _),hsr,map_add,map_smul]
    dsimp [F,a]
    rw [hbe]
    exact sub_nonneg.mpr hpow
  have ha : HasDerivAt a (r*I) 0 :=
    hasDerivAt_lp_norm_rpow_nonnegative_line μ hr f h hf
  have hb : HasDerivAt b (s*J) 0 :=
    hasDerivAt_lp_norm_rpow_nonnegative_line μ hs (T f) (T h) hu
  have hbp : HasDerivAt (fun t : ℝ => (b t)^(r/s)) (r*J) 0 := by
    have hh := (Real.hasDerivAt_rpow_const (p := r/s)
      (Or.inl (by rw [hb0]; exact one_ne_zero))).comp 0 hb
    convert! hh using 1
    rw [hb0,Real.one_rpow,mul_one]
    field_simp
  have hderiv : HasDerivAt F (r*I-S^r*(r*J)) 0 := ha.sub (hbp.const_mul (S^r))
  have hmin : IsLocalMin F 0 := by
    apply Filter.Eventually.of_forall
    intro t
    rw [hF0]
    exact hFnonneg t
  have hz := hmin.hasDerivAt_eq_zero hderiv
  dsimp [I,J,S] at hz ⊢
  nlinarith

end PlanarPDE.LeastEnergy
