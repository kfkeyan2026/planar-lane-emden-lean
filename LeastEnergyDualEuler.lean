import LeastEnergyMinimizerVariation
import LeastEnergyLpNorming
import LeastEnergyLpPairing

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace PlanarPDE.LeastEnergy
open PlanarPDE.GreenQuotient

theorem nonnegative_lp_dual_power_exists
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p q : ℝ} (hpq : p.HolderConjugate q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (f : Lp ℝ (ENNReal.ofReal p) μ) (hf : ∀ᵐx∂μ, 0 ≤ f x) :
    ∃g : Lp ℝ (ENNReal.ofReal q) μ, ∀ᵐx∂μ, g x = f x^(p-1) := by
  have hh : 0 < p-1 := sub_pos.mpr hpq.lt
  have hdiv : p/(p-1) = q := hpq.conjugate_eq.symm
  have hexp : ENNReal.ofReal p/ENNReal.ofReal (p-1) = ENNReal.ofReal q := by
    rw [←ENNReal.ofReal_div_of_pos hh,hdiv]
  have hnorm : MemLp (fun x => ‖f x‖^(p-1)) (ENNReal.ofReal q) μ := by
    have ht := (Lp.memLp f).norm_rpow_div (ENNReal.ofReal (p-1))
    simpa only [ENNReal.toReal_ofReal hh.le,hexp] using ht
  have hm : MemLp (fun x => f x^(p-1)) (ENNReal.ofReal q) μ := by
    apply (memLp_congr_ae (g := fun x => f x^(p-1)) ?_).mp hnorm
    filter_upwards [hf] with x hx
    rw [Real.norm_of_nonneg hx]
  exact ⟨hm.toLp _,hm.coeFn_toLp⟩

theorem lp_pairing_separates_right
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p q : ℝ} (hpq : p.HolderConjugate q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    [ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q)]
    (w : Lp ℝ (ENNReal.ofReal q) μ)
    (hz : ∀h : Lp ℝ (ENNReal.ofReal p) μ,
      realLpPairing μ (ENNReal.ofReal p) (ENNReal.ofReal q) h w = 0) : w = 0 := by
  by_contra hw
  obtain ⟨h,_hn,hi⟩ := exists_lp_norming_function μ hpq.symm w hw
  have hh := hz h
  rw [realLpPairing_apply] at hh
  have hzero : ‖w‖ = 0 := by
    rw [←hi]
    simpa only [mul_comm] using hh
  exact hw (norm_eq_zero.mp hzero)

/-- The Euler equation in the dual source space follows from the actual
first variation in every source direction and the genuine adjoint identity. -/
theorem normalized_minimizer_dual_euler
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {r rp s sp : ℝ} (hrrp : r.HolderConjugate rp) (hssp : s.HolderConjugate sp)
    [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal rp)]
    [Fact (1 ≤ ENNReal.ofReal s)] [Fact (1 ≤ ENNReal.ofReal sp)]
    [ENNReal.HolderConjugate (ENNReal.ofReal r) (ENNReal.ofReal rp)]
    [ENNReal.HolderConjugate (ENNReal.ofReal s) (ENNReal.ofReal sp)]
    (T : Lp ℝ (ENNReal.ofReal r) μ →L[ℝ] Lp ℝ (ENNReal.ofReal s) μ)
    (A : Lp ℝ (ENNReal.ofReal sp) μ →L[ℝ] Lp ℝ (ENNReal.ofReal rp) μ)
    (hT : Function.Injective T)
    (hadj : ∀h g, realLpPairing μ (ENNReal.ofReal s) (ENNReal.ofReal sp) (T h) g =
      realLpPairing μ (ENNReal.ofReal r) (ENNReal.ofReal rp) h (A g))
    (f : Lp ℝ (ENNReal.ofReal r) μ)
    (hS : 0 < normQuotientInf T) (hfn : ‖f‖ = normQuotientInf T)
    (hun : ‖T f‖ = 1)
    (hf : ∀ᵐx∂μ, 0 ≤ f x) (hu : ∀ᵐx∂μ, 0 ≤ T f x) :
    ∃g : Lp ℝ (ENNReal.ofReal sp) μ,
      (∀ᵐx∂μ, g x = T f x^(s-1)) ∧
      ∀ᵐx∂μ, f x^(r-1) = (normQuotientInf T)^r*A g x := by
  obtain ⟨v,hv⟩ := nonnegative_lp_dual_power_exists μ hrrp f hf
  obtain ⟨g,hg⟩ := nonnegative_lp_dual_power_exists μ hssp (T f) hu
  let C := realLpPairing μ (ENNReal.ofReal r) (ENNReal.ofReal rp)
  let B := realLpPairing μ (ENNReal.ofReal s) (ENNReal.ofReal sp)
  have hid : ∀h, C h v = (normQuotientInf T)^r*C h (A g) := by
    intro h
    have hvar := normalized_minimizer_integral_euler μ hrrp.lt hssp.lt T hT f hS hfn hun hf hu h
    have hvint : C h v = ∫x, f x^(r-1)*h x ∂μ := by
      change realLpPairing μ (ENNReal.ofReal r) (ENNReal.ofReal rp) h v = _
      rw [realLpPairing_apply]
      apply integral_congr_ae
      filter_upwards [hv] with x hx
      rw [hx,mul_comm]
    have hgint : B (T h) g = ∫x,T f x^(s-1)*T h x ∂μ := by
      change realLpPairing μ (ENNReal.ofReal s) (ENNReal.ofReal sp) (T h) g = _
      rw [realLpPairing_apply]
      apply integral_congr_ae
      filter_upwards [hg] with x hx
      rw [hx,mul_comm]
    rw [hvint,hvar,←hgint]
    exact congrArg ((normQuotientInf T)^r * ·) (hadj h g)
  have heq : v = (normQuotientInf T)^r • A g := by
    apply sub_eq_zero.mp
    apply lp_pairing_separates_right μ hrrp
    intro h
    change C h (v-(normQuotientInf T)^r • A g) = 0
    rw [map_sub,map_smul,smul_eq_mul,hid h,sub_self]
  refine ⟨g,hg,?_⟩
  filter_upwards [hv,Lp.coeFn_smul ((normQuotientInf T)^r) (A g)] with x hx hs
  rw [←hx,heq,hs]
  rfl

end PlanarPDE.LeastEnergy
