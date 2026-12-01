import FinitePowerExistence
import RadialPositiveFlux

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology

namespace RadialPower

theorem PowerSolution.negative_equation_u {p q s : ℝ} (sol : PowerSolution p q s) :
    RegularEquation (fun r => -sol.u r) (fun r => -sol.du r)
      (fun r => powerSource p (sol.v r)) := by
  simpa only [neg_neg] using sol.equation_u.neg

theorem PowerSolution.negative_equation_v {p q s : ℝ} (sol : PowerSolution p q s) :
    RegularEquation (fun r => -sol.v r) (fun r => -sol.dv r)
      (fun r => powerSource q (sol.u r)) := by
  simpa only [neg_neg] using sol.equation_v.neg

theorem PowerSolution.strict_and_limits {p q s : ℝ} (sol : PowerSolution p q s)
    (hq : 0 < q) (hs : -q<s) :
    StrictAntiOn sol.u (Ici 0) ∧ StrictAntiOn sol.v (Ici 0) ∧
    Tendsto sol.u atTop atBot ∧ Tendsto sol.v atTop atBot ∧
    (∀ r > 0, 0 < -r*sol.du r ∧ 0 < -r*sol.dv r) := by
  have hfu : 0 < powerSource p (sol.v 0) := by rw [sol.initial_v,powerSource_at_zero]; norm_num
  have hfv : 0 < powerSource q (sol.u 0) := by rw [sol.initial_u]; exact powerSource_pos hq hs
  have hu := sol.negative_equation_u.strictMono_of_center (fun r _ => powerSource_nonneg _ _) hfu
  have hv := sol.negative_equation_v.strictMono_of_center (fun r _ => powerSource_nonneg _ _) hfv
  have hlimU := sol.negative_equation_u.tendsto_atTop_of_center (fun r _ => powerSource_nonneg _ _) hfu
  have hlimV := sol.negative_equation_v.tendsto_atTop_of_center (fun r _ => powerSource_nonneg _ _) hfv
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x hx y hy hxy
    have hh := hu hx hy hxy
    change -sol.u x < -sol.u y at hh
    linarith
  · intro x hx y hy hxy
    have hh := hv hx hy hxy
    change -sol.v x < -sol.v y at hh
    linarith
  · simpa only [Function.comp_def,neg_neg] using tendsto_neg_atTop_atBot.comp hlimU
  · simpa only [Function.comp_def,neg_neg] using tendsto_neg_atTop_atBot.comp hlimV
  · intro r hr
    have hdu := sol.negative_equation_u.slope_pos_of_center (fun t _ => powerSource_nonneg _ _) hfu hr
    have hdv := sol.negative_equation_v.slope_pos_of_center (fun t _ => powerSource_nonneg _ _) hfv hr
    constructor
    · simpa only [neg_mul,mul_neg] using mul_pos hr hdu
    · simpa only [neg_mul,mul_neg] using mul_pos hr hdv

theorem PowerSolution.eventually_below_thresholds {p q s : ℝ} (sol : PowerSolution p q s)
    (hp : 0 < p) (hq : 0 < q) (hs : -q<s) :
    ∃ R > 0, ∀ r ≥ R,
      sol.u r < -q ∧ sol.v r < -p ∧
      powerSource p (sol.v r)=0 ∧ powerSource q (sol.u r)=0 := by
  have hl := sol.strict_and_limits hq hs
  have he := (hl.2.2.1.eventually (eventually_lt_atBot (-q))).and
    (hl.2.2.2.1.eventually (eventually_lt_atBot (-p)))
  obtain ⟨R,hR⟩ := eventually_atTop.mp he
  refine ⟨max R 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro r hr
  have hh := hR r ((le_max_left _ _).trans hr)
  exact ⟨hh.1,hh.2,powerSource_zero hp hh.2.le,powerSource_zero hq hh.1.le⟩

end RadialPower

#print axioms RadialPower.PowerSolution.negative_equation_u
#print axioms RadialPower.PowerSolution.negative_equation_v
#print axioms RadialPower.PowerSolution.strict_and_limits
#print axioms RadialPower.PowerSolution.eventually_below_thresholds
