import FiniteTailQuantitative
import FiniteExpansionUniformFamily
import FinitePowerTail

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section

namespace RadialPower

/-- A single original-p cutoff and the fixed radius 1 give the actual
finite-family far field on the same J, including true radial derivatives.
All global moments and all displayed tail integrals are absolutely integrable. -/
theorem ExpansionParameterInterval.uniform_far_field {k₀ k₁ m l u : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hm : 2 < m) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ s : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → s ∈ Icc l u →
      1 < p ∧ 1 < κ*p ∧ ∀ a : PowerSolution p (κ*p) s,
      IntegrableOn (fun t => t*powerSource p (a.v t)) (Ioi 0) ∧
      IntegrableOn (fun t => t*powerSource (κ*p) (a.u t)) (Ioi 0) ∧
      IntegrableOn (fun t => t*Real.log t*powerSource p (a.v t)) (Ioi 0) ∧
      IntegrableOn (fun t => t*Real.log t*powerSource (κ*p) (a.u t)) (Ioi 0) ∧
      ∀ r ≥ 1,
      IntegrableOn (fun t => |t*Real.log (t/r)*powerSource p (a.v t)|) (Ioi r) ∧
      IntegrableOn (fun t => |t*powerSource p (a.v t)|) (Ioi r) ∧
      IntegrableOn (fun t => |t*Real.log (t/r)*powerSource (κ*p) (a.u t)|) (Ioi r) ∧
      IntegrableOn (fun t => |t*powerSource (κ*p) (a.u t)|) (Ioi r) ∧
      |a.u r+massA a*Real.log r-tailC a|+
        |a.v r+massB a*Real.log r-tailD a| ≤ C*r^(2-m) ∧
      |deriv a.u r+massA a/r|+|deriv a.v r+massB a/r| ≤ C*r^(1-m) := by
  obtain ⟨P,D,_K,hP,hD,_hK,hsource⟩ := hJ.uniform_bounds hk₀ hm
  obtain ⟨L,hL,hbound⟩ := regular_equation_uniform_power_tail hm
  refine ⟨P,2*L*D,hP,by positivity,?_⟩
  intro p κ s hp hκ hs
  obtain ⟨hp1,hq1,hstart,hdecay⟩ := hsource p κ s hp hκ hs
  refine ⟨hp1,hq1,?_⟩
  intro a
  have htail := a.exact_logarithmic_tail (zero_lt_one.trans hp1) (zero_lt_one.trans hq1) hstart
  have hiV := htail.1
  have hiU := htail.2.1
  have hjV := htail.2.2.1
  have hjU := htail.2.2.2.1
  have hcV : ContinuousOn (fun t => powerSource p (a.v t)) (Ici 0) := by
    convert! a.equation_u.continuous_source.neg using 1
    funext t
    simp
  have hcU : ContinuousOn (fun t => powerSource (κ*p) (a.u t)) (Ici 0) := by
    convert! a.equation_v.continuous_source.neg using 1
    funext t
    simp
  have hpow (t : ℝ) (ht : 1 ≤ t) : (1+t)^(-m) ≤ t^(-m) :=
    Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le ht) (by linarith) (by linarith)
  have hfV (t : ℝ) (ht : 1 ≤ t) : |powerSource p (a.v t)| ≤ D*t^(-m) := by
    rw [abs_of_nonneg (powerSource_nonneg _ _)]
    have hh := (hdecay a t (zero_le_one.trans ht)).1
    have hD' := mul_le_mul_of_nonneg_left (hpow t ht) hD.le
    linarith [powerSource_nonneg (κ*p) (a.u t)]
  have hfU (t : ℝ) (ht : 1 ≤ t) : |powerSource (κ*p) (a.u t)| ≤ D*t^(-m) := by
    rw [abs_of_nonneg (powerSource_nonneg _ _)]
    have hh := (hdecay a t (zero_le_one.trans ht)).1
    have hD' := mul_le_mul_of_nonneg_left (hpow t ht) hD.le
    linarith [powerSource_nonneg p (a.v t)]
  refine ⟨hiV,hiU,hjV,hjU,?_⟩
  intro r hr
  have hu := hbound D hD.le a.u a.du (fun t => powerSource p (a.v t))
    a.equation_u hcV hiV hjV hfV r hr
  have hv := hbound D hD.le a.v a.dv (fun t => powerSource (κ*p) (a.u t))
    a.equation_v hcU hiU hjU hfU r hr
  refine ⟨hu.1,hu.2.1,hv.1,hv.2.1,?_,?_⟩
  · have hu' := hu.2.2.1
    have hv' := hv.2.2.1
    rw [a.initial_u] at hu'
    rw [a.initial_v,zero_add] at hv'
    change |a.u r+massA a*Real.log r-tailC a| ≤ L*D*r^(2-m) at hu'
    change |a.v r+massB a*Real.log r-tailD a| ≤ L*D*r^(2-m) at hv'
    nlinarith
  · have hu' := hu.2.2.2
    have hv' := hv.2.2.2
    change |deriv a.u r+massA a/r| ≤ L*D*r^(1-m) at hu'
    change |deriv a.v r+massB a/r| ≤ L*D*r^(1-m) at hv'
    nlinarith

end RadialPower

#print axioms RadialPower.ExpansionParameterInterval.uniform_far_field
