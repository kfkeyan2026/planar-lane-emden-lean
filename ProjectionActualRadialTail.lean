import ProjectionActualSourceDerivative
import ProjectionRadialTailDerivatives
import FiniteTailUniformFamily

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section

namespace RadialPower.ProjectionTail

/-- Actual finite-IVP logarithmic tail errors through three radial
derivatives, on the same original compact parameter rectangle, with
one cutoff, one constant and the fixed uniform radius one. -/
theorem uniform_actual_radial_tail_through_three {k₀ k₁ m l u : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hm : 2 < m) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ s : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → s ∈ Icc l u →
      1 < p ∧ 1 < κ*p ∧ -(κ*p) < s ∧ ∀ a : PowerSolution p (κ*p) s, ∀ r ≥ 1,
      |a.u r+massA a*Real.log r-tailC a|+
        |a.v r+massB a*Real.log r-tailD a| ≤ C*r^(2-m) ∧
      |deriv a.u r+massA a/r|+|deriv a.v r+massB a/r| ≤ C*r^(1-m) ∧
      |deriv (deriv a.u) r-massA a/r^2|+
        |deriv (deriv a.v) r-massB a/r^2| ≤ C*r^(-m) ∧
      |deriv (deriv (deriv a.u)) r+2*massA a/r^3|+
        |deriv (deriv (deriv a.v)) r+2*massB a/r^3| ≤ C*r^(-m-1) := by
  obtain ⟨P₀,D,hP₀,hD,hsource⟩ := uniform_actual_source_radial_bounds hJ hk₀ hm
  obtain ⟨P₁,E,hP₁,hE,hfirst⟩ := hJ.uniform_far_field hk₀ hm
  let C := 4*(D+E)
  have hEC : E ≤ C := by dsimp [C]; linarith
  refine ⟨max P₀ P₁,C,hP₀.trans_le (le_max_left _ _),by dsimp [C]; positivity,?_⟩
  intro p κ s hp hκ hs
  obtain ⟨hp1,hq1,hstart,ha⟩ := hsource p κ s ((le_max_left _ _).trans hp) hκ hs
  obtain ⟨_hp1,_hq1,hb⟩ := hfirst p κ s ((le_max_right _ _).trans hp) hκ hs
  refine ⟨hp1,hq1,hstart,?_⟩
  intro a r hr
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  obtain ⟨_hsl,hzero,hdV,hdU,hone⟩ := (ha a).2.2.2 r hr
  obtain ⟨_hiV,_hiU,_hjV,_hjU,hfar⟩ := hb a
  have herrors := hfar r hr
  have hvalue := herrors.2.2.2.2.1
  have hder := herrors.2.2.2.2.2
  have hFU : |deriv a.u r+massA a/r| ≤ E*r^(1-m) :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans hder
  have hFV : |deriv a.v r+massB a/r| ≤ E*r^(1-m) :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans hder
  have hSU : |powerSource p (a.v r)| ≤ D*r^(-m) :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans hzero
  have hSV : |powerSource (κ*p) (a.u r)| ≤ D*r^(-m) :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans hzero
  have hDU : |deriv (fun t => powerSource p (a.v t)) r| ≤ D*r^(-m-1) :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans hone
  have hDV : |deriv (fun t => powerSource (κ*p) (a.u t)) r| ≤ D*r^(-m-1) :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans hone
  have hu := radial_second_third_tail_bounds hr0
    (fun t ht => (powerSolution_second_order a ht).1) hdV.differentiableAt hFU hSU hDU
  have hv := radial_second_third_tail_bounds hr0
    (fun t ht => (powerSolution_second_order a ht).2) hdU.differentiableAt hFV hSV hDV
  refine ⟨hvalue.trans (mul_le_mul_of_nonneg_right hEC (Real.rpow_nonneg hr0.le _)),
    hder.trans (mul_le_mul_of_nonneg_right hEC (Real.rpow_nonneg hr0.le _)),?_,?_⟩
  · have hpw := Real.rpow_nonneg hr0.le (-m)
    dsimp [C]
    nlinarith [hu.1,hv.1]
  · dsimp [C]
    nlinarith [hu.2,hv.2]

end RadialPower.ProjectionTail

#print axioms RadialPower.ProjectionTail.uniform_actual_radial_tail_through_three
