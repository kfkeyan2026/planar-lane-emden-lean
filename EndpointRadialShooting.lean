import EndpointRadialParameter
import RadialMassCoordinateBasic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology ENNReal
noncomputable section

namespace EndpointRadial

/-- The positive-tau endpoint system is an actual shooting solution after
adding log(tau) to its first component. -/
def Solution.asShooting {tau : ℝ} (sol : Solution tau) (htau : 0 < tau) :
    RadialShooting.Solution (Real.log tau) where
  u := fun r => Real.log tau+sol.z r
  v := sol.w
  du := sol.dz
  dv := sol.dw
  equation_u := sol.equation_z.const_add (Real.log tau)
  equation_v := sol.equation_w.congr_source (by
    intro r _
    simp only [Real.exp_add,Real.exp_log htau])
  initial_u := by simp only [sol.initial_z,add_zero]
  initial_v := sol.initial_w
  initial_du := sol.initial_dz
  initial_dv := sol.initial_dw

theorem Solution.agrees_shooting {tau : ℝ} (sol : Solution tau) (htau : 0 < tau) :
    ∀ r ≥ 0, Real.log tau+sol.z r = (RadialShooting.globalSolution (Real.log tau)).u r ∧
      sol.w r = (RadialShooting.globalSolution (Real.log tau)).v r :=
  RadialShooting.solution_unique (sol.asShooting htau) _

/-- This definition records infinity and gives zero at tau=0 without
replacing a divergent real integral by its default value. -/
def massB {tau : ℝ} (sol : Solution tau) : ℝ≥0∞ :=
  ∫⁻ r in Ioi 0,ENNReal.ofReal (r*(tau*Real.exp (sol.z r)))

theorem massB_zero (sol : Solution 0) : massB sol=0 := by
  simp [massB]

theorem massB_eq_shooting {tau : ℝ} (sol : Solution tau) (htau : 0 < tau) :
    massB sol = extendedRadialMass (sol.asShooting htau).u := by
  unfold massB extendedRadialMass
  simp only [Solution.asShooting,Real.exp_add,Real.exp_log htau]

theorem massB_ne_top_iff {tau : ℝ} (sol : Solution tau) (htau : 0 < tau) :
    massB sol ≠ ⊤ ↔ IntegrableOn (fun r => r*(tau*Real.exp (sol.z r))) (Ioi 0) := by
  rw [massB_eq_shooting sol htau]
  have hh := extended_radial_mass_ne_top_iff (sol.asShooting htau).equation_u.continuous
  simpa only [Solution.asShooting,Real.exp_add,Real.exp_log htau] using hh

theorem massB_eq_integral {tau : ℝ} (sol : Solution tau) (htau : 0 < tau)
    (hi : IntegrableOn (fun r => r*(tau*Real.exp (sol.z r))) (Ioi 0)) :
    massB sol = ENNReal.ofReal (∫ r in Ioi 0,r*(tau*Real.exp (sol.z r))) := by
  rw [massB_eq_shooting sol htau]
  have hi' : IntegrableOn (fun r => r*Real.exp ((sol.asShooting htau).u r)) (Ioi 0) := by
    simpa only [Solution.asShooting,Real.exp_add,Real.exp_log htau] using hi
  simpa only [Solution.asShooting,Real.exp_add,Real.exp_log htau] using
    extended_radial_mass_eq_integral hi'

theorem shifted_ordering {tau sigma : ℝ} (a : Solution tau) (b : Solution sigma)
    (htau : 0 < tau) (h : tau < sigma) : ∀ r > 0,
    Real.log tau+a.z r < Real.log sigma+b.z r ∧ b.w r < a.w r := by
  have hsigma := htau.trans h
  have hh := (solution_ordering (a.asShooting htau) (b.asShooting hsigma)
    (Real.log_lt_log htau h)).1
  intro r hr
  have hh' := hh r hr
  change Real.log tau+a.z r < Real.log sigma+b.z r ∧ b.w r < a.w r
  change Real.log sigma-Real.log tau < (Real.log sigma+b.z r)-(Real.log tau+a.z r) ∧
    0 < a.w r-b.w r at hh'
  exact ⟨by linarith [hh'.1,Real.log_lt_log htau h],by linarith [hh'.2]⟩

theorem finite_massB_strict {tau sigma : ℝ} (a : Solution tau) (b : Solution sigma)
    (htau : 0 < tau) (h : tau < sigma) (ha : massB a ≠ ⊤) (hb : massB b ≠ ⊤) :
    massB a < massB b := by
  have hsigma := htau.trans h
  have hia := (massB_ne_top_iff a htau).mp ha
  have hib := (massB_ne_top_iff b hsigma).mp hb
  have hlt := integral_strict_mono_positive_halfline hia hib (fun r hr => ?_)
  · rw [massB_eq_integral a htau hia,massB_eq_integral b hsigma hib]
    apply ENNReal.ofReal_lt_ofReal_iff'.mpr
    exact ⟨hlt,integral_pos_on_positive_halfline hib (fun r hr => by positivity)⟩
  · have he := Real.exp_lt_exp.mpr (shifted_ordering a b htau h r hr).1
    rw [Real.exp_add,Real.exp_add,Real.exp_log htau,Real.exp_log hsigma] at he
    exact mul_lt_mul_of_pos_left he hr

theorem positive_finite_massB_injective {tau sigma : ℝ} (a : Solution tau) (b : Solution sigma)
    (htau : 0 ≤ tau) (hsigma : 0 ≤ sigma)
    (hpos : 0 < massB a) (hfinite : massB a ≠ ⊤) (heq : massB a=massB b) : tau=sigma := by
  have ht : 0 < tau := by
    by_contra h
    have hz : tau=0 := by linarith
    subst tau
    rw [massB_zero] at hpos
    exact (lt_irrefl _) hpos
  have hs : 0 < sigma := by
    by_contra h
    have hz : sigma=0 := by linarith
    subst sigma
    rw [massB_zero] at heq
    rw [heq] at hpos
    exact (lt_irrefl _) hpos
  have hb : massB b ≠ ⊤ := by rw [←heq]; exact hfinite
  rcases lt_trichotomy tau sigma with h | h | h
  · have hh := finite_massB_strict a b ht h hfinite hb
    rw [heq] at hh
    exact False.elim ((lt_irrefl _) hh)
  · exact h
  · have hh := finite_massB_strict b a hs h hb hfinite
    rw [heq] at hh
    exact False.elim ((lt_irrefl _) hh)

end EndpointRadial

#print axioms EndpointRadial.Solution.asShooting
#print axioms EndpointRadial.Solution.agrees_shooting
#print axioms EndpointRadial.massB_zero
#print axioms EndpointRadial.massB_eq_shooting
#print axioms EndpointRadial.massB_ne_top_iff
#print axioms EndpointRadial.massB_eq_integral
#print axioms EndpointRadial.shifted_ordering
#print axioms EndpointRadial.finite_massB_strict
#print axioms EndpointRadial.positive_finite_massB_injective
