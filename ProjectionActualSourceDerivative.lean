import ProjectionActualSlope
import FiniteExpansionArgumentDecayUniform

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology ContDiff
noncomputable section

namespace RadialPower.ProjectionTail

/-- One cutoff and constant control the actual masses, radial slopes,
sources and genuine radial source derivatives for every actual IVP on J. -/
theorem uniform_actual_source_radial_bounds {k₀ k₁ m l u : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hm : 2 < m) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ s : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → s ∈ Icc l u →
      1 < p ∧ 1 < κ*p ∧ -(κ*p) < s ∧ ∀ a : PowerSolution p (κ*p) s,
      0 ≤ massA a ∧ 0 ≤ massB a ∧ massA a+massB a ≤ C ∧ ∀ r ≥ 1,
      |deriv a.u r|+|deriv a.v r| ≤ C/r ∧
      |powerSource p (a.v r)|+|powerSource (κ*p) (a.u r)| ≤ C*r^(-m) ∧
      HasDerivAt (fun t => powerSource p (a.v t))
        (deriv (powerSource p) (a.v r)*deriv a.v r) r ∧
      HasDerivAt (fun t => powerSource (κ*p) (a.u t))
        (deriv (powerSource (κ*p)) (a.u r)*deriv a.u r) r ∧
      |deriv (fun t => powerSource p (a.v t)) r|+
        |deriv (fun t => powerSource (κ*p) (a.u t)) r| ≤ C*r^(-m-1) := by
  obtain ⟨P₀,A,hP₀,hA,hslopes⟩ := uniform_mass_and_slope hJ hk₀ hm
  obtain ⟨P₁,D,hP₁,hD,hargs⟩ := hJ.uniform_shifted_argument_decay hk₀ hm 1 (H := 0) le_rfl
  let C := A+D+A*D+1
  have hCA : A ≤ C := by dsimp [C]; nlinarith [mul_pos hA hD]
  have hCD : D ≤ C := by dsimp [C]; nlinarith [mul_pos hA hD]
  have hCAD : A*D ≤ C := by dsimp [C]; linarith
  refine ⟨max P₀ P₁,C,hP₀.trans_le (le_max_left _ _),by dsimp [C]; positivity,?_⟩
  intro p κ s hp hκ hs
  obtain ⟨hp1,hq1,hstart,ha⟩ := hslopes p κ s ((le_max_left _ _).trans hp) hκ hs
  obtain ⟨_hp,_hq,_hNp,_hNq,hcp,hcq,harg⟩ := hargs p κ s ((le_max_right _ _).trans hp) hκ hs
  refine ⟨hp1,hq1,hstart,?_⟩
  intro a
  obtain ⟨hma,hmb,hmass,hslope⟩ := ha a
  refine ⟨hma,hmb,hmass.trans hCA,?_⟩
  intro r hr
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hpow : (1+r)^(-m) ≤ r^(-m) :=
    Real.rpow_le_rpow_of_nonpos hr0 (by linarith) (by linarith)
  have hzero : |powerSource p (a.v r)|+|powerSource (κ*p) (a.u r)| ≤ D*r^(-m) := by
    have hh := harg a 0 (by omega) r hr0.le 0 0 (by simp) (by simp)
    simp only [iteratedDeriv_zero,add_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hpow hD.le)
  have hone : |deriv (powerSource p) (a.v r)|+|deriv (powerSource (κ*p)) (a.u r)| ≤ D*r^(-m) := by
    have hh := harg a 1 le_rfl r hr0.le 0 0 (by simp) (by simp)
    simp only [iteratedDeriv_one,add_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hpow hD.le)
  have hderV : HasDerivAt (fun t => powerSource p (a.v t))
      (deriv (powerSource p) (a.v r)*deriv a.v r) r := by
    have hh := ((hcp.contDiffAt.differentiableAt (by norm_num)).hasDerivAt).comp r
      (a.equation_v.derivative r hr0.le)
    rwa [a.equation_v.slope_eq_deriv hr0.le] at hh
  have hderU : HasDerivAt (fun t => powerSource (κ*p) (a.u t))
      (deriv (powerSource (κ*p)) (a.u r)*deriv a.u r) r := by
    have hh := ((hcq.contDiffAt.differentiableAt (by norm_num)).hasDerivAt).comp r
      (a.equation_u.derivative r hr0.le)
    rwa [a.equation_u.slope_eq_deriv hr0.le] at hh
  refine ⟨(hslope r hr0).trans (div_le_div_of_nonneg_right hCA hr0.le),
    hzero.trans (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg hr0.le _)),hderV,hderU,?_⟩
  rw [hderV.deriv,hderU.deriv,abs_mul,abs_mul]
  have hprod :
      |deriv (powerSource p) (a.v r)| * |deriv a.v r|+
        |deriv (powerSource (κ*p)) (a.u r)| * |deriv a.u r| ≤
      (|deriv (powerSource p) (a.v r)|+|deriv (powerSource (κ*p)) (a.u r)|)*
        (|deriv a.u r|+|deriv a.v r|) := by
    nlinarith [mul_nonneg (abs_nonneg (deriv (powerSource p) (a.v r))) (abs_nonneg (deriv a.u r)),
      mul_nonneg (abs_nonneg (deriv (powerSource (κ*p)) (a.u r))) (abs_nonneg (deriv a.v r))]
  calc
    _ ≤ _ := hprod
    _ ≤ (D*r^(-m))*(A/r) := mul_le_mul hone (hslope r hr0)
      (add_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg hD.le (Real.rpow_nonneg hr0.le _))
    _ = (A*D)*r^(-m-1) := by rw [Real.rpow_sub_one hr0.ne']; ring
    _ ≤ C*r^(-m-1) := mul_le_mul_of_nonneg_right hCAD (Real.rpow_nonneg hr0.le _)

end RadialPower.ProjectionTail

#print axioms RadialPower.ProjectionTail.uniform_actual_source_radial_bounds
