import LinearFinitePotentialConvergence
import LinearActualCoefficientLimits
import LinearPoissonClassicalLimit
import ResidualPhysicalPotential

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory RadialShooting
open scoped Topology
namespace RadialPower.LinearInverse
open ProjectionCell ProjectedLinear Residual
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Actual physical potential prefactors converge to the literal ratios of
the two manuscript translation amplitudes. -/
theorem actual_potential_prefactors_tendsto {p κ ell:ℕ→ℝ} {κ₀ k₀ k₁ H:ℝ}
    (hk₀:0<k₀) (hk:k₀≤k₁) (hH:0≤H)
    (hp:Tendsto p atTop atTop) (hκ:Tendsto κ atTop (𝓝 κ₀))
    (hκI:∀n,κ n∈Icc k₀ k₁) (hell:∀n,|ell n|≤H) (hκ₀:0<κ₀) :
    Tendsto (fun n=>p n*amplitudeU (p n) (κ n*p n) (p n*concentrationRate (κ n)+ell n)/
      ((κ n*p n)*amplitudeV (p n) (κ n*p n) (p n*concentrationRate (κ n)+ell n)))
      atTop (𝓝 (translationCoefficientU κ₀/translationCoefficientV κ₀)) ∧
    Tendsto (fun n=>(κ n*p n)*amplitudeV (p n) (κ n*p n) (p n*concentrationRate (κ n)+ell n)/
      (p n*amplitudeU (p n) (κ n*p n) (p n*concentrationRate (κ n)+ell n)))
      atTop (𝓝 (translationCoefficientV κ₀/translationCoefficientU κ₀)) := by
  have hc:=actual_translation_coefficients_tendsto hk₀ hk hH hp hκ hκI hell hκ₀
  have hcu:0<translationCoefficientU κ₀ := div_pos (Real.exp_pos _) hκ₀
  have hcv:0<translationCoefficientV κ₀ := Real.exp_pos _
  constructor
  · apply (hc.1.div hc.2 hcv.ne').congr'
    filter_upwards [hp.eventually (eventually_gt_atTop 0)] with n hn
    simp only [Pi.div_apply]
    rw [div_div]
    symm
    calc
      _ = p n*amplitudeU (p n) (κ n*p n) (p n*concentrationRate (κ n)+ell n)/
          (p n*(κ n*amplitudeV (p n) (κ n*p n) (p n*concentrationRate (κ n)+ell n))) := by ring
      _ = _ := mul_div_mul_left _ _ hn.ne'
  · apply (hc.2.div hc.1 hcu.ne').congr'
    filter_upwards [hp.eventually (eventually_gt_atTop 0)] with n hn
    simp only [Pi.div_apply]
    rw [div_div_eq_mul_div]
    symm
    calc
      _ = p n*(amplitudeV (p n) (κ n*p n) (p n*concentrationRate (κ n)+ell n)*κ n)/
          (p n*amplitudeU (p n) (κ n*p n) (p n*concentrationRate (κ n)+ell n)) := by ring
      _ = _ := mul_div_mul_left _ _ hn.ne'

/-- Actual own-cell potentials at the moving physical scale converge
uniformly on every fixed rescaled ball, including the exact amplitude ratios. -/
theorem actual_own_potentials_tendsto_locally_uniform
    {p κ t ell:ℕ→ℝ} {κ₀ k₀ k₁ H:ℝ}
    (hk₀:0<k₀) (hk:k₀≤k₁) (hH:0≤H)
    (hp:Tendsto p atTop atTop) (hκ:Tendsto κ atTop (𝓝 κ₀))
    (hκI:∀n,κ n∈Icc k₀ k₁) (ht:∀n,|t n|≤H) (hell:∀n,|ell n|≤H)
    (hκ₀:0<κ₀)
    (a:∀n,PowerSolution (p n) (κ n*p n) (massRatioParameter globalSolution (κ n)+t n/p n))
    (R:ℝ) :
    TendstoUniformlyOn (fun n (x:E)=>
      (Real.exp (-(p n*concentrationRate (κ n)+ell n)))^2*
        physicalPotentialFromV (p n) (κ n*p n) (p n*concentrationRate (κ n)+ell n) ((a n).v ‖x‖))
      (fun x=>translationCoefficientU κ₀/translationCoefficientV κ₀*
        Real.exp ((globalSolution (massRatioParameter globalSolution κ₀)).v ‖x‖))
      atTop (closedBall 0 R) ∧
    TendstoUniformlyOn (fun n (x:E)=>
      (Real.exp (-(p n*concentrationRate (κ n)+ell n)))^2*
        physicalPotentialFromU (p n) (κ n*p n) (p n*concentrationRate (κ n)+ell n) ((a n).u ‖x‖))
      (fun x=>translationCoefficientV κ₀/translationCoefficientU κ₀*
        Real.exp ((globalSolution (massRatioParameter globalSolution κ₀)).u ‖x‖))
      atTop (closedBall 0 R) := by
  have hq:Tendsto (fun n=>κ n*p n) atTop atTop := hκ.pos_mul_atTop hκ₀ hp
  have hs:=matching_central_parameter_tendsto hp hκ hκ₀ ht
  have hv:=finite_potential_tendsto_locally_uniform a hp hq hs
  have hc:=actual_potential_prefactors_tendsto hk₀ hk hH hp hκ hκI hell hκ₀
  let sol:=globalSolution (massRatioParameter globalSolution κ₀)
  have hvC:Continuous (fun x:E=>Real.exp (sol.v ‖x‖)) := by
    apply Real.continuous_exp.comp
    exact continuousOn_univ.mp (sol.equation_v.continuous.comp continuous_norm.continuousOn
      (fun x _=>norm_nonneg x))
  have huC:Continuous (fun x:E=>Real.exp (sol.u ‖x‖)) := by
    apply Real.continuous_exp.comp
    exact continuousOn_univ.mp (sol.equation_u.continuous.comp continuous_norm.continuousOn
      (fun x _=>norm_nonneg x))
  have hu:=local_uniform_product continuous_const hvC
    (fun r=>hc.1.tendstoUniformlyOn_const (closedBall (0:E) r)) (fun r=>(hv r).1)
  have hw:=local_uniform_product continuous_const huC
    (fun r=>hc.2.tendstoUniformlyOn_const (closedBall (0:E) r)) (fun r=>(hv r).2)
  constructor
  · apply (hu R).congr
    filter_upwards [hp.eventually (eventually_gt_atTop 1),hq.eventually (eventually_gt_atTop 1)] with n hn hm
    intro x _hx
    exact (actual_physical_power_factors hn hm _ ((a n).v ‖x‖) ((a n).u ‖x‖)).2.2.1.symm
  · apply (hw R).congr
    filter_upwards [hp.eventually (eventually_gt_atTop 1),hq.eventually (eventually_gt_atTop 1)] with n hn hm
    intro x _hx
    exact (actual_physical_power_factors hn hm _ ((a n).v ‖x‖) ((a n).u ‖x‖)).2.2.2.symm

end RadialPower.LinearInverse
