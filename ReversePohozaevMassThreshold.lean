import ReversePohozaevDiskPolar
import ReversePohozaevCircularPowerLower
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace RadialPower.ReversePohozaev
open RadialPower.ReducedEquations RadialPower.ProjectedLinear
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem actual_angular_integral_continuous {f : Plane → ℝ} (hf : Continuous f) :
    Continuous (fun r : ℝ => ∫ θ in -Real.pi..Real.pi, f (physicalCircle (0:Plane) r θ)) := by
  have hc : Continuous (fun z : ℝ × ℝ => physicalCircle (0:Plane) z.1 z.2) := by
    have hp : Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
      simp only [Complex.polarCoord_symm_apply]
      fun_prop
    simpa only [physicalCircle,Function.comp_def,Prod.mk.eta] using
      (physicalComplexChart_continuous (0:Plane)).comp hp
  have hh : Continuous (Function.uncurry (fun r θ : ℝ => f (physicalCircle (0:Plane) r θ))) :=
    hf.comp hc
  have hp := continuous_parametric_integral_of_continuous (μ := volume) hh
    (isCompact_Icc : IsCompact (Icc (-Real.pi) Real.pi))
  have he : (fun r : ℝ => ∫ θ in -Real.pi..Real.pi, f (physicalCircle (0:Plane) r θ)) =
      (fun r : ℝ => ∫ θ in Icc (-Real.pi) Real.pi, f (physicalCircle (0:Plane) r θ)) := by
    funext r
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
      ←integral_Icc_eq_integral_Ioc]
  rw [he]
  exact hp

/-- Finite exponential mass rules out a total nonnegative Poisson source
mass of 4pi or less, without radial symmetry or gradient asymptotics. -/
theorem actual_nonradial_source_mass_gt_two {u f : Plane → ℝ}
    (hu : ContDiff ℝ 2 u) (heq : ∀ x, -Laplacian.laplacian u x = f x)
    (hf : Integrable f) (hfn : ∀ x, 0 ≤ f x)
    (heint : Integrable (fun x => Real.exp (u x))) :
    2 < (∫ x, f x)/(2*Real.pi) := by
  by_contra hnot
  have hm := le_of_not_gt hnot
  let K := 2*Real.pi*Real.exp (circularMean u 1)
  have hK : 0 < K := by dsimp [K]; positivity
  let M := ∫ x, Real.exp (u x)
  have hM : 0 ≤ M := integral_nonneg (fun x => (Real.exp_pos (u x)).le)
  let R := Real.exp (M/K+1)
  have hR : 1 ≤ R := Real.one_le_exp_iff.mpr (by positivity)
  have hR0 : 0 < R := by linarith
  let g := fun r : ℝ => r*(∫ θ in -Real.pi..Real.pi, Real.exp (u (physicalCircle (0:Plane) r θ)))
  have hgc : Continuous g := continuous_id.mul
    (actual_angular_integral_continuous (Real.continuous_exp.comp hu.continuous))
  have hki : IntervalIntegrable (fun r : ℝ => K/r) volume 1 R := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.div continuousOn_id
    intro r hr
    have hr1 : 1 ≤ r := (uIcc_of_le hR ▸ hr).1
    change r ≠ 0
    linarith
  have hlo : (∫ r in (1:ℝ)..R, K/r) ≤ ∫ r in (1:ℝ)..R, g r := by
    apply intervalIntegral.integral_mono_on hR hki (hgc.intervalIntegrable _ _)
    intro r hr
    exact actual_circular_mass_lower_of_small_source hu heq hf hfn hm hr.1
  have hlog : (∫ r in (1:ℝ)..R, K/r) = K*Real.log R := by
    simp_rw [div_eq_mul_inv]
    rw [intervalIntegral.integral_const_mul,integral_inv_of_pos (by norm_num) hR0,div_one]
  rw [hlog] at hlo
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hgc.intervalIntegrable 0 1) (hgc.intervalIntegrable 1 R)
  have hball (t : ℝ) (ht : 0 ≤ t) :
      (∫ r in 0..t, g r) = ∫ x in closedBall (0:Plane) t, Real.exp (u x) :=
    (actual_disk_polar_integral (Real.continuous_exp.comp hu.continuous) ht).symm
  rw [hball 1 (by norm_num),hball R hR0.le] at hadd
  have hb : (∫ x in closedBall (0:Plane) R, Real.exp (u x)) ≤ M :=
    setIntegral_le_integral heint (Eventually.of_forall fun x => (Real.exp_pos (u x)).le)
  have hb1 : 0 ≤ ∫ x in closedBall (0:Plane) 1, Real.exp (u x) :=
    integral_nonneg (fun x => (Real.exp_pos (u x)).le)
  have hrlog : Real.log R = M/K+1 := Real.log_exp _
  rw [hrlog] at hlo
  have hkcancel : K*(M/K+1) = M+K := by field_simp
  rw [hkcancel] at hlo
  linarith

theorem actual_entire_exponential_masses_gt_two {u v : Plane → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hpu : ∀ x, -Laplacian.laplacian u x = Real.exp (v x))
    (hpv : ∀ x, -Laplacian.laplacian v x = Real.exp (u x))
    (hiu : Integrable (fun x => Real.exp (u x)))
    (hiv : Integrable (fun x => Real.exp (v x))) :
    2 < (∫ x, Real.exp (v x))/(2*Real.pi) ∧
      2 < (∫ x, Real.exp (u x))/(2*Real.pi) :=
  ⟨actual_nonradial_source_mass_gt_two hu hpu hiv (fun x => (Real.exp_pos (v x)).le) hiu,
    actual_nonradial_source_mass_gt_two hv hpv hiu (fun x => (Real.exp_pos (u x)).le) hiv⟩

end RadialPower.ReversePohozaev
