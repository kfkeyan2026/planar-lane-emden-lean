import ReversePohozaevInfinityFlux
import ReversePohozaevExponentialIntegral
import ReversePohozaevBoundaryVanishing
import ReversePohozaevActualDecay

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace RadialPower.ReversePohozaev
open RadialPower.ReducedEquations RadialPower.ProjectedLinear
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem entire_circle_traces_continuous {u : Plane → ℝ}
    (hu : ContDiff ℝ 2 u) (r : ℝ) :
    Continuous (fun θ => circleNormalDerivative u (physicalCircle 0 r θ) θ) ∧
    Continuous (fun θ => circleTangentDerivative u (physicalCircle 0 r θ) θ) := by
  have hg : Continuous (fun θ => DeGiorgi.smoothGradField u (physicalCircle 0 r θ)) := by
    simpa only [physicalCircle_eq_circle] using
      (smoothGradField_circle_continuous_of_circle (u:=u) (ξ:=0) (R:=r)
        (fun θ => hu.contDiffAt.of_le (by norm_num)))
  have hp (i : Fin 2) :
      Continuous (fun θ => coordinatePartial u i (physicalCircle 0 r θ)) := by
    have hpi := (EuclideanSpace.proj i).continuous.comp hg
    change Continuous (fun θ => DeGiorgi.smoothGradField u (physicalCircle 0 r θ) i) at hpi
    simpa only [smoothGradField_coordinate] using hpi
  exact ⟨((hp 0).mul Real.continuous_cos).add ((hp 1).mul Real.continuous_sin),
    ((hp 0).neg.mul Real.continuous_sin).add ((hp 1).mul Real.continuous_cos)⟩

theorem actual_entire_cross_flux_add_primitive {u v : Plane → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hpu : ∀x,-Laplacian.laplacian u x=Real.exp (v x))
    (hpv : ∀x,-Laplacian.laplacian v x=Real.exp (u x))
    {R : ℝ} (hR : 0<R) :
    actualCrossFlux u v 0 R + R^2*(∫θ in -Real.pi..Real.pi,
      exponentialEnergy u v (physicalCircle 0 R θ)) =
      2*(∫x in closedBall (0:Plane) R,exponentialEnergy u v x) := by
  have ht := actual_local_exponential_pohozaev (ξ:=0) hR (fun x _=>hu.contDiffAt)
    (fun x _=>hv.contDiffAt) (fun x _=>hpu x) (fun x _=>hpv x)
  have hcu := entire_circle_traces_continuous hu R
  have hcv := entire_circle_traces_continuous hv R
  have hc : Continuous (fun θ=>circleNormalDerivative u (physicalCircle 0 R θ) θ *
      circleNormalDerivative v (physicalCircle 0 R θ) θ -
      circleTangentDerivative u (physicalCircle 0 R θ) θ *
      circleTangentDerivative v (physicalCircle 0 R θ) θ) :=
    (hcu.1.mul hcv.1).sub (hcu.2.mul hcv.2)
  have he : Continuous (fun θ=>exponentialEnergy u v (physicalCircle 0 R θ)) := by
    have hcirc : Continuous (fun θ=>physicalCircle (0:Plane) R θ) := by
      simp_rw [physicalCircle_eq_circle,zero_add]
      change Continuous (R • circleNormal)
      exact circleNormal_continuous.const_smul R
    exact ((Real.continuous_exp.comp hu.continuous).add
      (Real.continuous_exp.comp hv.continuous)).comp hcirc
  calc
    _ = ∫θ in -Real.pi..Real.pi,R^2*(
        circleNormalDerivative u (physicalCircle 0 R θ) θ *
          circleNormalDerivative v (physicalCircle 0 R θ) θ -
        circleTangentDerivative u (physicalCircle 0 R θ) θ *
          circleTangentDerivative v (physicalCircle 0 R θ) θ +
        exponentialEnergy u v (physicalCircle 0 R θ)) := by
      let A := fun θ=>
        circleNormalDerivative u (physicalCircle 0 R θ) θ *
          circleNormalDerivative v (physicalCircle 0 R θ) θ -
        circleTangentDerivative u (physicalCircle 0 R θ) θ *
          circleTangentDerivative v (physicalCircle 0 R θ) θ
      let B := fun θ=>exponentialEnergy u v (physicalCircle 0 R θ)
      have hi : (∫θ in -Real.pi..Real.pi,A θ+B θ)=
          (∫θ in -Real.pi..Real.pi,A θ)+(∫θ in -Real.pi..Real.pi,B θ) :=
        intervalIntegral.integral_add (hc.intervalIntegrable _ _) (he.intervalIntegrable _ _)
      change (∫θ in -Real.pi..Real.pi,R^2*A θ)+R^2*(∫θ in -Real.pi..Real.pi,B θ)=
        ∫θ in -Real.pi..Real.pi,R^2*(A θ+B θ)
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,hi,mul_add]
    _ = _ := ht

/-- The actual nonradial whole-plane mass identity. The uniform gradient
asymptotics are explicit here and must be derived before applying this helper
to an original profile; they are not asserted by finite mass alone here. -/
theorem actual_entire_mass_identity_of_gradient_asymptotics {u v : Plane → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hpu : ∀x,-Laplacian.laplacian u x=Real.exp (v x))
    (hpv : ∀x,-Laplacian.laplacian v x=Real.exp (u x))
    (hIU : Integrable (fun x=>Real.exp (u x)))
    (hIV : Integrable (fun x=>Real.exp (v x)))
    (hgu : ∀ε:ℝ,0<ε→∃T:ℝ,0<T ∧ ∀x:Plane,T≤‖x‖→
      ‖‖x‖ • DeGiorgi.smoothGradField u x +
        ((∫y,Real.exp (v y))/(2*Real.pi)) • (‖x‖⁻¹ • x)‖<ε)
    (hgv : ∀ε:ℝ,0<ε→∃T:ℝ,0<T ∧ ∀x:Plane,T≤‖x‖→
      ‖‖x‖ • DeGiorgi.smoothGradField v x +
        ((∫y,Real.exp (u y))/(2*Real.pi)) • (‖x‖⁻¹ • x)‖<ε) :
    ((∫y,Real.exp (v y))/(2*Real.pi))*((∫y,Real.exp (u y))/(2*Real.pi)) =
      2*(((∫y,Real.exp (v y))/(2*Real.pi))+((∫y,Real.exp (u y))/(2*Real.pi))) := by
  have hFc : Continuous (exponentialEnergy u v) :=
    (Real.continuous_exp.comp hu.continuous).add (Real.continuous_exp.comp hv.continuous)
  have hFi : Integrable (exponentialEnergy u v) := hIU.add hIV
  obtain ⟨R,hR,hRt,hvan⟩ := actual_nonradial_boundary_primitive_vanishing hFc
    (fun x=>add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hFi
  have hflux := actual_cross_flux_limit_at_infinity hu hv hgu hgv R
    (fun n=>lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (hR n)) hRt
  have hcover : AECover volume atTop (fun n:ℕ=>closedBall (0:Plane) (R n)) :=
    aecover_closedBall hRt
  have hmass := (hcover.integral_tendsto_of_countably_generated hFi).const_mul 2
  have hsame := (hflux.add hvan).congr (fun n=>
    actual_entire_cross_flux_add_primitive hu hv hpu hpv
      (lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (hR n)))
  have heq := tendsto_nhds_unique hsame hmass
  simp only [add_zero,exponentialEnergy,integral_add hIU hIV] at heq
  have hpi : Real.pi≠0 := Real.pi_ne_zero
  field_simp at heq ⊢
  nlinarith

/-- Actual entire PDE plus finite mass and explicitly supplied global
source bounds imply the full nonradial mass hyperbola. -/
theorem actual_bounded_entire_pair_mass_identity {u v : Plane → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hpu : ∀x,-Laplacian.laplacian u x=Real.exp (v x))
    (hpv : ∀x,-Laplacian.laplacian v x=Real.exp (u x))
    (hiu : Integrable (fun x=>Real.exp (u x)))
    (hiv : Integrable (fun x=>Real.exp (v x)))
    {Mu Mv : ℝ} (hbu : ∀x,Real.exp (u x)≤Mu) (hbv : ∀x,Real.exp (v x)≤Mv) :
    ((∫y,Real.exp (v y))/(2*Real.pi))*((∫y,Real.exp (u y))/(2*Real.pi)) =
      2*(((∫y,Real.exp (v y))/(2*Real.pi))+((∫y,Real.exp (u y))/(2*Real.pi))) := by
  obtain ⟨A,b,hA,hb,hd⟩ := actual_bounded_entire_pair_decay hu hv hpu hpv hiu hiv hbu hbv
  apply actual_entire_mass_identity_of_gradient_asymptotics hu hv hpu hpv hiu hiv
  · exact actual_poisson_gradient_uniform_at_infinity hu
      (Real.continuous_exp.comp hv.continuous) hiv (fun x=>(Real.exp_pos _).le)
      hpu hiu hA.le hb (fun x=>(hd x).2)
  · exact actual_poisson_gradient_uniform_at_infinity hv
      (Real.continuous_exp.comp hu.continuous) hiu (fun x=>(Real.exp_pos _).le)
      hpv hiv hA.le hb (fun x=>(hd x).1)

end RadialPower.ReversePohozaev
