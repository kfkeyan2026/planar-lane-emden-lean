import PaperMorseScaledCutoff
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric MeasureTheory InnerProductSpace
open scoped Topology
namespace PlanarArxiv.MorseSphere
open RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem fixed_cutoff_commutator_global {χ:E→ℝ} (hχ:ContDiff ℝ 2 χ)
    (hin:∀x,‖x‖<1→χ x=1) (hout:∀x,2≤‖x‖→χ x=0) :
    ∃K:ℝ,0<K ∧∀ψ:E→ℝ,∀H:ℝ,ContDiff ℝ 1 ψ→0≤H→
      (∀x,1≤‖x‖→‖x‖≤2→|ψ x|+‖fderiv ℝ ψ x‖≤H)→
      Integrable (fun x=>|cutoffCommutator χ ψ x|) ∧
        (∫x,|cutoffCommutator χ ψ x|)≤K*H := by
  obtain ⟨K,hK,hbound⟩:=fixed_cutoff_commutator_integral
    (isBounded_closedBall (x:=(0:E)) (r:=3)) hχ hin hout
  refine ⟨K,hK,?_⟩
  intro ψ H hψ hH hann
  have hz:cutoffCommutator χ (fun _:E=>0)=fun _:E=>0:=by
    funext x
    simp [cutoffCommutator]
  have hh:=hbound 0 ψ (fun _=>0) H hψ contDiff_const hH (by
    intro x hx hx'
    simpa using hann x (by simpa using hx) (by simpa using hx'))
  simp only [sub_zero,hz,abs_zero,add_zero] at hh
  have he:(closedBall (0:E) 3).indicator (fun x=>|cutoffCommutator χ ψ x|)=
      fun x=>|cutoffCommutator χ ψ x|:=by
    funext x
    by_cases hx:x∈closedBall (0:E) 3
    · exact indicator_of_mem hx _
    rw [indicator_of_notMem hx]
    have hx':3<‖x‖:=by simpa only [mem_closedBall,dist_zero_right,not_le] using hx
    have hh:=fixed_cutoff_commutator_zero hin hout (0:E) x (Or.inr (by simpa using (show 2<‖x‖ by linarith))) ψ
    simp only [sub_zero] at hh
    rw [hh,abs_zero]
  refine ⟨by rw [←he]; exact hh.1.integrable_indicator measurableSet_closedBall,?_⟩
  rw [←he,integral_indicator measurableSet_closedBall]
  exact hh.2

/-- A bounded test with first-order decay has an actual cutoff commutator
whose global L1 norm tends to zero. No derivative bound on the solution
paired with this commutator is used. -/
theorem scaled_cutoff_commutator_integral_decay {χ:E→ℝ} (hχ:ContDiff ℝ 2 χ)
    (hin:∀x,‖x‖<1→χ x=1) (hout:∀x,2≤‖x‖→χ x=0) :
    ∃K:ℝ,0<K ∧∀ψ:E→ℝ,∀C:ℝ,ContDiff ℝ 1 ψ→0≤C→
      (∀x,|ψ x|≤C/(1+‖x‖))→
      (∀x,‖fderiv ℝ ψ x‖≤C/(1+‖x‖)^2)→∀R:ℝ,1≤R→
      Integrable (fun x=>|cutoffCommutator (fun y:E=>χ (R⁻¹ • y)) ψ x|) ∧
        (∫x,|cutoffCommutator (fun y:E=>χ (R⁻¹ • y)) ψ x|)≤K*C/R := by
  obtain ⟨K,hK,hbound⟩:=fixed_cutoff_commutator_global hχ hin hout
  refine ⟨2*K,by positivity,?_⟩
  intro ψ C hψ hC hval hD R hR
  have hR0:0<R:=zero_lt_one.trans_le hR
  let Ψ:E→ℝ:=fun x=>ψ (R • x)
  have hΨ:ContDiff ℝ 1 Ψ:=hψ.comp (contDiff_id.const_smul R)
  have hb:=hbound Ψ (2*C/R) hΨ (by positivity) (fun x hx _=>
    rescaled_annular_decay hψ hC hR hval hD hx)
  let F:E→ℝ:=fun x=>|cutoffCommutator (fun y:E=>χ (R⁻¹ • y)) ψ x|
  have he (y:E):F (R • y)=R⁻¹^2*|cutoffCommutator χ Ψ y|:=by
    dsimp only [F,Ψ]
    rw [cutoffCommutator_dilation hχ hψ hR0,abs_mul,abs_of_nonneg (sq_nonneg _)]
  have hi:Integrable F:=by
    apply (integrable_comp_smul_iff (volume:Measure E) F hR0.ne').mp
    simpa only [he] using hb.1.const_mul (R⁻¹^2)
  refine ⟨hi,?_⟩
  have hscale:=Measure.integral_comp_smul_of_nonneg (volume:Measure E) F R (hR:=hR0.le)
  have hdim:Module.finrank ℝ E=2:=by simp
  simp only [hdim,smul_eq_mul] at hscale
  have heint:(∫x,F x)=∫x,|cutoffCommutator χ Ψ x|:=by
    simp_rw [he] at hscale
    rw [integral_const_mul,inv_pow] at hscale
    exact (mul_left_cancel₀ (inv_ne_zero (pow_ne_zero 2 hR0.ne')) hscale).symm
  change (∫x,F x)≤_
  rw [heint]
  calc
    _≤K*(2*C/R):=hb.2
    _=(2*K)*C/R:=by ring

end PlanarArxiv.MorseSphere
