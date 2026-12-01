import KnownEntireActualLogAsymptotics
import NormalizedBoundaryReflection

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology
namespace PlanarPDE.KnownEntire
open NormalizedBoundary

theorem logarithmic_norm_difference_tendsto {T : Plane → Plane} {C : ℝ}
    (_hC : 0 ≤ C) (hT : ∀ x, |‖T x‖-‖x‖|≤C) :
    Tendsto (fun x : Plane => Real.log (1+‖T x‖)-Real.log (1+‖x‖))
      (cocompact Plane) (𝓝 0) := by
  have ht : Tendsto (fun x : Plane => 1+‖x‖) (cocompact Plane) atTop :=
    tendsto_atTop_add_const_left _ 1 tendsto_norm_cocompact_atTop
  have hi := tendsto_inv_atTop_zero.comp ht
  have hc : Tendsto (fun x : Plane => C/(1+‖x‖)) (cocompact Plane) (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero,div_eq_mul_inv] using hi.const_mul C
  have hq : Tendsto (fun x : Plane => (1+‖T x‖)/(1+‖x‖)-1)
      (cocompact Plane) (𝓝 0) := by
    apply squeeze_zero_norm' _ hc
    exact Eventually.of_forall fun x=>by
      have hx : 0<1+‖x‖ := by positivity
      have he : (1+‖T x‖)/(1+‖x‖)-1=(‖T x‖-‖x‖)/(1+‖x‖) := by
        field_simp
        ring
      rw [he,Real.norm_eq_abs,abs_div,abs_of_pos hx]
      exact div_le_div_of_nonneg_right (hT x) hx.le
  have hratio : Tendsto (fun x : Plane => (1+‖T x‖)/(1+‖x‖))
      (cocompact Plane) (𝓝 1) := by
    simpa only [sub_add_cancel,zero_add] using hq.add_const 1
  have hl := (Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp hratio
  simp only [Function.comp_def,Real.log_one] at hl
  convert hl using 1
  funext x
  exact (Real.log_div (by positivity) (by positivity)).symm

theorem planeReflection_tendsto_cocompact (e : Plane) (s : ℝ) :
    Tendsto (planeReflection e s) (cocompact Plane) (cocompact Plane) := by
  let H : Plane ≃ₜ Plane := ((ℝ ∙ e)ᗮ.reflection).toHomeomorph.trans
    (Homeomorph.addLeft ((2*s) • e))
  exact H.isClosedEmbedding.tendsto_cocompact

theorem planeReflection_log_norm_difference_tendsto (e : Plane) (s : ℝ) :
    Tendsto (fun x : Plane => Real.log (1+‖planeReflection e s x‖)-Real.log (1+‖x‖))
      (cocompact Plane) (𝓝 0) := by
  apply logarithmic_norm_difference_tendsto (norm_nonneg ((2*s) • e))
  intro x
  have hh := abs_norm_sub_norm_le ((2*s) • e+(ℝ ∙ e)ᗮ.reflection x)
    ((ℝ ∙ e)ᗮ.reflection x)
  simpa only [add_sub_cancel_right,LinearIsometryEquiv.norm_map,planeReflection] using hh

theorem reflection_difference_tendsto_of_log_correction {u : Plane → ℝ} {a c : ℝ}
    (hu : Tendsto (fun x : Plane => u x+a*Real.log (1+‖x‖))
      (cocompact Plane) (𝓝 c)) (e : Plane) (s : ℝ) :
    Tendsto (fun x : Plane => u (planeReflection e s x)-u x)
      (cocompact Plane) (𝓝 0) := by
  have h := ((hu.comp (planeReflection_tendsto_cocompact e s)).sub hu).sub
    ((planeReflection_log_norm_difference_tendsto e s).const_mul a)
  simp only [sub_self,mul_zero] at h
  convert h using 1
  funext x
  simp only [Function.comp_def]
  ring

theorem actual_entire_pair_reflection_difference_tendsto {u v : Plane → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hpu : ∀x,-Laplacian.laplacian u x=Real.exp (v x))
    (hpv : ∀x,-Laplacian.laplacian v x=Real.exp (u x))
    (hiu : Integrable (fun x=>Real.exp (u x)))
    (hiv : Integrable (fun x=>Real.exp (v x))) (e : Plane) (s : ℝ) :
    Tendsto (fun x : Plane => u (planeReflection e s x)-u x)
      (cocompact Plane) (𝓝 0) ∧
    Tendsto (fun x : Plane => v (planeReflection e s x)-v x)
      (cocompact Plane) (𝓝 0) := by
  obtain ⟨cu,cv,hcu,hcv⟩ := actual_finite_mass_entire_pair_log_asymptotics
    hu hv hpu hpv hiu hiv
  exact ⟨reflection_difference_tendsto_of_log_correction hcu e s,
    reflection_difference_tendsto_of_log_correction hcv e s⟩

end PlanarPDE.KnownEntire
