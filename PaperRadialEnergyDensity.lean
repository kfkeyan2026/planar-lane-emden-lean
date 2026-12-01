import PaperIdentificationEnergySource
import TransportUniformParameterBound
import TransportUniformProfileMoving
import RadialEntirePlaneMass
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open RadialPower RadialShooting PlanarRadial

/-- The actual finite-power radial energy factor, with exponent q+1. -/
def radialEnergy {p q s:ℝ} (a:PowerSolution p q s):ℝ:=
  ∫y:PlanarPDE.Plane,normalizedEnergySource q (a.u ‖y‖)

theorem normalizedEnergySource_sub_bound {q C:ℝ} (hq:1<q) (hC:0≤C)
    (a b:ℝ) (ha:powerSource q a≤C) (hb:powerSource q b≤C):
    |normalizedEnergySource q a-normalizedEnergySource q b|≤2*C*|a-b|:=by
  have hq0:0<q:=by linarith
  have hid:=normalizedMeanSlope_mul (p:=q+1) (by linarith)
    (((q+1)/q)*b) (((q+1)/q)*a)
  rw [←normalizedEnergySource_as_source hq0 a,←normalizedEnergySource_as_source hq0 b] at hid
  rw [←hid,abs_mul]
  have hdiff:|((q+1)/q)*a-((q+1)/q)*b|=((q+1)/q)*|a-b|:=by
    rw [←mul_sub,abs_mul,abs_of_pos (div_pos (by linarith) hq0)]
  rw [hdiff]
  have hr:(q+1)/q≤2:=(div_le_iff₀ hq0).mpr (by linarith)
  have hh:=energy_rescaled_mean_slope_bound hq b a hb ha
  calc
    _≤C*(((q+1)/q)*|a-b|):=mul_le_mul_of_nonneg_right hh (by positivity)
    _≤C*(2*|a-b|):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr (abs_nonneg _)) hC
    _=2*C*|a-b|:=by ring

/-- The genuine initial-value derivative gives a whole-ray Lipschitz bound,
uniform in the large finite exponent and on the original compact shape interval. -/
theorem uniform_radial_profile_shape_lipschitz {k₀ k₁ m l u:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀):
    ∃P C:ℝ,1<P ∧0<C ∧∀p≥P,∀κ∈Icc k₀ k₁,
      ∀pf:∀s,PowerSolution p (κ*p) s,∀s∈Icc l u,∀t∈Icc l u,∀r≥0,
      |(pf s).u r-(pf t).u r|≤C*radialLogWeight r*|s-t|:=by
  obtain ⟨P₁,C,hP₁,hC,hbound⟩:=hJ.uniform_parameter_log_bound hk₀
  obtain ⟨P₂,_hP₂,hdiff⟩:=hJ.uniform_moving_profile hk₀
  refine ⟨max P₁ P₂,C,hP₁.trans_le (le_max_left _ _),hC,?_⟩
  intro p hp κ hκ pf s hs t ht r hr
  let f:=fun s=>((pf s).u r,(pf s).v r)
  have hd(z:ℝ)(hz:z∈Icc l u):DifferentiableAt ℝ f z:=by
    have hh:=hdiff p ((le_max_right _ _).trans hp) κ hκ z hz pf
      (fun t=>z+t) (fun _=>r) 1 0 (by simp) ((hasDerivAt_id 0).const_add z)
      (hasDerivAt_const 0 r) (Eventually.of_forall fun _=>hr)
    have hh':DifferentiableAt ℝ (fun t=>f (z+t)) 0:=hh.differentiableAt
    have hdsub : DifferentiableAt ℝ (fun t:ℝ=>t-z) z :=
      differentiableAt_id.sub_const z
    have houter : DifferentiableAt ℝ (fun t=>f (z+t)) (z-z) := by
      simpa only [sub_self] using hh'
    have hh'':DifferentiableAt ℝ (fun t=>f (z+(t-z))) z:=
      houter.comp (f := fun t:ℝ=>t-z) (g := fun t=>f (z+t)) z hdsub
    simpa only [add_sub_cancel] using hh''
  have hb(z:ℝ)(hz:z∈Icc l u):‖deriv f z‖≤C*radialLogWeight r:=by
    have hh:=hbound p ((le_max_left _ _).trans hp) κ hκ z hz pf r hr
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le ((le_add_of_nonneg_right (abs_nonneg _)).trans hh)
      ((le_add_of_nonneg_left (abs_nonneg _)).trans hh)
  have hnorm:‖f s-f t‖≤C*radialLogWeight r*‖s-t‖:=
    (convex_Icc l u).norm_image_sub_le_of_norm_deriv_le hd hb ht hs
  exact (show |(pf s).u r-(pf t).u r|≤‖f s-f t‖ from
    by simpa only [f,Prod.fst_sub,Real.norm_eq_abs] using norm_fst_le (f s-f t)).trans
    (by simpa only [Real.norm_eq_abs] using hnorm)

end PlanarArxiv.Multicore
