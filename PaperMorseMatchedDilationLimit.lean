import PaperMorseFiniteProfileJets
import PaperMorseDilationPairing
import LinearActualCoefficientLimits
import LinearDilationRadialIdentity
import ResidualProjectionPositiveActual
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter RadialShooting
open scoped Topology
namespace PlanarArxiv.GroundStateEnergy
open RadialPower RadialPower.LinearInverse RadialPower.ProjectedLinear
open RadialPower.ProjectionCell
open RadialPower.Geometric
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem scalar_matching_scaling_limits {p:ℕ→ℝ}
    (hp:Tendsto p atTop atTop) (hp1:∀n,1<p n) :
    Tendsto (fun n=>DiskRadialFamily.scalingAlpha (p n) (p n)) atTop (𝓝 0) ∧
    Tendsto (fun n=>DiskRadialFamily.scalingAlpha (p n) (p n)*p n) atTop (𝓝 2) := by
  have he(n:ℕ):DiskRadialFamily.scalingAlpha (p n) (p n)=2/(p n-1):=by
    unfold DiskRadialFamily.scalingAlpha
    have ha:p n-1≠0:=by linarith [hp1 n]
    have hb:p n*p n-1≠0:=by nlinarith [hp1 n]
    apply (div_eq_div_iff hb ha).mpr
    ring
  have hi:Tendsto (fun n=>(p n-1)⁻¹) atTop (𝓝 (0:ℝ)):=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (-1) hp)
  have hz:Tendsto (fun n=>2/(p n-1)) atTop (𝓝 (0:ℝ)):=by
    simpa only [div_eq_mul_inv,mul_zero] using hi.const_mul 2
  refine ⟨by simpa only [he] using hz,?_⟩
  have hz':Tendsto (fun n=>2+2/(p n-1)) atTop (𝓝 (2:ℝ)):=by
    simpa only [add_zero] using hz.const_add 2
  apply hz'.congr'
  filter_upwards [] with n
  rw [he]
  have hn:p n-1≠0:=by linarith [hp1 n]
  field_simp
  ring

/-- Both genuine finite matching dilation fields have the same scalar
bubble limit. Their equality is only asserted in the limit. -/
theorem actual_scalar_matched_dilation_core_limit
    {p t ell:ℕ→ℝ} {H:ℝ} (hH:0≤H)
    (hp:Tendsto p atTop atTop) (hp1:∀n,1<p n)
    (ht:∀n,|t n|≤H) (hell:∀n,|ell n|≤H)
    (ξ:ℕ→E) (y:E) :
    Tendsto (fun n=>matchedDilationU (p n) 1 (hp1 n) (by simpa using hp1 n)
      (t n) (ell n) (ξ n) (ξ n+Real.exp (-(p n*concentrationRate 1+ell n)) • y))
      atTop (𝓝 (Real.exp (1/2:ℝ)*scalarDilation y)) ∧
    Tendsto (fun n=>matchedDilationV (p n) 1 (hp1 n) (by simpa using hp1 n)
      (t n) (ell n) (ξ n) (ξ n+Real.exp (-(p n*concentrationRate 1+ell n)) • y))
      atTop (𝓝 (Real.exp (1/2:ℝ)*scalarDilation y)) := by
  let a:=fun n=>matchedProfile (p n) 1 (t n) (hp1 n) (by simpa using hp1 n)
  have hs:=matching_central_parameter_tendsto hp
    (tendsto_const_nhds (x:= (1:ℝ))) (by norm_num : (0:ℝ)<1) ht
  have hs0:Tendsto (fun n=>massRatioParameter globalSolution 1+t n/p n) atTop (𝓝 (0:ℝ)):=by
    convert! hs using 1
    rw [BoundedGap.actual_shape_at_one]
  have hj:=finite_profile_value_euler_tendsto a hp (by simpa only [one_mul] using hp)
    hs0 (norm_nonneg y)
  have hc:=actual_translation_coefficients_tendsto (k₀:=1) (k₁:=1)
    (by norm_num) le_rfl hH hp (tendsto_const_nhds (x:=(1:ℝ)))
    (fun _=>⟨le_rfl,le_rfl⟩) hell (by norm_num : (0:ℝ)<1)
  have hslope:=scalar_matching_scaling_limits hp hp1
  have hU:EqOn (globalSolution 0).u equalProfile (Ici 0):=by
    intro r hr
    exact (BoundedGap.actual_symmetric_profile hr).1
  have hV:EqOn (globalSolution 0).v equalProfile (Ici 0):=by
    intro r hr
    exact (BoundedGap.actual_symmetric_profile hr).2
  have hUE:(fun x:E=>(globalSolution 0).u ‖x‖)=(fun x:E=>equalProfile ‖x‖):=
    funext (fun x=>hU (norm_nonneg x))
  have hVE:(fun x:E=>(globalSolution 0).v ‖x‖)=(fun x:E=>equalProfile ‖x‖):=
    funext (fun x=>hV (norm_nonneg x))
  have hdu:‖y‖*(globalSolution 0).du ‖y‖=
      fderiv ℝ (fun x:E=>equalProfile ‖x‖) y y:=by
    rw [←radial_euler_value (globalSolution 0).equation_u (globalSolution 0).initial_du,hUE]
  have hdv:‖y‖*(globalSolution 0).dv ‖y‖=
      fderiv ℝ (fun x:E=>equalProfile ‖x‖) y y:=by
    rw [←radial_euler_value (globalSolution 0).equation_v (globalSolution 0).initial_dv,hVE]
  have hju:=hslope.2.add ((hslope.1.mul hj.1).add hj.2.2.1)
  have hjv:=hslope.2.add ((hslope.1.mul hj.2.1).add hj.2.2.2)
  simp only [zero_mul,zero_add,hdu,hdv] at hju hjv
  change Tendsto _ atTop (𝓝 (scalarDilation y)) at hju hjv
  have hcu:Tendsto (fun n=>amplitudeU (p n) (p n) (p n*concentrationRate 1+ell n))
      atTop (𝓝 (Real.exp (1/2:ℝ))):=by
    simpa only [one_mul,div_one,translationCoefficientU,one_add_one_eq_two] using hc.1
  have hcv:Tendsto (fun n=>amplitudeV (p n) (p n) (p n*concentrationRate 1+ell n))
      atTop (𝓝 (Real.exp (1/2:ℝ))):=by
    simpa only [one_mul,translationCoefficientV,one_add_one_eq_two] using hc.2
  constructor
  · apply (hcu.mul hju).congr'
    filter_upwards [] with n
    dsimp only [matchedDilationU]
    rw [physical_dilation_inner_identity (a n).equation_u (a n).initial_du
      _ _ _ _ (Real.exp_pos _) (ξ n) y,radial_euler_value (a n).equation_u (a n).initial_du]
    simp only [one_mul]
    have hn:(p n)≠0:=(zero_lt_one.trans (hp1 n)).ne'
    dsimp only [a]
    field_simp
    ring
  · apply (hcv.mul hjv).congr'
    filter_upwards [] with n
    dsimp only [matchedDilationV]
    rw [physical_dilation_inner_identity (a n).equation_v (a n).initial_dv
      _ _ _ _ (Real.exp_pos _) (ξ n) y,radial_euler_value (a n).equation_v (a n).initial_dv]
    simp only [one_mul,DiskRadialFamily.scalingBeta,DiskRadialFamily.scalingAlpha]
    have hn:(p n)≠0:=(zero_lt_one.trans (hp1 n)).ne'
    dsimp only [a]
    field_simp
    ring

end PlanarArxiv.GroundStateEnergy
