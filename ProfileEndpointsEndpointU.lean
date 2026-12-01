import ProfileEndpointsEndpointV
import ProfileEndpointsQuadraticTail
import MatchingExchangeShape

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
namespace RadialShooting.ProfileEndpoints

/-- The quadratic logarithmic expansion of the actual endpoint solution,
with one pair of coefficients for every polynomial accuracy. -/
theorem actual_endpoint_u_rapid_tail :
    ∃γ c:ℝ,∀N:ℝ,0<N → ∃C>0,∀r≥1,
      |lowerEndpointSolution.u r+2*(Real.log r)^2-γ*Real.log r-c|≤C*r^(-N) := by
  apply radial_quadratic_log_tail lowerEndpointSolution.equation_u
  intro N hN
  obtain ⟨C,hC,he⟩ := actual_endpoint_v_source_rapid_tail hN
  refine ⟨C,hC,fun r hr => ?_⟩
  convert! he r hr using 1
  rw [show -Real.exp (lowerEndpointSolution.v r)+4*r^(-(2:ℝ))=
    -(Real.exp (lowerEndpointSolution.v r)-4*r^(-(2:ℝ))) by ring,abs_neg]

def upperEndpointSolution : Solution (shootingEndpoint globalSolution) :=
  globalSolution (shootingEndpoint globalSolution)

theorem actual_endpoint_component_exchange {r:ℝ} (hr:0≤r) :
    upperEndpointSolution.u r=
      lowerEndpointSolution.v (Real.exp (shootingEndpoint globalSolution/2)*r)+shootingEndpoint globalSolution ∧
    upperEndpointSolution.v r=
      lowerEndpointSolution.u (Real.exp (shootingEndpoint globalSolution/2)*r)+shootingEndpoint globalSolution := by
  have hu := congrArg (fun t:ℝ => (globalSolution t).u r)
    (neg_neg (shootingEndpoint globalSolution))
  have hv := congrArg (fun t:ℝ => (globalSolution t).v r)
    (neg_neg (shootingEndpoint globalSolution))
  convert! solution_family_swap globalSolution (-shootingEndpoint globalSolution) hr using 1 <;>
    simp only [upperEndpointSolution,lowerEndpointSolution,hu,hv,neg_neg,sub_neg_eq_add]

theorem actual_upper_endpoint_rapid_tails :
    ∃γ c:ℝ,∀N:ℝ,0<N → ∃C>0,∀r≥1,
      |upperEndpointSolution.u r+2*Real.log r-Real.log 4|≤C*r^(-N) ∧
      |upperEndpointSolution.v r+2*(Real.log r)^2-γ*Real.log r-c|≤C*r^(-N) := by
  obtain ⟨γ,c,hu⟩ := actual_endpoint_u_rapid_tail
  let s := shootingEndpoint globalSolution
  have hs : 0<s := (finite_mass_parameters_interval globalSolution).1
  let l := Real.exp (s/2)
  have hl : 1≤l := Real.one_le_exp_iff.mpr (by positivity)
  refine ⟨γ-2*s,c+s+γ*s/2-s^2/2,?_⟩
  intro N hN
  obtain ⟨Cu,hCu,huN⟩ := hu N hN
  obtain ⟨Cv,hCv,hvN⟩ := actual_endpoint_v_rapid_tail hN
  refine ⟨Cu+Cv,by positivity,?_⟩
  intro r hr
  have hr0 : 0<r := zero_lt_one.trans_le hr
  have hrl : r≤l*r := le_mul_of_one_le_left hr0.le hl
  have ht : 1≤l*r := hr.trans hrl
  have hlog : Real.log (l*r)=s/2+Real.log r := by
    rw [Real.log_mul (Real.exp_pos _).ne' hr0.ne',Real.log_exp]
  have hp : (l*r)^(-N)≤r^(-N) :=
    Real.rpow_le_rpow_of_nonpos hr0 hrl (by linarith)
  have he := actual_endpoint_component_exchange hr0.le
  change upperEndpointSolution.u r=lowerEndpointSolution.v (l*r)+s ∧
    upperEndpointSolution.v r=lowerEndpointSolution.u (l*r)+s at he
  constructor
  · rw [he.1]
    have hh := hvN (l*r) ht
    rw [hlog] at hh
    have hid : lowerEndpointSolution.v (l*r)+s+2*Real.log r-Real.log 4=
        lowerEndpointSolution.v (l*r)+2*(s/2+Real.log r)-Real.log 4 := by ring
    rw [hid]
    exact hh.trans ((mul_le_mul_of_nonneg_left hp hCv.le).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hr0.le _)))
  · rw [he.2]
    have hh := huN (l*r) ht
    rw [hlog] at hh
    have hid : lowerEndpointSolution.u (l*r)+s+2*(Real.log r)^2-
        (γ-2*s)*Real.log r-(c+s+γ*s/2-s^2/2)=
        lowerEndpointSolution.u (l*r)+2*(s/2+Real.log r)^2-γ*(s/2+Real.log r)-c := by ring
    rw [hid]
    exact hh.trans ((mul_le_mul_of_nonneg_left hp hCu.le).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hr0.le _)))

end RadialShooting.ProfileEndpoints
