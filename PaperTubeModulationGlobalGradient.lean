import TubeModulationGramEquiv
import PaperTubeModulationInnerGradient
import PaperTubeModulationOuterGradient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
namespace PlanarArxiv.Construction
open RadialPower RadialPower.TubeModulation
open LinearInverse ProjectionCell Geometric Matching
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Uniform scaled spatial gradient of the same approximate background on
the whole original domain. Both the core and exterior bounds are derived
from the actual profile and projection equations. -/
theorem actual_background_global_scaled_gradient {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0 < α₀) (hα₀1 : α₀ < 1)
    {k₀ k₁ ρ H Cg Cr m l u:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀:0<k₀) (hk:k₀≤k₁) (hm : 2 < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr)
    {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) :
    ∃P C:ℝ,0<P ∧ 0<C ∧
      ∀d:ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K,P≤d.p→∀i x,x∈Ω→
      d.p*Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1))*
        (‖fderiv ℝ d.sumU x‖+‖fderiv ℝ d.sumV x‖)≤C := by
  obtain ⟨P₀,C₀,hP₀,hC₀,hinner⟩:=actual_background_inner_scaled_gradient
    (hΩ:=hΩ) (hb:=hb) (hg:=hg) hJ hk₀ hk hm hρ hH hCg hCr hinside hsep
  obtain ⟨P₁,C₁,hP₁,hC₁,houter⟩:=actual_background_outer_gradient
    (Cg:=Cg) (Cr:=Cr) hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hK hinside (r:=ρ/2) (by positivity)
  refine ⟨max P₀ P₁,C₀+Real.exp H*C₁,hP₀.trans_le (le_max_left _ _),by positivity,?_⟩
  intro d hp i x hx
  by_cases hnear:∃j,x∈closedBall (d.ξ j) (ρ/2)
  · obtain ⟨j,hj⟩:=hnear
    exact (hinner d ((le_max_left _ _).trans hp) i j x hj).trans
      (le_add_of_nonneg_right (by positivity))
  · have hfar:∀j,ρ/2≤‖x-d.ξ j‖:=by
      intro j
      have hh:¬x∈closedBall (d.ξ j) (ρ/2):=fun hj=>hnear ⟨j,hj⟩
      simp only [mem_closedBall,dist_eq_norm,not_le] at hh
      exact hh.le
    have ho:=(houter d ((le_max_right _ _).trans hp) x hx hfar).2.2
    have hp0:0<d.p:=zero_lt_one.trans d.hp
    let δ:=Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1))
    calc
      _ ≤ d.p*δ*(C₁/d.p):=mul_le_mul_of_nonneg_left ho (by dsimp only [δ]; positivity)
      _ = δ*C₁:=by field_simp [hp0.ne']
      _ ≤ Real.exp H*C₁:=mul_le_mul_of_nonneg_right (actual_scale_le_exp_bound hk₀ d i) hC₁.le
      _ ≤ C₀+Real.exp H*C₁:=by linarith

end PlanarArxiv.Construction

