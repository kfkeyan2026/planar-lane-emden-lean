import PaperConstructionCorrectedExteriorValues

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open scoped NNReal
open Set Filter Metric RadialShooting
open scoped Topology BoundedContinuousFunction
namespace PlanarArxiv.Construction
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Geometric Matching
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The original corrected energy densities vanish uniformly away from the
actual centers. Both value and nonlinear-source bounds are derived internally. -/
theorem actual_corrected_exterior_energy_bound {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ H Cg Cr η M r : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀)
    (hk : k₀ ≤ k₁) (hm : 2 < m) (hρ : 0 < ρ) (hH : 0 ≤ H)
    {K : Set (Fin N → E)} (hK : IsCompact K)
    (hinside : ∀ ξ ∈ K,∀ i,ball (ξ i) (4*ρ) ⊆ Ω)
    (hη : 0 < η) (hM : 0 < M) (hr : 0 < r) :
    ∃ P C : ℝ,0<P ∧ 0<C ∧
      ∀ d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P≤d.p →
      ∀ z : (closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),
      ‖z‖≤M*(Real.exp (-(d.p*concentrationRate d.κ)))^η →
      ∀ x ∈ closure Ω,(∀ i,r≤‖x-d.ξ i‖) →
        d.p*((max (d.sumV x+closedDatumExtension z.2 x) 0)^(d.p+1)+
          (max (d.sumU x+closedDatumExtension z.1 x) 0)^(d.κ*d.p+1))≤C/d.p := by
  obtain ⟨P,C,hP,hC,hbnd⟩ := actual_corrected_exterior_value_source_bound
    (Cg := Cg) (Cr := Cr) (σ := 0) (Cc := 0) (χ := fun _ => 0)
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hK hinside
    (by norm_num) (by norm_num) hη (by simp) hM (by norm_num) hr
  refine ⟨P,2*C^2,hP,by positivity,?_⟩
  intro d hpP z hz x hx hfar
  have hh := hbnd d hpP z (fun _ => 0) hz (by simp) x hx hfar
  let U := max (d.sumU x+closedDatumExtension z.1 x) 0
  let V := max (d.sumV x+closedDatumExtension z.2 x) 0
  have hU : 0≤U := le_max_right _ _
  have hV : 0≤V := le_max_right _ _
  have hp : 0<d.p := by linarith [d.hp]
  have hq : 0<d.κ*d.p := by linarith [d.hq]
  have hUp : 0≤U^(d.κ*d.p) := Real.rpow_nonneg hU _
  have hVp : 0≤V^d.p := Real.rpow_nonneg hV _
  simp only [zero_mul,Finset.sum_const_zero,add_zero] at hh
  change |d.sumU x+closedDatumExtension z.1 x|+|d.sumV x+closedDatumExtension z.2 x|+
    |V^d.p|+|U^(d.κ*d.p)|≤C/d.p at hh
  rw [abs_of_nonneg hVp,abs_of_nonneg hUp] at hh
  have hUF : U≤C/d.p := by
    apply max_le _ (by positivity)
    linarith [le_abs_self (d.sumU x+closedDatumExtension z.1 x),abs_nonneg (d.sumV x+closedDatumExtension z.2 x)]
  have hVF : V≤C/d.p := by
    apply max_le _ (by positivity)
    linarith [le_abs_self (d.sumV x+closedDatumExtension z.2 x),abs_nonneg (d.sumU x+closedDatumExtension z.1 x)]
  have hUpF : U^(d.κ*d.p)≤C/d.p := by linarith [abs_nonneg (d.sumU x+closedDatumExtension z.1 x),abs_nonneg (d.sumV x+closedDatumExtension z.2 x)]
  have hVpF : V^d.p≤C/d.p := by linarith [abs_nonneg (d.sumU x+closedDatumExtension z.1 x),abs_nonneg (d.sumV x+closedDatumExtension z.2 x)]
  have hEU : U^(d.κ*d.p+1)≤(C/d.p)^2 := by
    rw [Real.rpow_add_one' hU (by linarith : d.κ*d.p+1≠0),pow_two]
    exact mul_le_mul hUpF hUF hU (by positivity)
  have hEV : V^(d.p+1)≤(C/d.p)^2 := by
    rw [Real.rpow_add_one' hV (by linarith : d.p+1≠0),pow_two]
    exact mul_le_mul hVpF hVF hV (by positivity)
  calc
    _ ≤ d.p*((C/d.p)^2+(C/d.p)^2) := mul_le_mul_of_nonneg_left (add_le_add hEV hEU) hp.le
    _ = 2*C^2/d.p := by field_simp; norm_num

end PlanarArxiv.Construction
