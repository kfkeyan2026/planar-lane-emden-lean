import ConstructionExteriorEnergy

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric RadialShooting
open scoped Topology BoundedContinuousFunction
namespace RadialPower.ReducedEquations
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Geometric Matching
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- True exterior values of order inverse-p force both nonlinear source
densities, including their factor p, to vanish uniformly. -/
theorem actual_corrected_exterior_source_bound {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {k₀ k₁ m l u ρ H Cg Cr η M r:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀)
    (hk:k₀≤k₁) (hm:2 < m) (hρ:0 < ρ) (hH:0≤H)
    {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hη:0 < η) (hM:0 < M) (hr:0 < r) :
    ∃P C:ℝ,0 < P ∧ 0 < C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P≤d.p→
      ∀z:(closure Ω→ᵇℝ)×(closure Ω→ᵇℝ),
      ‖z‖≤M*(Real.exp (-(d.p*concentrationRate d.κ)))^η→
      ∀x∈closure Ω,(∀i,r≤‖x-d.ξ i‖)→
        d.p*((max (d.sumV x+closedDatumExtension z.2 x) 0)^d.p+
          (max (d.sumU x+closedDatumExtension z.1 x) 0)^(d.κ*d.p))≤C/d.p := by
  obtain ⟨P,C,hP,hC,hbnd⟩:=actual_corrected_exterior_value_source_bound
    (Cg:=Cg) (Cr:=Cr) (σ:=0) (Cc:=0) (χ:=fun _=>0)
    hΩ hb hgraph hJ hk₀ hk hm hρ hH hK hinside
    (by norm_num) (by norm_num) hη (by simp) hM (by norm_num) hr
  refine ⟨P+C+2+2/k₀,2*C^2,by positivity,by positivity,?_⟩
  intro d hpP z hz x hx hfar
  have hp0:0 < d.p:=zero_lt_one.trans d.hp
  have hp:P≤d.p:=by linarith [div_pos (by norm_num : (0:ℝ) < 2) hk₀]
  have hCp:C≤d.p:=by linarith [div_pos (by norm_num : (0:ℝ) < 2) hk₀]
  have hp2:2≤d.p:=by linarith [div_pos (by norm_num : (0:ℝ) < 2) hk₀]
  have hq2:2≤d.κ*d.p:=by
    have hh:2/k₀≤d.p:=by linarith
    have hh':2≤k₀*d.p:=(div_le_iff₀ hk₀).mp hh |>.trans_eq (mul_comm _ _)
    exact hh'.trans (mul_le_mul_of_nonneg_right d.hκ.1 hp0.le)
  have hh:=hbnd d hp z (fun _=>0) hz (by simp) x hx hfar
  simp only [zero_mul,Finset.sum_const_zero,add_zero] at hh
  let U:=max (d.sumU x+closedDatumExtension z.1 x) 0
  let V:=max (d.sumV x+closedDatumExtension z.2 x) 0
  have hU:0≤U:=le_max_right _ _
  have hV:0≤V:=le_max_right _ _
  have hUF:U≤C/d.p:=max_le (by
    linarith [le_abs_self (d.sumU x+closedDatumExtension z.1 x),
      abs_nonneg (d.sumV x+closedDatumExtension z.2 x),
      abs_nonneg (V^d.p),abs_nonneg (U^(d.κ*d.p))]) (by positivity)
  have hVF:V≤C/d.p:=max_le (by
    linarith [le_abs_self (d.sumV x+closedDatumExtension z.2 x),
      abs_nonneg (d.sumU x+closedDatumExtension z.1 x),
      abs_nonneg (V^d.p),abs_nonneg (U^(d.κ*d.p))]) (by positivity)
  have hF1:C/d.p≤1:=(div_le_one hp0).mpr hCp
  have hu:U^(d.κ*d.p)≤(C/d.p)^2:=by
    calc
      _≤U^(2:ℝ):=Real.rpow_le_rpow_of_exponent_ge' hU (hUF.trans hF1) (by norm_num) hq2
      _=U^2:=Real.rpow_two _
      _≤(C/d.p)^2:=by nlinarith
  have hv:V^d.p≤(C/d.p)^2:=by
    calc
      _≤V^(2:ℝ):=Real.rpow_le_rpow_of_exponent_ge' hV (hVF.trans hF1) (by norm_num) hp2
      _=V^2:=Real.rpow_two _
      _≤(C/d.p)^2:=by nlinarith
  calc
    _≤d.p*((C/d.p)^2+(C/d.p)^2):=mul_le_mul_of_nonneg_left (add_le_add hv hu) hp0.le
    _=2*C^2/d.p:=by field_simp; ring

end RadialPower.ReducedEquations
