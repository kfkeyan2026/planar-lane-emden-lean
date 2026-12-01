import PaperResidualExteriorUniform
import PaperNonlinearExteriorCellSourceJets
import PaperNonlinearBackgroundHarmonic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter Metric
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.NonlinearFixedPoint
open scoped Topology ContDiff BigOperators NNReal
namespace PlanarArxiv.Construction
open LinearInverse Residual ProjectedLinear ProjectionCell Geometric Matching
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The same true projected background has value and literal Laplacian
of order 1/p on every fixed exterior region. The radius used for the value
estimate is reduced internally; the background and its projection data
are unchanged. -/
theorem actual_background_exterior_laplacian_small {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀:ℝ≥0} (hholder:∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀:0<α₀) (hα₀1:α₀<1)
    {k₀ k₁ m l u ρ H Cg Cr r:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm : 2 < m) (hρ:0<ρ) (hH:0≤H) (hr:0<r)
    {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω) :
    ∃P C:ℝ,0<P ∧ 0<C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P≤d.p →
      ContDiffOn ℝ 2 d.sumU (closure Ω) ∧ ContDiffOn ℝ 2 d.sumV (closure Ω) ∧
      EqOn d.sumU (fun _=>0) (frontier Ω) ∧ EqOn d.sumV (fun _=>0) (frontier Ω) ∧
      (∀x∈closure Ω,(∀i,r≤‖x-d.ξ i‖)→|d.sumU x|+|d.sumV x|≤C/d.p) ∧
      ∀x∈Ω,(∀i,r≤‖x-d.ξ i‖)→
        |d.sumU x|+|d.sumV x|+|Laplacian.laplacian d.sumU x|+
          |Laplacian.laplacian d.sumV x|≤C/d.p := by
  let r₀:=min ρ r
  have hr₀:0<r₀:=lt_min hρ hr
  have hins₀:∀ξ∈K,∀i,ball (ξ i) (4*r₀)⊆Ω := by
    intro ξ hξ i
    exact (ball_subset_ball (mul_le_mul_of_nonneg_left (min_le_left ρ r) (by norm_num))).trans
      (hinside ξ hξ i)
  obtain ⟨PV,CV,hPV,hCV,hV⟩ := uniform_actual_projected_sums_exterior
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hr₀ hH hK hins₀
  obtain ⟨PS,CS,hPS,hCS,hS⟩ := actual_exterior_cell_source_lifting
    (S:=Ω) hΩ hb hb hgraph hJ hk₀ hk hm hρ hH hr hinside
  refine ⟨PV+PS,CV+CS,by positivity,by positivity,?_⟩
  intro d hp
  have hpV:PV≤d.p:=by linarith
  have hpS:PS≤d.p:=by linarith
  have hp0:0<d.p:=by linarith [d.hp]
  have hv:=((hV d.p d.κ hpV d.hκ).2.2 d.hp d.hq d.ξ d.hξ d.z d.RU d.RV d.hz d.hspec)
  have hvb (x:E) (hx:x∈closure Ω) (hfar:∀i,r≤‖x-d.ξ i‖) :
      |d.sumU x|+|d.sumV x|≤CV/d.p := by
    exact (hv x hx (fun i=>(min_le_right ρ r).trans (hfar i))).2.2
  obtain ⟨_hFc,_hGc,he,hjets⟩ := hS d hpS
  have hP := actual_projected_sum_equations hΩ hb hgraph d.p d.κ d.hp d.hq
    d.ξ d.z d.RU d.RV
    (fun i=>⟨(d.hspec i).1,(d.hspec i).2.1,(d.hspec i).2.2.1,(d.hspec i).2.2.2.1⟩)
  refine ⟨d.projected_sums_contDiffOn.1,d.projected_sums_contDiffOn.2,?_,?_,?_,?_⟩
  · intro x hx
    exact Finset.sum_eq_zero (fun i _=>(d.hspec i).2.2.2.2.1 hx)
  · intro x hx
    exact Finset.sum_eq_zero (fun i _=>(d.hspec i).2.2.2.2.2 hx)
  · intro x hx hfar
    exact (hvb x hx hfar).trans (div_le_div_of_nonneg_right (by linarith) hp0.le)
  · intro x hx hfar
    have hs := hjets x hx 0 (by omega)
    simp only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at hs
    have heU := (he x hfar).1
    have heV := (he x hfar).2
    dsimp only at heU heV
    rw [heU,heV] at hs
    have hPu := congrArg abs (hP x hx).1
    have hPv := congrArg abs (hP x hx).2
    simp only [abs_neg] at hPu hPv
    change |Laplacian.laplacian d.sumU x|=_ at hPu
    change |Laplacian.laplacian d.sumV x|=_ at hPv
    rw [←hPu,←hPv] at hs
    have heps := concentration_error_factor_le_one hp0 (hk₀.trans_le d.hκ.1) (by linarith : 0 ≤ m-2)
    have hsb : CS*(Real.exp (-(d.p*concentrationRate d.κ)))^(m-2)/d.p≤CS/d.p :=
      div_le_div_of_nonneg_right (by
        simpa only [mul_one] using (mul_le_mul_of_nonneg_left heps hCS.le)) hp0.le
    have hval:=hvb x (subset_closure hx) hfar
    have hlap:=hs.trans hsb
    calc
      _ ≤ CV/d.p+CS/d.p := by linarith
      _ = (CV+CS)/d.p := by ring

end PlanarArxiv.Construction
