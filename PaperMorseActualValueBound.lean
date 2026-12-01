import PaperConstructionCorrectedCoreBounds
import PaperConstructionCorrectedExteriorValues
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric
open scoped Topology NNReal BoundedContinuousFunction
namespace PlanarArxiv.Construction
open PlanarPDE.NormalizedBoundary BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ProjectedLinear RadialPower.ProjectionCell RadialPower.Geometric
open RadialPower.Matching RadialPower.ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A nonnegative actual corrected field has a uniform global value bound.
The core and exterior estimates come from the same matching background. -/
theorem uniform_actual_nonnegative_value_bound {N:ℕ} {Ω:Set E}
    (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α:ℝ≥0} (hholder:∀x∈frontier Ω,C2alphaGraphBoundaryAt α Ω x) (hα:0<α) (hα1:α<1)
    {k₀ k₁ ρ H Cg m η M l r:ℝ} {K:Set (Fin N→E)}
    (hJ:ExpansionParameterInterval k₀ k₁ m l r) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm:2 < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hη:0<η) (hM:0<M)
    (hK:IsCompact K) (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω):
    ∃P B:ℝ,0<P ∧0<B ∧
      ∀d:ActualLinearBackground ho hb hg k₀ k₁ ρ H Cg Cg m K,P≤d.p→
      ∀z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),
      ‖z‖≤M*(Real.exp (-(d.p*concentrationRate d.κ)))^η→
      ∀w:E→ℝ,EqOn w (fun x=>d.sumU x+closedDatumExtension z.1 x) Ω→
      (∀x∈Ω,0≤w x)→∀x∈Ω,|w x|≤B:=by
  obtain ⟨Pc,Bc,Cc,hPc,hBc,_hCc,hcore⟩:=actual_corrected_core_bounds
    (K:=K) ho hb hg hJ hk₀ hk hm hρ hH hCg hCg hη hM
  obtain ⟨Pe,Ce,_hPe,hCe,hext⟩:=actual_corrected_exterior_value_source_bound
    (Cg:=Cg) (Cr:=Cg) (σ:=0) (Cc:=0) (χ:=fun _=>0)
    ho hb hg hholder hα hα1 hJ hk₀ hk hm hρ hH hK hinside
    (by norm_num) (by norm_num) hη (by simp) hM (by norm_num) hρ
  refine ⟨max Pc (max Pe 1),Bc+Ce,hPc.trans_le (le_max_left _ _),add_pos hBc hCe,?_⟩
  intro d hd z hz w hw hnonneg x hx
  have hpc:Pc≤d.p:=(le_max_left _ _).trans hd
  have hpe:Pe≤d.p:=(le_max_left _ _).trans ((le_max_right _ _).trans hd)
  have hp1:1≤d.p:=(le_max_right _ _).trans ((le_max_right _ _).trans hd)
  by_cases hnear:∃i:Fin N,x∈ball (d.ξ i) (3*ρ)
  · obtain ⟨i,hi⟩:=hnear
    have hh:=(hcore d hpc z hz i x hi hx).2.2.1
    rw [abs_of_nonneg (hnonneg x hx),hw hx]
    have hU:d.sumU x+closedDatumExtension z.1 x≤Bc:=by
      exact (le_max_left _ _).trans ((le_add_of_nonneg_right (le_max_right _ _)).trans hh)
    exact hU.trans (le_add_of_nonneg_right hCe.le)
  · have hfar:∀i:Fin N,ρ≤‖x-d.ξ i‖:=by
      intro i
      have hh:¬x∈ball (d.ξ i) (3*ρ):=fun h=>hnear ⟨i,h⟩
      have hr:3*ρ≤‖x-d.ξ i‖:=by simpa only [mem_ball,dist_eq_norm,not_lt] using hh
      linarith
    have hh:=hext d hpe z (fun _=>0) hz (by simp) x (subset_closure hx) hfar
    have hu:|d.sumU x+closedDatumExtension z.1 x|≤Ce/d.p:=by
      exact (le_add_of_nonneg_right (abs_nonneg _)).trans
        ((le_add_of_nonneg_right (abs_nonneg _)).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans hh))
    rw [hw hx]
    exact hu.trans ((div_le_self hCe.le hp1).trans (le_add_of_nonneg_left hBc.le))

end PlanarArxiv.Construction
