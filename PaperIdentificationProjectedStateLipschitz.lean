import PaperIdentificationCellStateLipschitz
import PaperIdentificationProjectionContraction

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary RadialPower RadialPower.Geometric
open RadialPower.ProjectionCell
local notation "Plane" => PlanarPDE.Plane

theorem matched_cells_classical {N:ℕ} (p κ:ℝ) (hp:1<p) (hq:1<κ*p)
    (ξ:Fin N→Plane) (z:Fin N→ℝ×ℝ) (i:Fin N) :
    ContDiff ℝ 2 (matchedCellU p κ hp hq ξ z i) ∧
    ContDiff ℝ 2 (matchedCellV p κ hp hq ξ z i) ∧ ∀x:Plane,
      -Laplacian.laplacian (matchedCellU p κ hp hq ξ z i) x=
        (max (matchedCellV p κ hp hq ξ z i x) 0)^p ∧
      -Laplacian.laplacian (matchedCellV p κ hp hq ξ z i) x=
        (max (matchedCellU p κ hp hq ξ z i x) 0)^(κ*p) :=
  actual_defined_physical_cells (matchedProfile p κ (z i).2 hp hq)
    hp hq (p*concentrationRate κ+(z i).1) (ξ i)

theorem uniform_projected_cell_state_lipschitz (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {k₀ k₁ m l u H:ℝ} (hJ:ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀:0<k₀) (hk:k₀≤k₁) (hm:2 < m) (hH:0≤H) :
    ∃P C:ℝ,1<P ∧ 0<C ∧ ∀p≥P,∀κ∈Icc k₀ k₁,∀hp:1<p,∀hq:1<κ*p,
    ∀N:ℕ,∀i:Fin N,∀ξ:Fin N→Plane,ξ i∈closure D.region →
    ∀a b:Fin N→ℝ×ℝ,‖a i‖≤H → ‖b i‖≤H → ∀x∈closure D.region,
      |GreenOperator.potential D hg (fun z=>(max (matchedCellV p κ hp hq ξ b i z) 0)^p) x-
        GreenOperator.potential D hg (fun z=>(max (matchedCellV p κ hp hq ξ a i z) 0)^p) x|+
      |GreenOperator.potential D hg (fun z=>(max (matchedCellU p κ hp hq ξ b i z) 0)^(κ*p)) x-
        GreenOperator.potential D hg (fun z=>(max (matchedCellU p κ hp hq ξ a i z) 0)^(κ*p)) x|≤
          C*‖b i-a i‖ := by
  obtain ⟨P,C,hP,hC,hcell⟩:=uniform_matched_cell_state_lipschitz
    (R:=Metric.diam (closure D.region)) hJ hk₀ hk hm hH
  refine ⟨P,4*C,hP,by positivity,?_⟩
  intro p hpP κ hκ hp hq N i ξ hξ a b ha hb x hx
  have hA:=matched_cells_classical p κ hp hq ξ a i
  have hB:=matched_cells_classical p κ hp hq ξ b i
  have he (y:Plane) (hy:y∈closure D.region):
      ‖(matchedCellU p κ hp hq ξ b i y,matchedCellV p κ hp hq ξ b i y)-
        (matchedCellU p κ hp hq ξ a i y,matchedCellV p κ hp hq ξ a i y)‖≤C*‖b i-a i‖:=by
    apply hcell p hpP κ hκ hp hq N i ξ y _ a b ha hb
    simpa only [dist_eq_norm] using Metric.dist_le_diam_of_mem D.compact.isBounded hy hξ
  have hfu (z:Fin N→ℝ×ℝ):Continuous (fun y=>(max (matchedCellU p κ hp hq ξ z i y) 0)^(κ*p)):=
    ((matched_cells_classical p κ hp hq ξ z i).1.continuous.max continuous_const).rpow_const
      (fun _=>Or.inr (zero_lt_one.trans hq).le)
  have hfv (z:Fin N→ℝ×ℝ):Continuous (fun y=>(max (matchedCellV p κ hp hq ξ z i y) 0)^p):=
    ((matched_cells_classical p κ hp hq ξ z i).2.1.continuous.max continuous_const).rpow_const
      (fun _=>Or.inr (zero_lt_one.trans hp).le)
  have hu:=green_projection_difference_bound D hg hB.1.continuous.continuousOn hA.1.continuous.continuousOn
    (fun _ _=>hB.1.contDiffAt) (fun _ _=>hA.1.contDiffAt) (hfv b).continuousOn (hfv a).continuousOn
    (fun y _=>(hB.2.2 y).1) (fun y _=>(hA.2.2 y).1)
    (fun y hy=>(norm_fst_le ((matchedCellU p κ hp hq ξ b i y,matchedCellV p κ hp hq ξ b i y)-
      (matchedCellU p κ hp hq ξ a i y,matchedCellV p κ hp hq ξ a i y))).trans (he y hy)) x hx
  have hv:=green_projection_difference_bound D hg hB.2.1.continuous.continuousOn hA.2.1.continuous.continuousOn
    (fun _ _=>hB.2.1.contDiffAt) (fun _ _=>hA.2.1.contDiffAt) (hfu b).continuousOn (hfu a).continuousOn
    (fun y _=>(hB.2.2 y).2) (fun y _=>(hA.2.2 y).2)
    (fun y hy=>(norm_snd_le ((matchedCellU p κ hp hq ξ b i y,matchedCellV p κ hp hq ξ b i y)-
      (matchedCellU p κ hp hq ξ a i y,matchedCellV p κ hp hq ξ a i y))).trans (he y hy)) x hx
  linarith

end PlanarArxiv.Multicore
