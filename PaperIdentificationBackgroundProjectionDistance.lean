import PaperIdentificationProjectedStateLipschitz
import PaperIdentificationBackgroundGreen
import PaperIdentificationUniformExpSum

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric
open scoped Topology BigOperators
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary RadialPower RadialPower.Geometric
open PlanarArxiv.Construction
local notation "Plane" => PlanarPDE.Plane

theorem background_projection_state_distance (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {N:ℕ} {k₀ k₁ m l u H ρ Hb Cg Cr:ℝ} {K:Set (Fin N→Plane)}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀:0<k₀) (hk:k₀≤k₁) (hm:2 < m) (hH:0≤H) :
    ∃P C:ℝ,1<P ∧ 0<C ∧
    ∀d:ActualLinearBackground D.isOpen (D.compact.isBounded.subset subset_closure) hg k₀ k₁ ρ Hb Cg Cr m K,
      P≤d.p → (∀i,d.ξ i∈closure D.region) →
      ∀a:Fin N→ℝ×ℝ,‖a‖≤H → (∀i,‖d.z i‖≤H) → ∀x∈closure D.region,
      |(∑i,GreenOperator.potential D hg (fun y=>(max (matchedCellV d.p d.κ d.hp d.hq d.ξ a i y) 0)^d.p) x)-d.sumU x|+
      |(∑i,GreenOperator.potential D hg (fun y=>(max (matchedCellU d.p d.κ d.hp d.hq d.ξ a i y) 0)^(d.κ*d.p)) x)-d.sumV x|≤
          C*‖a-d.z‖ := by
  obtain ⟨P,C,hP,hC,hb⟩:=uniform_projected_cell_state_lipschitz D hg hJ hk₀ hk hm hH
  refine ⟨P,(N+1)*C,hP,by positivity,?_⟩
  intro d hd hξ a ha hz x hx
  have he (i:Fin N):
      |GreenOperator.potential D hg (fun y=>(max (matchedCellV d.p d.κ d.hp d.hq d.ξ a i y) 0)^d.p) x-
        matchedProjectionU D.isOpen (D.compact.isBounded.subset subset_closure) hg d.p d.κ d.hp d.hq d.ξ d.z d.RU i x|+
      |GreenOperator.potential D hg (fun y=>(max (matchedCellU d.p d.κ d.hp d.hq d.ξ a i y) 0)^(d.κ*d.p)) x-
        matchedProjectionV D.isOpen (D.compact.isBounded.subset subset_closure) hg d.p d.κ d.hp d.hq d.ξ d.z d.RV i x|≤
          C*‖a-d.z‖:=by
    rw [(background_projection_green_identity D hg d i).1 hx,
      (background_projection_green_identity D hg d i).2 hx]
    exact (hb d.p hd d.κ d.hκ d.hp d.hq N i d.ξ (hξ i) d.z a (hz i)
      ((norm_le_pi_norm a i).trans ha) x hx).trans
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm (a-d.z) i) hC.le)
  have hh:=finite_pair_row_error
    (fun i=>GreenOperator.potential D hg (fun y=>(max (matchedCellV d.p d.κ d.hp d.hq d.ξ a i y) 0)^d.p) x)
    (fun i=>GreenOperator.potential D hg (fun y=>(max (matchedCellU d.p d.κ d.hp d.hq d.ξ a i y) 0)^(d.κ*d.p)) x)
    (fun i=>matchedProjectionU D.isOpen (D.compact.isBounded.subset subset_closure) hg d.p d.κ d.hp d.hq d.ξ d.z d.RU i x)
    (fun i=>matchedProjectionV D.isOpen (D.compact.isBounded.subset subset_closure) hg d.p d.κ d.hp d.hq d.ξ d.z d.RV i x)
    0 0 _ _ (by rw [add_zero]) (by rw [add_zero])
  simp only [abs_zero,add_zero] at hh
  apply hh.trans
  have hs:=Finset.sum_le_sum (fun i (_:i∈(Finset.univ:Finset (Fin N)))=>he i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  exact hs.trans (by nlinarith [mul_nonneg hC.le (norm_nonneg (a-d.z))])

end PlanarArxiv.Multicore
