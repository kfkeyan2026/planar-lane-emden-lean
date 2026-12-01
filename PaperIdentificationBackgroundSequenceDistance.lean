import PaperIdentificationBackgroundProjectionDistance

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

theorem background_projection_sequence_distance (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {N:ℕ} {k₀ k₁ m l u ρ Hb Cg Cr:ℝ} {K:Set (Fin N→Plane)}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀:0<k₀) (hk:k₀≤k₁) (hm:2 < m)
    {p:ℕ→ℝ} (hpt:Tendsto p atTop atTop)
    (d:ℕ→ActualLinearBackground D.isOpen (D.compact.isBounded.subset subset_closure) hg k₀ k₁ ρ Hb Cg Cr m K)
    (hd:∀ᶠn in atTop,(d n).p=p n ∧ ∀i,(d n).ξ i∈closure D.region)
    (a:ℕ→Fin N→ℝ×ℝ) (ha:∃M>0,∀ᶠn in atTop,‖a n‖≤M)
    (he:ExpSmall p (fun n=>‖a n-(d n).z‖)) :
    ∃c>0,∃C>0,∀ᶠn in atTop,∀x∈closure D.region,
      |(∑i,GreenOperator.potential D hg (fun y=>(max (matchedCellV (d n).p (d n).κ (d n).hp (d n).hq (d n).ξ (a n) i y) 0)^(d n).p) x)-(d n).sumU x|+
      |(∑i,GreenOperator.potential D hg (fun y=>(max (matchedCellU (d n).p (d n).κ (d n).hp (d n).hq (d n).ξ (a n) i y) 0)^((d n).κ*(d n).p)) x)-(d n).sumV x|≤
          C*Real.exp (-c*p n) := by
  obtain ⟨M,hM,ha⟩:=ha
  obtain ⟨P,B,hP,hB,hbound⟩:=background_projection_state_distance D hg
    (N:=N) (ρ:=ρ) (Hb:=Hb) (Cg:=Cg) (Cr:=Cr) (K:=K)
    (H:=max (max M Hb) 0) hJ hk₀ hk hm (le_max_right _ _)
  obtain ⟨c,hc,C,hC,he⟩:=he
  refine ⟨c,hc,B*C,mul_pos hB hC,?_⟩
  filter_upwards [hd,ha,he,hpt.eventually_ge_atTop P] with n hd ha he hp x hx
  have hz (i:Fin N):‖(d n).z i‖≤ max (max M Hb) 0:=by
    change max |((d n).z i).1| |((d n).z i).2|≤_
    exact (max_le ((d n).hz i).1 ((d n).hz i).2).trans
      ((le_max_right M Hb).trans (le_max_left _ _))
  have hh:=hbound (d n) (hd.1.symm ▸ hp) hd.2 (a n)
    (ha.trans ((le_max_left M Hb).trans (le_max_left _ _))) hz x hx
  rw [abs_of_nonneg (norm_nonneg _)] at he
  exact hh.trans ((mul_le_mul_of_nonneg_left he hB.le).trans_eq (by ring))

end PlanarArxiv.Multicore
