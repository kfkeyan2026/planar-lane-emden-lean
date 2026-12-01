import PaperNonlinearClosedBackground
import PaperSameBranchCoefficientContinuity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint
open scoped NNReal
open Set Filter Metric RadialShooting
open scoped Topology BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open Residual ProjectedLinear LinearInverse ProjectionCell Geometric Matching MatchingGreen
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- True joint cell continuity and the actual weak Dirichlet equations
imply BCF-norm continuity of the same projected backgrounds and residuals.
No continuity of the chosen harmonic remainders is an assumption. -/
theorem actual_background_closed_continuous {T:Type*} [TopologicalSpace T]
    {N:ℕ} {Ω:Set E} (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ ρ H Cg Cr m:ℝ} {K:Set (Fin N → E)}
    (d:T → ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    (hpc:Continuous (fun t=>(d t).p)) (hκc:Continuous (fun t=>(d t).κ))
    (hc:∀j,Continuous (fun w:T×E=>matchedCellU (d w.1).p (d w.1).κ
        (d w.1).hp (d w.1).hq (d w.1).ξ (d w.1).z j w.2) ∧
      Continuous (fun w:T×E=>matchedCellV (d w.1).p (d w.1).κ
        (d w.1).hp (d w.1).hq (d w.1).ξ (d w.1).z j w.2)) :
    Continuous (fun t=>(d t).closedU) ∧ Continuous (fun t=>(d t).closedV) ∧
      Continuous (fun t=>(d t).closedResidual) := by
  classical
  let : CompactSpace (closure Ω):=isCompact_iff_compactSpace.mp hb.isCompact_closure
  have hU (j:Fin N) : ∃U:T → closure Ω →ᵇ ℝ,Continuous U ∧ ∀t (x:closure Ω),
      U t x=matchedProjectionU hΩ hb hgraph (d t).p (d t).κ (d t).hp (d t).hq
        (d t).ξ (d t).z (d t).RU j x := by
    apply dirichlet_family_closed_continuous hΩ hb hgraph
      (fun t x=>(max (matchedCellV (d t).p (d t).κ (d t).hp (d t).hq (d t).ξ (d t).z j x) 0)^(d t).p)
    · exact ((hc j).2.max continuous_const).rpow (hpc.comp continuous_fst)
        (fun t=>Or.inr (zero_lt_one.trans (d t.1).hp))
    · exact fun t=>(d t).hspec j |>.2.2.1.continuousOn
    · exact fun t=>(d t).hspec j |>.1
  have hV (j:Fin N) : ∃V:T → closure Ω →ᵇ ℝ,Continuous V ∧ ∀t (x:closure Ω),
      V t x=matchedProjectionV hΩ hb hgraph (d t).p (d t).κ (d t).hp (d t).hq
        (d t).ξ (d t).z (d t).RV j x := by
    apply dirichlet_family_closed_continuous hΩ hb hgraph
      (fun t x=>(max (matchedCellU (d t).p (d t).κ (d t).hp (d t).hq (d t).ξ (d t).z j x) 0)^((d t).κ*(d t).p))
    · exact ((hc j).1.max continuous_const).rpow ((hκc.mul hpc).comp continuous_fst)
        (fun t=>Or.inr (zero_lt_one.trans (d t.1).hq))
    · exact fun t=>(d t).hspec j |>.2.2.2.1.continuousOn
    · exact fun t=>(d t).hspec j |>.2.1
  choose U hUc hUe using hU
  choose V hVc hVe using hV
  have hSU:Continuous (fun t=>(d t).closedU) := by
    have he:(fun t=>(d t).closedU)=(fun t=>∑j,U j t) := by
      funext t
      ext x
      change (∑j,matchedProjectionU hΩ hb hgraph (d t).p (d t).κ (d t).hp (d t).hq
        (d t).ξ (d t).z (d t).RU j x)=(∑j,U j t) x
      rw [BoundedContinuousFunction.sum_apply]
      exact Finset.sum_congr rfl (fun j _=>(hUe j t x).symm)
    rw [he]
    exact continuous_finsetSum _ (fun j _=>hUc j)
  have hSV:Continuous (fun t=>(d t).closedV) := by
    have he:(fun t=>(d t).closedV)=(fun t=>∑j,V j t) := by
      funext t
      ext x
      change (∑j,matchedProjectionV hΩ hb hgraph (d t).p (d t).κ (d t).hp (d t).hq
        (d t).ξ (d t).z (d t).RV j x)=(∑j,V j t) x
      rw [BoundedContinuousFunction.sum_apply]
      exact Finset.sum_congr rfl (fun j _=>(hVe j t x).symm)
    rw [he]
    exact continuous_finsetSum _ (fun j _=>hVc j)
  have hm:Continuous (fun w:T×closure Ω=>(w.1,(w.2:E))) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hsU:Continuous (fun w:T×closure Ω=>∑j,
      (max (matchedCellU (d w.1).p (d w.1).κ (d w.1).hp (d w.1).hq (d w.1).ξ (d w.1).z j w.2) 0)^((d w.1).κ*(d w.1).p)) :=
    continuous_finsetSum _ (fun j _=>(((hc j).1.comp hm).max continuous_const).rpow
      ((hκc.mul hpc).comp continuous_fst) (fun t=>Or.inr (zero_lt_one.trans (d t.1).hq)))
  have hsV:Continuous (fun w:T×closure Ω=>∑j,
      (max (matchedCellV (d w.1).p (d w.1).κ (d w.1).hp (d w.1).hq (d w.1).ξ (d w.1).z j w.2) 0)^(d w.1).p) :=
    continuous_finsetSum _ (fun j _=>(((hc j).2.comp hm).max continuous_const).rpow
      (hpc.comp continuous_fst) (fun t=>Or.inr (zero_lt_one.trans (d t.1).hp)))
  have hRU:Continuous (fun t=>(d t).closedResidual.1) := by
    apply closed_family_continuous
    change Continuous (fun w:T×closure Ω=>(∑j,
      (max (matchedCellV (d w.1).p (d w.1).κ (d w.1).hp (d w.1).hq (d w.1).ξ (d w.1).z j w.2) 0)^(d w.1).p)-
      ((d w.1).closedV w.2)^(d w.1).p)
    exact hsV.sub (((hSV.comp continuous_fst).eval continuous_snd).rpow
      (hpc.comp continuous_fst) (fun t=>Or.inr (zero_lt_one.trans (d t.1).hp)))
  have hRV:Continuous (fun t=>(d t).closedResidual.2) := by
    apply closed_family_continuous
    change Continuous (fun w:T×closure Ω=>(∑j,
      (max (matchedCellU (d w.1).p (d w.1).κ (d w.1).hp (d w.1).hq (d w.1).ξ (d w.1).z j w.2) 0)^((d w.1).κ*(d w.1).p))-
      ((d w.1).closedU w.2)^((d w.1).κ*(d w.1).p))
    exact hsU.sub (((hSU.comp continuous_fst).eval continuous_snd).rpow
      ((hκc.mul hpc).comp continuous_fst) (fun t=>Or.inr (zero_lt_one.trans (d t.1).hq)))
  exact ⟨hSU,hSV,hRU.prodMk hRV⟩

end PlanarArxiv.Construction
