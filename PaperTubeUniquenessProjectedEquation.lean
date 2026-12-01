import TubeUniquenessArchonEnlargedBall
import PaperTubeUniquenessClassicalPoisson
import PaperNonlinearActualCorrection

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
namespace PlanarArxiv.Construction
open RadialPower RadialPower.TubeUniqueness
open Matching MatchingGreen Geometric ProjectedLinear LinearInverse NonlinearFixedPoint
  ProjectionCell ProjectionWeak Residual SignedGreen
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- An original positive PDE solution with the literal zero moments solves
the genuine projected nonlinear correction equation, with multipliers
exactly zero. No fixed-point or Sobolev membership premise is used. -/
theorem classical_solution_projected_equation {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x}
    {k₀ k₁ ρ H Cg Cr m : ℝ} {K : Set (Fin N → E)}
    (d : ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K)
    (χ : ℝ → ℝ) (z : (closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))
    {U V : E → ℝ} (ha : ∀x : closure Ω,z.1 x=U x ∧ z.2 x=V x)
    (hU2 : ContDiffOn ℝ 2 U Ω) (hV2 : ContDiffOn ℝ 2 V Ω)
    (hUc : ContinuousOn U (closure Ω)) (hVc : ContinuousOn V (closure Ω))
    (hU0 : EqOn U (fun _=>0) (frontier Ω)) (hV0 : EqOn V (fun _=>0) (frontier Ω))
    (hpos : ∀x∈Ω,0 < U x ∧ 0 < V x)
    (he : ∀x∈Ω,-Laplacian.laplacian U x=(V x)^d.p ∧
      -Laplacian.laplacian V x=(U x)^(d.κ*d.p))
    (horth : ∀μ : Fin N×Fin 2,∫x in Ω,d.testingWeight χ μ x*
      (closedDatumExtension z.1 x+closedDatumExtension z.2 x-(d.sumU x+d.sumV x))=0) :
    let W := z-(d.closedU,d.closedV)
    let F := -d.closedResidual+closedNonlinearPair hb d.p (d.κ*d.p) d.hp d.hq d.closedV d.closedU W
    d.Solution χ (closedDatumExtension F.1) (closedDatumExtension F.2)
      (closedDatumExtension W.1) (closedDatumExtension W.2) (0 : Fin N×Fin 2 → ℝ) := by
  classical
  intro W F
  obtain ⟨hPU,hPV,_hUC1,_hVC1⟩ := classical_positive_pair_isH01Poisson
    hΩ hb hg d.hp d.hq hU2 hV2 hUc hVc hU0 hV0 hpos he
  have hW : ∀x∈closure Ω,
      closedDatumExtension W.1 x=U x-d.sumU x ∧
      closedDatumExtension W.2 x=V x-d.sumV x := by
    intro x hx
    constructor
    · rw [closedDatumExtension_apply _ x hx]
      change z.1 ⟨x,hx⟩-d.closedU ⟨x,hx⟩=U x-d.sumU x
      rw [(ha ⟨x,hx⟩).1]
      rfl
    · rw [closedDatumExtension_apply _ x hx]
      change z.2 ⟨x,hx⟩-d.closedV ⟨x,hx⟩=V x-d.sumV x
      rw [(ha ⟨x,hx⟩).2]
      rfl
  have hSU : IsH01Poisson Ω
      (fun x=>(V x)^d.p-∑j,(max (matchedCellV d.p d.κ d.hp d.hq d.ξ d.z j x) 0)^d.p)
      (fun x=>U x-d.sumU x) := by
    have hh := isH01Poisson_finset_add hΩ Finset.univ
      (fun j x=>(-1)*(max (matchedCellV d.p d.κ d.hp d.hq d.ξ d.z j x) 0)^d.p)
      (fun j x=>(-1)*matchedProjectionU hΩ hb hg d.p d.κ d.hp d.hq d.ξ d.z d.RU j x)
      (fun j=>isH01Poisson_smul hΩ (d.hspec j).1 (-1)) hPU
    simpa only [neg_one_mul,Finset.sum_neg_distrib,Finset.sum_const_zero,
      ActualLinearBackground.sumU,sub_eq_add_neg,add_comm] using hh
  have hSV : IsH01Poisson Ω
      (fun x=>(U x)^(d.κ*d.p)-∑j,(max (matchedCellU d.p d.κ d.hp d.hq d.ξ d.z j x) 0)^(d.κ*d.p))
      (fun x=>V x-d.sumV x) := by
    have hh := isH01Poisson_finset_add hΩ Finset.univ
      (fun j x=>(-1)*(max (matchedCellU d.p d.κ d.hp d.hq d.ξ d.z j x) 0)^(d.κ*d.p))
      (fun j x=>(-1)*matchedProjectionV hΩ hb hg d.p d.κ d.hp d.hq d.ξ d.z d.RV j x)
      (fun j=>isH01Poisson_smul hΩ (d.hspec j).2.1 (-1)) hPV
    simpa only [neg_one_mul,Finset.sum_neg_distrib,Finset.sum_const_zero,
      ActualLinearBackground.sumV,sub_eq_add_neg,add_comm] using hh
  have hForce := actual_closed_nonlinear_forcing_identity d W
  have hNon := actual_projected_sums_nonnegative hΩ hb hg d.p d.κ d.hp d.hq
    d.ξ d.z d.RU d.RV d.hspec
  have hResidual := projected_residual_source_identity hΩ hb hg d.p d.κ d.hp d.hq
    d.ξ d.z d.RU d.RV (fun j=>⟨(d.hspec j).1,(d.hspec j).2.1,
      (d.hspec j).2.2.1,(d.hspec j).2.2.2.1⟩)
  refine ⟨(closedDatumExtension W.1).continuous.continuousOn,
    (closedDatumExtension W.2).continuous.continuousOn,?_,?_,?_⟩
  · have hsrc : IsH01Poisson Ω
        (fun x=>d.potentialU x*closedDatumExtension W.2 x+
          (closedDatumExtension F.1 x+∑j,(0 : Fin N×Fin 2 → ℝ) j*d.testingWeight χ j x))
        (fun x=>U x-d.sumU x) := by
      apply isH01Poisson_source_congr hΩ hSU
      intro x hx
      dsimp only
      rw [hForce.1 x hx,(hResidual x hx).1]
      simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero]
      change (V x)^d.p-_ = d.p*(d.sumV x)^(d.p-1)*closedDatumExtension W.2 x+
        (-(_-(d.sumV x)^d.p)+physicalNonlinearRemainder d.p (d.sumV x) (closedDatumExtension W.2 x))
      unfold physicalNonlinearRemainder
      have hBnon : 0 ≤ d.sumV x := (hNon x (subset_closure hx)).2.1
      rw [max_eq_left hBnon,(hW x (subset_closure hx)).2]
      rw [show d.sumV x+(V x-d.sumV x)=V x by ring,max_eq_left (hpos x hx).2.le]
      ring
    apply hsrc.congr_ae
    exact (ae_restrict_iff' hΩ.measurableSet).mpr
      (ae_of_all _ (fun x hx=>(hW x (subset_closure hx)).1.symm))
  · have hsrc : IsH01Poisson Ω
        (fun x=>d.potentialV x*closedDatumExtension W.1 x+
          (closedDatumExtension F.2 x+∑j,(0 : Fin N×Fin 2 → ℝ) j*d.testingWeight χ j x))
        (fun x=>V x-d.sumV x) := by
      apply isH01Poisson_source_congr hΩ hSV
      intro x hx
      dsimp only
      rw [hForce.2 x hx,(hResidual x hx).2.1]
      simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero]
      change (U x)^(d.κ*d.p)-_ = (d.κ*d.p)*(d.sumU x)^(d.κ*d.p-1)*closedDatumExtension W.1 x+
        (-(_-(d.sumU x)^(d.κ*d.p))+physicalNonlinearRemainder (d.κ*d.p) (d.sumU x) (closedDatumExtension W.1 x))
      unfold physicalNonlinearRemainder
      have hBnon : 0 ≤ d.sumU x := (hNon x (subset_closure hx)).1
      rw [max_eq_left hBnon,(hW x (subset_closure hx)).1]
      rw [show d.sumU x+(U x-d.sumU x)=U x by ring,max_eq_left (hpos x hx).1.le]
      ring
    apply hsrc.congr_ae
    exact (ae_restrict_iff' hΩ.measurableSet).mpr
      (ae_of_all _ (fun x hx=>(hW x (subset_closure hx)).2.symm))
  · intro μ
    rw [←horth μ]
    apply setIntegral_congr_fun hΩ.measurableSet
    intro x hx
    dsimp only
    rw [(hW x (subset_closure hx)).1,(hW x (subset_closure hx)).2,
      closedDatumExtension_apply _ x (subset_closure hx),
      closedDatumExtension_apply _ x (subset_closure hx),
      (ha ⟨x,subset_closure hx⟩).1,(ha ⟨x,subset_closure hx⟩).2]
    ring

end PlanarArxiv.Construction
