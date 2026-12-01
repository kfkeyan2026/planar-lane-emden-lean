import ReducedActualBackgroundJointC1
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import ReducedActualCellGradientJointC1
import ReducedHarmonicOffsetJointGradient
import PaperReducedActualBackgroundGradientFamily
import PaperReducedBackgroundValueFamily
import PaperNonlinearBackgroundHarmonic
import ReducedCircleJetFromJointField
import ReducedGradientNorm

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter InnerProductSpace RadialShooting
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ReducedC1
open scoped NNReal
namespace PlanarArxiv.Construction
open LinearInverse Residual MatchingGreen Matching Geometric ProjectionCell TransportCorrection NonlinearFixedPoint ProjectedLinear
  ProjectionWeak ReducedEquations ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The original projected backgrounds have joint C1 values and spatial
gradients, with no assumed mixed derivative of a harmonic remainder. -/
theorem actual_background_joint_field_contDiffOn {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l u:ℝ} (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) :
    ∃P:ℝ,1<P ∧ ∀p≥P,∀κ∈Icc k₀ k₁,∀hp:1<p,∀hq:1<κ*p,
    ∀U:Set (Fin N→E),IsOpen U→∀z:(Fin N→E)→Fin N→ℝ×ℝ,
    ContDiffOn ℝ 1 z U→(∀ξ∈U,∀j,physicalMatchingS p κ z j ξ∈Icc l u)→
    ∀RU RV:(Fin N→E)→Fin N→E→ℝ,
    (∀ξ∈U,ActualProjectionSpec hΩ hb hgraph p κ hp hq ξ (z ξ) (RU ξ) (RV ξ))→
    let PU:=fun ξ x=>∑j,matchedProjectionU hΩ hb hgraph p κ hp hq ξ (z ξ) (RU ξ) j x
    let PV:=fun ξ x=>∑j,matchedProjectionV hΩ hb hgraph p κ hp hq ξ (z ξ) (RV ξ) j x
    ContDiffOn ℝ 1 (fun w:(Fin N→E)×E=>
      ((PU w.1 w.2,PV w.1 w.2),
       (DeGiorgi.smoothGradField (PU w.1) w.2,DeGiorgi.smoothGradField (PV w.1) w.2)))
      (U×ˢ Ω) := by
  classical
  obtain ⟨P₁,hP₁,hcell⟩:=actual_matched_cell_joint_contDiffAt hJ hk₀
  obtain ⟨P₂,_hP₂,hcellG⟩:=actual_matched_cell_gradient_joint_contDiffOn hJ hk₀
  obtain ⟨P₃,_hP₃,hval⟩:=actual_projected_background_contDiffOn (n:=N) hΩ hb hgraph hJ hk₀
  obtain ⟨P₄,_hP₄,hgrad⟩:=actual_background_gradients_contDiffOn (N:=N) hΩ hb hgraph hJ hk₀
  refine ⟨max P₁ (max P₂ (max P₃ P₄)),hP₁.trans_le (le_max_left _ _),?_⟩
  intro p hpP κ hκ hp hq U hU z hz hs RU RV hspec PU PV
  have hp₁:P₁≤p:=(le_max_left _ _).trans hpP
  have hp₂:P₂≤p:=((le_max_left _ _).trans (le_max_right _ _)).trans hpP
  have hp₃:P₃≤p:=((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hpP
  have hp₄:P₄≤p:=((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hpP
  obtain ⟨BU,BV,hBU,hBV,heB⟩:=hval p hp₃ κ hκ hp hq U hU z hz hs RU RV hspec
  obtain ⟨GU,GV,hGU,hGV,heG⟩:=hgrad p hp₄ κ hκ hp hq U hU z hz hs RU RV hspec
  let CU:=fun ξ x=>∑j,matchedCellU p κ hp hq ξ (z ξ) j x
  let CV:=fun ξ x=>∑j,matchedCellV p κ hp hq ξ (z ξ) j x
  have hCU2 ξ:ContDiff ℝ 2 (CU ξ):=ContDiff.sum (fun j _=>
    (matched_cells_contDiff_two p κ hp hq ξ (z ξ) j).1)
  have hCV2 ξ:ContDiff ℝ 2 (CV ξ):=ContDiff.sum (fun j _=>
    (matched_cells_contDiff_two p κ hp hq ξ (z ξ) j).2)
  have hPU2 ξ (hξ:ξ∈U):ContDiffOn ℝ 2 (PU ξ) (closure Ω):=
    ContDiffOn.sum (fun j _=>(hspec ξ hξ j).2.2.1)
  have hPV2 ξ (hξ:ξ∈U):ContDiffOn ℝ 2 (PV ξ) (closure Ω):=
    ContDiffOn.sum (fun j _=>(hspec ξ hξ j).2.2.2.1)
  have hcellj (j:Fin N):ContDiffOn ℝ 1
      (fun w:(Fin N→E)×E=>matchedCellU p κ hp hq w.1 (z w.1) j w.2) (U×ˢ univ) ∧
      ContDiffOn ℝ 1 (fun w:(Fin N→E)×E=>matchedCellV p κ hp hq w.1 (z w.1) j w.2) (U×ˢ univ):=by
    constructor <;> intro w hw
    · exact (hcell p hp₁ κ hκ hp hq N z w.1 (hz.contDiffAt (hU.mem_nhds hw.1))
        j (hs w.1 hw.1 j) w.2).1.contDiffWithinAt
    · exact (hcell p hp₁ κ hκ hp hq N z w.1 (hz.contDiffAt (hU.mem_nhds hw.1))
        j (hs w.1 hw.1 j) w.2).2.contDiffWithinAt
  have hCU:ContDiffOn ℝ 1 (fun w:(Fin N→E)×E=>CU w.1 w.2) (U×ˢ univ):=
    ContDiffOn.sum (fun j _=>(hcellj j).1)
  have hCV:ContDiffOn ℝ 1 (fun w:(Fin N→E)×E=>CV w.1 w.2) (U×ˢ univ):=
    ContDiffOn.sum (fun j _=>(hcellj j).2)
  have hCUG:ContDiffOn ℝ 1 (fun w:(Fin N→E)×E=>fderiv ℝ (CU w.1) w.2) (U×ˢ univ):=by
    apply (ContDiffOn.sum (fun j _=>(hcellG p hp₂ κ hκ hp hq N U hU z hz hs j).1)).congr
    intro w _hw
    exact fderiv_fun_sum (fun j _=>(matched_cells_contDiff_two p κ hp hq w.1 (z w.1) j).1.differentiable (by norm_num) w.2)
  have hCVG:ContDiffOn ℝ 1 (fun w:(Fin N→E)×E=>fderiv ℝ (CV w.1) w.2) (U×ˢ univ):=by
    apply (ContDiffOn.sum (fun j _=>(hcellG p hp₂ κ hκ hp hq N U hU z hz hs j).2)).congr
    intro w _hw
    exact fderiv_fun_sum (fun j _=>(matched_cells_contDiff_two p κ hp hq w.1 (z w.1) j).2.differentiable (by norm_num) w.2)
  have hH ξ (hξ:ξ∈U):HarmonicOnNhd (fun x=>PU ξ x-CU ξ x) Ω ∧
      HarmonicOnNhd (fun x=>PV ξ x-CV ξ x) Ω:=by
    have he:=actual_projected_sum_equations hΩ hb hgraph p κ hp hq ξ (z ξ) (RU ξ) (RV ξ)
      (fun j=>⟨(hspec ξ hξ j).1,(hspec ξ hξ j).2.1,(hspec ξ hξ j).2.2.1,(hspec ξ hξ j).2.2.2.1⟩)
    have hcE (x:E): -Laplacian.laplacian (CU ξ) x=∑j,(max (matchedCellV p κ hp hq ξ (z ξ) j x) 0)^p ∧
        -Laplacian.laplacian (CV ξ) x=∑j,(max (matchedCellU p κ hp hq ξ (z ξ) j x) 0)^(κ*p):=by
      have hh j:=(actual_defined_physical_cells (matchedProfile p κ (z ξ j).2 hp hq) hp hq
        (p*concentrationRate κ+(z ξ j).1) (ξ j)).2.2 x
      constructor
      · dsimp only [CU]
        rw [laplacian_finite_sum_at Finset.univ _ x (fun j _=>(matched_cells_contDiff_two p κ hp hq ξ (z ξ) j).1.contDiffAt),←Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun j _=>(hh j).1)
      · dsimp only [CV]
        rw [laplacian_finite_sum_at Finset.univ _ x (fun j _=>(matched_cells_contDiff_two p κ hp hq ξ (z ξ) j).2.contDiffAt),←Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun j _=>(hh j).2)
    exact ⟨harmonicOnNhd_sub_of_laplacian_eq hΩ ((hPU2 ξ hξ).mono subset_closure) (hCU2 ξ).contDiffOn
      (fun x hx=>neg_injective ((he x hx).1.trans (hcE x).1.symm)),
      harmonicOnNhd_sub_of_laplacian_eq hΩ ((hPV2 ξ hξ).mono subset_closure) (hCV2 ξ).contDiffOn
      (fun x hx=>neg_injective ((he x hx).2.trans (hcE x).2.symm))⟩
  have heGU ξ (hξ:ξ∈U) x (hx:x∈Ω):GU ξ ⟨x,subset_closure hx⟩=fderiv ℝ (PU ξ) x:=by
    rw [(heG ξ hξ ⟨x,subset_closure hx⟩).1,fderivWithin_of_mem_nhds (mem_of_superset (hΩ.mem_nhds hx) subset_closure)]
  have heGV ξ (hξ:ξ∈U) x (hx:x∈Ω):GV ξ ⟨x,subset_closure hx⟩=fderiv ℝ (PV ξ) x:=by
    rw [(heG ξ hξ ⟨x,subset_closure hx⟩).2,fderivWithin_of_mem_nhds (mem_of_superset (hΩ.mem_nhds hx) subset_closure)]
  have hUG:=harmonic_offset_gradient_joint_contDiffOn hU hΩ hb PU CU hPU2 hCU2 hCU hCUG
    BU hBU.continuousOn (fun ξ hξ x=>(heB ξ hξ x).1) GU hGU heGU (fun ξ hξ=>(hH ξ hξ).1)
  have hVG:=harmonic_offset_gradient_joint_contDiffOn hU hΩ hb PV CV hPV2 hCV2 hCV hCVG
    BV hBV.continuousOn (fun ξ hξ x=>(heB ξ hξ x).2) GV hGV heGV (fun ξ hξ=>(hH ξ hξ).2)
  have hUv:=bcf_family_joint_contDiffOn_one hU hΩ subset_closure BU hBU
    (fun w:(Fin N→E)×E=>PU w.1 w.2) (fun ξ hξ x hx=>(heB ξ hξ ⟨x,subset_closure hx⟩).1.symm)
    _ hUG.continuousOn (fun w hw=>
      (((hPU2 w.1 hw.1 w.2 (subset_closure hw.2)).contDiffAt
        (mem_of_superset (hΩ.mem_nhds hw.2) subset_closure)).differentiableAt (by norm_num)).hasFDerivAt)
  have hVv:=bcf_family_joint_contDiffOn_one hU hΩ subset_closure BV hBV
    (fun w:(Fin N→E)×E=>PV w.1 w.2) (fun ξ hξ x hx=>(heB ξ hξ ⟨x,subset_closure hx⟩).2.symm)
    _ hVG.continuousOn (fun w hw=>
      (((hPV2 w.1 hw.1 w.2 (subset_closure hw.2)).contDiffAt
        (mem_of_superset (hΩ.mem_nhds hw.2) subset_closure)).differentiableAt (by norm_num)).hasFDerivAt)
  have hUs:ContDiffOn ℝ 1 (fun w:(Fin N→E)×E=>DeGiorgi.smoothGradField (PU w.1) w.2) (U×ˢ Ω):=by
    apply ((InnerProductSpace.toDual ℝ E).symm.contDiff.comp_contDiffOn hUG).congr
    intro w _hw
    exact smoothGradField_eq_gradient _ _
  have hVs:ContDiffOn ℝ 1 (fun w:(Fin N→E)×E=>DeGiorgi.smoothGradField (PV w.1) w.2) (U×ˢ Ω):=by
    apply ((InnerProductSpace.toDual ℝ E).symm.contDiff.comp_contDiffOn hVG).congr
    intro w _hw
    exact smoothGradField_eq_gradient _ _
  exact (hUv.prodMk hVv).prodMk (hUs.prodMk hVs)

end PlanarArxiv.Construction




