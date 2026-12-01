import PaperReducedCanonicalGreenSymmetry
import PaperConstructionMatching
import PaperNonlinearCorrectedClassical
import PaperProjectionFormulaComplete
import PaperNonlinearNormalizedBackgroundFormula
import ResidualProjectionUnique

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric MeasureTheory RadialShooting
open scoped Topology ContDiff BigOperators
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.ReducedEquations RadialPower.NonlinearFixedPoint
open scoped NNReal
namespace PlanarArxiv.Construction
open LinearInverse Residual ProjectedLinear ProjectionCell ProjectionSpatial Geometric Matching
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The full projection formula transfers to the very same previously
constructed background by genuine Poisson uniqueness. The outer errors
and their actual within-derivatives remain uniformly small on the closure. -/
theorem uniform_actual_projected_cell_outer_C1 {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀ x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ H Cg Cr r:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀ ≤ k₁)
    (hm : 2 < m) (hρ:0<ρ) (hH:0 ≤ H)
    {K:Set (Fin N→E)} (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω) (hr:0<r) :
    ∃P C:ℝ,0<P ∧ 0<C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p→∀i,
      let L:=d.p*concentrationRate d.κ+(d.z i).1
      let sol:=matchedProfile d.p d.κ (d.z i).2 d.hp d.hq
      let AU:=2*Real.pi*amplitudeU d.p (d.κ*d.p) L*massA sol/(d.κ*d.p)
      let AV:=2*Real.pi*amplitudeV d.p (d.κ*d.p) L*massB sol/d.p
      let eU:=fun x:E=>matchedProjectionU hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RU i x-
        AU*canonicalGreen hΩ hb hgraph (x,d.ξ i)
      let eV:=fun x:E=>matchedProjectionV hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RV i x-
        AV*canonicalGreen hΩ hb hgraph (x,d.ξ i)
      ∀x∈closure Ω,r ≤ ‖x-d.ξ i‖→
        ContDiffWithinAt ℝ 1 eU (closure Ω) x ∧ ContDiffWithinAt ℝ 1 eV (closure Ω) x ∧
        ∀n:ℕ,n ≤ 1→
          ‖iteratedFDerivWithin ℝ n eU (closure Ω) x‖+
          ‖iteratedFDerivWithin ℝ n eV (closure Ω) x‖ ≤
            C*(Real.exp (-(d.p*concentrationRate d.κ)))^(m-2)/d.p := by
  obtain ⟨P₀,C₀,D,hP₀,_hC₀,hD,hProjection⟩ := actual_full_projection_formula
    hΩ hb hgraph (α:=α₀) hholder hα₀ hα₀1 le_rfl hJ hk₀ hk hm
    (d:=4*ρ) (by positivity) hr hH
  obtain ⟨PS,hPS,hShift⟩ := hJ.uniform_shift hk₀ hk hH
  refine ⟨P₀+PS,D,by positivity,hD,?_⟩
  intro d hp i L sol AU AV eU eV
  have hshift := hShift d.p d.κ (d.z i).2 (by linarith) d.hκ (d.hz i).2
  obtain ⟨_,_,_,hProj⟩ := hProjection d.p d.κ _ (d.z i).1 (by linarith) d.hκ hshift (d.hz i).1
  have hi := hinside d.ξ d.hξ i
  have hξ:d.ξ i∈Ω := hi (mem_ball_self (by positivity))
  obtain ⟨RU,RV,_hRU,_hRV,_hRUH,_hRVH,_hRUb,_hRVb,hPU,hPV,hPUreg,hPVreg,
    _hPUz,_hPVz,_hPUeq,_hPVeq,_hrem,hout⟩ := hProj sol (d.ξ i) hi
  let HH:=greenRegularPart hΩ hb hgraph (d.ξ i) hξ
  let GG:=fun x:E=>Real.log (1/‖x-d.ξ i‖)/(2*Real.pi)-HH x
  let PU:=fun x:E=>projectionLeadingU sol (d.z i).1 (d.ξ i) HH x-RU x
  let PV:=fun x:E=>projectionLeadingV sol (d.z i).1 (d.ξ i) HH x-RV x
  have hPU' : IsH01Poisson Ω
      (fun x=>(max (matchedCellV d.p d.κ d.hp d.hq d.ξ d.z i x) 0)^d.p) PU := by
    simpa only [PU,HH,projectionLeadingU,matchedCellV,sol] using hPU
  have hPV' : IsH01Poisson Ω
      (fun x=>(max (matchedCellU d.p d.κ d.hp d.hq d.ξ d.z i x) 0)^(d.κ*d.p)) PV := by
    simpa only [PV,HH,projectionLeadingV,matchedCellU,sol] using hPV
  have hPUc:ContDiffOn ℝ 2 PU (closure Ω) := by
    simpa only [PU,HH,projectionLeadingU] using hPUreg
  have hPVc:ContDiffOn ℝ 2 PV (closure Ω) := by
    simpa only [PV,HH,projectionLeadingV] using hPVreg
  have heU:=classical_poisson_unique_on_closure hΩ hb (d.hspec i).1 hPU'
    (d.hspec i).2.2.1.continuousOn hPUc.continuousOn
  have heV:=classical_poisson_unique_on_closure hΩ hb (d.hspec i).2.1 hPV'
    (d.hspec i).2.2.2.1.continuousOn hPVc.continuousOn
  let EU:=fun x:E=>PU x-AU*GG x
  let EV:=fun x:E=>PV x-AV*GG x
  have hEU:EqOn eU EU (closure Ω) := by
    intro x hx
    dsimp only [eU,EU]
    rw [heU hx]
    simp only [GG,HH,canonicalGreen,regularPartJoint_eq_greenRegularPart hΩ hb hgraph hξ,one_div,Real.log_inv]
  have hEV:EqOn eV EV (closure Ω) := by
    intro x hx
    dsimp only [eV,EV]
    rw [heV hx]
    simp only [GG,HH,canonicalGreen,regularPartJoint_eq_greenRegularPart hΩ hb hgraph hξ,one_div,Real.log_inv]
  intro x hx hdist
  have hOut := hout x hx hdist
  change ContDiffWithinAt ℝ 1 EU (closure Ω) x ∧ ContDiffWithinAt ℝ 1 EV (closure Ω) x ∧
    ∀n:ℕ,n ≤ 1→‖iteratedFDerivWithin ℝ n EU (closure Ω) x‖+
      ‖iteratedFDerivWithin ℝ n EV (closure Ω) x‖ ≤
        D*(Real.exp (-(d.p*concentrationRate d.κ)))^(m-2)/d.p at hOut
  have heu:eU=ᶠ[𝓝[closure Ω] x] EU := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact hEU hy
  have hev:eV=ᶠ[𝓝[closure Ω] x] EV := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact hEV hy
  refine ⟨hOut.1.congr_of_eventuallyEq heu (hEU hx),hOut.2.1.congr_of_eventuallyEq hev (hEV hx),?_⟩
  intro n hn
  rw [heu.iteratedFDerivWithin_eq (hEU hx) n,hev.iteratedFDerivWithin_eq (hEV hx) n]
  exact hOut.2.2 n hn

end PlanarArxiv.Construction
