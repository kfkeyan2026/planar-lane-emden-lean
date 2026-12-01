import PaperReducedActualOuterC1
import PaperC2UniqueDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open scoped NNReal
open Set Filter Metric MeasureTheory RadialShooting
open scoped Topology ContDiff BigOperators
namespace PlanarArxiv.Construction
open LinearInverse Residual ProjectedLinear ProjectionCell ProjectionSpatial Geometric Matching
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
  ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual projected background outer estimate extends to the original
closure, with true within derivatives at boundary points. -/
theorem uniform_actual_projected_sum_outer_closed_C1 {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ H Cg Cr r : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2 < m) (hρ : 0 < ρ) (hH : 0 ≤ H)
    {K : Set (Fin N→E)} (hinside : ∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω) (hr : 0 < r) :
    ∃P C : ℝ,0 < P ∧ 0 < C ∧
      ∀d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p→
      let AU:=fun i=>2*Real.pi*amplitudeU d.p (d.κ*d.p)
        (d.p*concentrationRate d.κ+(d.z i).1)*
        massA (matchedProfile d.p d.κ (d.z i).2 d.hp d.hq)/(d.κ*d.p)
      let AV:=fun i=>2*Real.pi*amplitudeV d.p (d.κ*d.p)
        (d.p*concentrationRate d.κ+(d.z i).1)*
        massB (matchedProfile d.p d.κ (d.z i).2 d.hp d.hq)/d.p
      let eU:=fun x:E=>d.sumU x-∑i,AU i*canonicalGreen hΩ hb hgraph (x,d.ξ i)
      let eV:=fun x:E=>d.sumV x-∑i,AV i*canonicalGreen hΩ hb hgraph (x,d.ξ i)
      ∀x∈closure Ω,(∀i,r ≤ ‖x-d.ξ i‖)→
        ContDiffWithinAt ℝ 1 eU (closure Ω) x ∧ ContDiffWithinAt ℝ 1 eV (closure Ω) x ∧
        ∀n : ℕ,n ≤ 1→‖iteratedFDerivWithin ℝ n eU (closure Ω) x‖+‖iteratedFDerivWithin ℝ n eV (closure Ω) x‖ ≤
          C*(Real.exp (-(d.p*concentrationRate d.κ)))^(m-2)/d.p := by
  obtain ⟨P,D,hP,hD,hcell⟩ := uniform_actual_projected_cell_outer_C1
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hinside hr
  refine ⟨P,(N+1)*D,hP,by positivity,?_⟩
  intro d hp AU AV eU eV x hx hdist
  let f:=fun i x=>matchedProjectionU hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RU i x-
    AU i*canonicalGreen hΩ hb hgraph (x,d.ξ i)
  let g:=fun i x=>matchedProjectionV hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RV i x-
    AV i*canonicalGreen hΩ hb hgraph (x,d.ξ i)
  have huniq := finite_C2_uniqueDiffOn_closure hΩ hgraph
  have hj i := hcell d hp i x hx (hdist i)
  have hf i : ContDiffWithinAt ℝ 1 (f i) (closure Ω) x := (hj i).1
  have hg i : ContDiffWithinAt ℝ 1 (g i) (closure Ω) x := (hj i).2.1
  have hbound i n (hn : n ≤ 1) :
      ‖iteratedFDerivWithin ℝ n (f i) (closure Ω) x‖+
        ‖iteratedFDerivWithin ℝ n (g i) (closure Ω) x‖ ≤
        D*(Real.exp (-(d.p*concentrationRate d.κ)))^(m-2)/d.p := (hj i).2.2 n hn
  have heU : eU=(fun y=>∑i,f i y) := by
    funext y
    simp only [eU,ActualLinearBackground.sumU,f,Finset.sum_sub_distrib]
  have heV : eV=(fun y=>∑i,g i y) := by
    funext y
    simp only [eV,ActualLinearBackground.sumV,g,Finset.sum_sub_distrib]
  rw [heU,heV]
  refine ⟨ContDiffWithinAt.sum (fun i _=>hf i),ContDiffWithinAt.sum (fun i _=>hg i),?_⟩
  intro n hn
  rw [iteratedFDerivWithin_fun_sum_apply huniq hx (fun i _=>(hf i).of_le (by exact_mod_cast hn)),
    iteratedFDerivWithin_fun_sum_apply huniq hx (fun i _=>(hg i).of_le (by exact_mod_cast hn))]
  calc
    _ ≤ (∑i,‖iteratedFDerivWithin ℝ n (f i) (closure Ω) x‖)+(∑i,‖iteratedFDerivWithin ℝ n (g i) (closure Ω) x‖) :=
      add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
    _ = ∑i,(‖iteratedFDerivWithin ℝ n (f i) (closure Ω) x‖+‖iteratedFDerivWithin ℝ n (g i) (closure Ω) x‖) :=
      (Finset.sum_add_distrib).symm
    _ ≤ ∑_i : Fin N,D*(Real.exp (-(d.p*concentrationRate d.κ)))^(m-2)/d.p :=
      Finset.sum_le_sum (fun i _=>hbound i n hn)
    _ = (N : ℝ)*(D*(Real.exp (-(d.p*concentrationRate d.κ)))^(m-2)/d.p) := by simp
    _ ≤ (N+1)*D*(Real.exp (-(d.p*concentrationRate d.κ)))^(m-2)/d.p := by
      have he : 0 ≤ (Real.exp (-(d.p*concentrationRate d.κ)))^(m-2) := Real.rpow_nonneg (by positivity) _
      have hp0 : 0 < d.p := lt_trans zero_lt_one d.hp
      calc
        _ ≤ (N+1)*(D*(Real.exp (-(d.p*concentrationRate d.κ)))^(m-2)/d.p) :=
          mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (mul_nonneg hD.le he) hp0.le)
        _ = _ := by ring

end PlanarArxiv.Construction
