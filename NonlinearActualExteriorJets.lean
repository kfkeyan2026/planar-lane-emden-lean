import NonlinearExteriorChartAssembly
import NonlinearExteriorJetData
import NonlinearCompactSubsetHolder
import ProjectionGlobalHolderExponent

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace RadialPower.NonlinearFixedPoint
open LinearInverse Residual Residual.Spatial ProjectedLinear ProjectionCell Matching Geometric
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
  ProjectionBoundaryRegularity ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HP" => ProjectionBoundaryRegularity.UpperHalfPlane

/-- Uniform actual exterior C2 and prescribed Holder jets, on the original
closure and open domain, for the same projected nonlinear correction. -/
theorem actual_nonlinear_exterior_spatial_jets {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {k₀ k₁ m l u ρ H Cg Cr σ η M Cc r : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2+σ < m) (hρ : 0 < ρ) (hH : 0 ≤ H) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr)
    {K : Set (Fin N→E)} (hK : IsCompact K)
    (hinside : ∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep : ∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0 < σ) (hσ2 : σ ≤ 2) (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m-2-σ)
    {χ : ℝ→ℝ} (hχb : ∀s,|χ s| ≤ 1) (hχ : ContDiff ℝ 2 χ)
    (hnear : ∀ᶠs in 𝓝 (0:ℝ),χ s=1) (hM : 0 < M) (hCc : 0 ≤ Cc) (hr : 0 < r)
    {α:ℝ} (hα:0 < α) (hα1:α < 1) :
    ∃P C:ℝ,0 < P ∧ 0 < C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p→
      ∀z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),∀c:Fin N×Fin 2→ℝ,
      let ε:=(Real.exp (-(d.p*concentrationRate d.κ)))^η
      let G:=-d.closedResidual+closedNonlinearPair hb d.p (d.κ*d.p) d.hp d.hq d.closedV d.closedU z
      d.Solution χ (closedDatumExtension G.1) (closedDatumExtension G.2)
        (closedDatumExtension z.1) (closedDatumExtension z.2) c→
      ‖z‖ ≤ M*ε→(∑j,|c j|) ≤ Cc*ε/d.p→
      ActualExteriorC2Bound Ω d.ξ r α (closedDatumExtension z.1)
        (closedDatumExtension z.2) (C*ε):=by
  classical
  obtain ⟨q,hq,hqα⟩:=holder_exponent_exists_morrey hα hα1
  obtain ⟨J,A,hcover,hF⟩:=exterior_finite_nested_atlas hΩ hb hgraph
    (show 0 < r/4 by positivity)
  let F:=Classical.choice hF
  let I:Type:={x:closure Ω // x∈J}
  let U:I→Set E:=fun i=>(A i.val).patch
  have hU:∀i,IsOpen (U i):=fun i=>(A i.val).patch_open
  have hcover':closure Ω⊆⋃i:I,U i:=by
    intro x hx
    obtain ⟨a,ha,hxa⟩:=mem_iUnion₂.mp (hcover hx)
    exact mem_iUnion.mpr ⟨⟨a,ha⟩,hxa⟩
  have hlocal:=fun i:I=>actual_nonlinear_exterior_chart_jets
    hΩ hb hgraph hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep hσ hσ2 hη hη1 hηm
    hχb hχ hnear hM hCc hr (A i.val) (F i.val) hq
  choose P B hP hB hlocal using hlocal
  let P₀:ℝ:=1+∑i:I,|P i|
  have hP₀:0 < P₀:=by
    have hh:0 ≤ ∑i:I,|P i|:=Finset.sum_nonneg (fun _ _=>abs_nonneg _)
    dsimp [P₀]
    linarith
  have hPP (i:I):P i ≤ P₀:=by
    have hh:=Finset.single_le_sum (f:=fun i:I=>|P i|)
      (fun _ _=>abs_nonneg _) (Finset.mem_univ i)
    dsimp [P₀]
    linarith [le_abs_self (P i)]
  obtain ⟨C,hC,hglue⟩:=compact_subset_local_holder_bound hb.isCompact_closure
    U hU hcover' B hα.le
  refine ⟨P₀,2*C,hP₀,by positivity,?_⟩
  intro d hp z c ε G hsol hz hc
  have hε:0 ≤ ε:=Real.rpow_nonneg (Real.exp_pos _).le _
  let S:Set E:=closure Ω∩{x|∀i,r ≤ ‖x-d.ξ i‖}
  have hS:S⊆closure Ω:=inter_subset_left
  have hl (i:I) (x:E) (hx:x∈S∩U i):=
    hlocal i d ((hPP i).trans hp) z c hsol hz hc x hx.2 hx.1.2
  have hreg:∀x∈closure Ω,(∀i,r ≤ ‖x-d.ξ i‖)→
      ContDiffWithinAt ℝ 2 (closedDatumExtension z.1:E→ℝ) (closure Ω) x ∧
      ContDiffWithinAt ℝ 2 (closedDatumExtension z.2:E→ℝ) (closure Ω) x:=by
    intro x hx hfar
    obtain ⟨i,hi⟩:=mem_iUnion.mp (hcover' hx)
    have hh:=hl i x ⟨⟨hx,hfar⟩,hi⟩
    exact ⟨(contDiffWithinAt_inter ((hU i).mem_nhds hi)).mp (hh.1.1 x ⟨hx,hi⟩),
      (contDiffWithinAt_inter ((hU i).mem_nhds hi)).mp (hh.1.2 x ⟨hx,hi⟩)⟩
  have hu (n:ℕ) (hn:n ≤ 2):=
    hglue hS (fun x=>iteratedFDerivWithin ℝ n (closedDatumExtension z.1:E→ℝ) (closure Ω) x) ε hε
      (by
        intro i x hx
        have hh:=(hl i x hx).2.1 x ⟨hx.1.1,hx.2⟩ n hn
        exact (le_add_of_nonneg_right (norm_nonneg _)).trans hh)
      (by
        intro i x hx y hy
        have hh:=(hl i x hx).2.2 x ⟨hx.1.1,hx.2⟩ y ⟨hy.1.1,hy.2⟩ n hn
        rw [hqα] at hh
        exact (le_add_of_nonneg_right (norm_nonneg _)).trans hh)
  have hv (n:ℕ) (hn:n ≤ 2):=
    hglue hS (fun x=>iteratedFDerivWithin ℝ n (closedDatumExtension z.2:E→ℝ) (closure Ω) x) ε hε
      (by
        intro i x hx
        have hh:=(hl i x hx).2.1 x ⟨hx.1.1,hx.2⟩ n hn
        exact (le_add_of_nonneg_left (norm_nonneg _)).trans hh)
      (by
        intro i x hx y hy
        have hh:=(hl i x hx).2.2 x ⟨hx.1.1,hx.2⟩ y ⟨hy.1.1,hy.2⟩ n hn
        rw [hqα] at hh
        exact (le_add_of_nonneg_left (norm_nonneg _)).trans hh)
  apply actualExteriorC2Bound_of_closed hΩ (finite_C4_uniqueDiffOn_closure hΩ hb hgraph) hreg
  · intro x hx hfar n hn
    have h1:=(hu n hn).1 x ⟨hx,hfar⟩
    have h2:=(hv n hn).1 x ⟨hx,hfar⟩
    nlinarith only [h1,h2]
  · intro x hx y hy hfar hfar' n hn
    have h1:=(hu n hn).2 x ⟨hx,hfar⟩ y ⟨hy,hfar'⟩
    have h2:=(hv n hn).2 x ⟨hx,hfar⟩ y ⟨hy,hfar'⟩
    nlinarith only [h1,h2]

end RadialPower.NonlinearFixedPoint
