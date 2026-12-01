import LinearClosedDirichletGraphBridge
import LinearFiniteInverseContinuity
import PaperSameBranchWeightContinuity
import PaperActualHomogeneousKernel
import PaperClosedDirichletGraph

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
open Set Filter Metric MeasureTheory
open scoped Topology BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open RadialPower RadialPower.ProjectedLinear RadialPower.LinearInverse
open ProjectedLinear Matching MatchingGreen ProjectionWeak
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual finite inverse, including every multiplier, is continuous in
operator norm jointly in configuration and kappa. Its homogeneous kernel
is proved zero from the projected estimates, not assumed. No continuity
of the chosen matching roots or harmonic remainders is an input. -/
theorem actual_matching_solution_operator_continuous {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α : ℝ≥0} (hholder : ∀ x∈frontier Ω,C2alphaGraphBoundaryAt α Ω x)
    (hα : 0<α) (hα1 : α<1)
    {k₀ k₁ m l r ρ H Cg Cr σ η : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l r) (hk₀ : 0<k₀) (hk : k₀≤k₁)
    (hm : 2+σ < m) (hρ : 0<ρ) (hH : 0≤H) (hCg : 0≤Cg) (hCr : 0≤Cr)
    {K : Set (Fin N→E)} (hK : IsCompact K)
    (hinside : ∀ ξ∈K,∀ i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep : ∀ ξ∈K,∀ i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0<σ) (hσ2 : σ≤2) (hη : 0<η) (hη1 : η<1) (hηm : η < m-2)
    {χ : ℝ→ℝ} (hχb : ∀ s,|χ s|≤1) (hχ : ContDiff ℝ 2 χ)
    (hnear : ∀ᶠ s in 𝓝 (0:ℝ),χ s=1) (hcut : ∀ s,3*ρ ≤ s → χ s=0) :
    ∃ G : (closure Ω →ᵇ ℝ)→L[ℝ](closure Ω →ᵇ ℝ),
      IsCompactOperator G ∧ ClosedDirichletGraph G ∧
      ∃ P : ℝ,0<P ∧ ∀ p : ℝ,P≤p →
      ∀ d : (Icc k₀ k₁ × K)→ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,
      (∀ t,(d t).p=p) → (∀ t,(d t).κ=t.1) → (∀ t,(d t).ξ=t.2) →
      (∀ t,‖(d t).z-leadingConfiguration t.1 (canonicalRobin hΩ hb hgraph)
        (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) t.2‖≤1) →
      ∃ A B : (Icc k₀ k₁ × K)→closure Ω →ᵇ ℝ,
      ∃ Q : (Icc k₀ k₁ × K)→(Fin N×Fin 2)→closure Ω →ᵇ ℝ,
      Continuous A ∧ Continuous B ∧ (∀ j,Continuous (fun t=>Q t j)) ∧
      (∀ t (x : closure Ω),A t x=(d t).potentialU x ∧ B t x=(d t).potentialV x) ∧
      (∀ t j (x : closure Ω),Q t j x=(d t).testingWeight χ j x) ∧
      let S := fun t=>finiteSolutionOperator G
        (ContinuousLinearMap.mul ℝ (closure Ω →ᵇ ℝ) (A t))
        (ContinuousLinearMap.mul ℝ (closure Ω →ᵇ ℝ) (B t))
        (finiteClosedSource (Q t)) (finiteClosedOrthogonality hΩ hb (Q t))
      Continuous S ∧ ∀ t (f g : closure Ω →ᵇ ℝ),
        let z:=S t (f,g)
        (d t).Solution χ (closedDatumExtension f) (closedDatumExtension g)
          (closedDatumExtension z.1.1) (closedDatumExtension z.1.2) z.2 := by
  have hsub : K⊆admissibleConfigurations N Ω := by
    intro ξ hξ
    refine ⟨fun i=>hinside ξ hξ i (mem_ball_self (by positivity)),?_⟩
    intro i j hij he
    have hi : ξ i∈ball (ξ i) (4*ρ) := mem_ball_self (by positivity)
    exact Set.disjoint_left.mp (hsep ξ hξ i j hij) hi (by simpa [he] using hi)
  obtain ⟨G,hGc,hG⟩ := exists_compact_dirichlet_operator_graph hΩ hb hgraph
  obtain ⟨P₀,hP₀,hzero⟩ := actual_homogeneous_projected_kernel_zero hΩ hb hgraph hholder hα hα1
    hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep hσ hσ2 hη hη1 hηm hχb hχ hnear hcut
  obtain ⟨P₁,_hP₁,hcoef⟩ := actual_same_branch_coefficients_continuous hΩ hb hgraph hJ hk₀ hk hK hsub
  obtain ⟨P₂,_hP₂,hweight⟩ := actual_same_branch_weights_continuous hΩ hb hgraph hJ hk₀ hk hK hsub hχ.continuous
  let P := max P₀ (max P₁ (max P₂ (max 3 (3/k₀))))
  refine ⟨G,hGc,hG,P,hP₀.trans_le (le_max_left _ _),?_⟩
  intro p hp d hdp hdk hdx htube
  have hp₀ : P₀≤p := (le_max_left _ _).trans hp
  have hp₁ : P₁≤p := (le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hp₂ : P₂≤p := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hp))
  have hp3 : 3≤p := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hp)))
  have hpdiv : 3/k₀≤p := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hp)))
  have hp1 : 1<p := by linarith
  have hq1 (κ : Icc k₀ k₁) : 1<(κ:ℝ)*p := by
    have hz : 3≤p*k₀ := (div_le_iff₀ hk₀).mp hpdiv
    have hh := mul_le_mul_of_nonneg_right κ.property.1 (show 0≤p by linarith)
    nlinarith
  have hmatch (t : Icc k₀ k₁ × K) : matchingSystem p t.1 (canonicalRobin hΩ hb hgraph)
      (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) t.2 (d t).z=0 := by
    simpa only [hdp t,hdk t,hdx t] using (d t).hmatch
  have hspec (t : Icc k₀ k₁ × K) : ActualProjectionSpec hΩ hb hgraph p t.1 hp1 (hq1 t.1)
      t.2 (d t).z (d t).RU (d t).RV := by
    simpa only [hdp t,hdk t,hdx t] using (d t).hspec
  obtain ⟨A,B,hAc,hBc,hAB⟩ := hcoef p hp₁ hp1 hq1 (fun t=>(d t).z)
    hmatch htube (fun t=>(d t).RU) (fun t=>(d t).RV) hspec
  obtain ⟨Q,hQc,hQ⟩ := hweight p hp₂ (fun t=>(d t).z) hmatch htube
  have hAB' (t) (x : closure Ω) : A t x=(d t).potentialU x ∧ B t x=(d t).potentialV x := by
    simpa only [ActualLinearBackground.potentialU,ActualLinearBackground.potentialV,
      hdp t,hdk t,hdx t] using hAB t x
  have hQ' (t) (j) (x : closure Ω) : Q t j x=(d t).testingWeight χ j x := by
    simpa only [ActualLinearBackground.testingWeight,hdp t,hdk t,hdx t] using hQ t j x
  have hkernel (t) : ∀ u v c,u=G (A t*v+finiteClosedSource (Q t) c) →
      v=G (B t*u+finiteClosedSource (Q t) c) →
      finiteClosedOrthogonality hΩ hb (Q t) (u,v)=0 →u=0 ∧ v=0 ∧ c=0 := by
    apply closed_algebraic_kernel_zero_of_weak_kernel hΩ hb G hG (A t) (B t) (Q t)
      (d t).potentialU (d t).potentialV ((d t).testingWeight χ)
      (fun x=>(hAB' t x).1) (fun x=>(hAB' t x).2) (hQ' t)
    intro u v c hs
    exact hzero ((d t).toC1Data χ (fun _=>0) (fun _=>0) u v c
      continuousOn_const continuousOn_const contDiffOn_const contDiffOn_const hs)
      (by simpa only [ActualLinearBackground.toC1Data,hdp t] using hp₀) rfl rfl
  refine ⟨A,B,Q,hAc,hBc,hQc,hAB',hQ',?_,?_⟩
  · exact continuous_iff_continuousAt.mpr (fun t=>
      finite_closed_solution_operator_continuousAt hΩ hb G hGc
        hAc.continuousAt hBc.continuousAt (fun j=>(hQc j).continuousAt) (hkernel t))
  · intro t f g
    have hs := (finite_solution_operator_spec G
      (ContinuousLinearMap.mul ℝ (closure Ω →ᵇ ℝ) (A t))
      (ContinuousLinearMap.mul ℝ (closure Ω →ᵇ ℝ) (B t))
      (finiteClosedSource (Q t)) (finiteClosedOrthogonality hΩ hb (Q t)) hGc (hkernel t) f g).1
    exact closed_fixed_point_is_coupled_solution hΩ hb G hG (A t) (B t) (Q t)
      (d t).potentialU (d t).potentialV ((d t).testingWeight χ)
      (fun x=>(hAB' t x).1) (fun x=>(hAB' t x).2) (hQ' t) f g _ _ _ hs.1 hs.2.1 hs.2.2

end PlanarArxiv.Construction
