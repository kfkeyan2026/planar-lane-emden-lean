import PaperNonlinearActualInnerC2Holder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open LinearInverse Residual Residual.Spatial ProjectedLinear ProjectionCell Matching Geometric MatchingGreen
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual ordinary spatial jets, rather than merely a closed-set
representation, satisfy the paired original inner estimates. -/
theorem actual_nonlinear_inner_ordinary_jets {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ H Cg Cr σ η M Cc R α:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2+σ < m) (hρ:0 < ρ) (hH:0 ≤ H) (hCg:0 ≤ Cg) (hCr:0 ≤ Cr)
    {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0 < σ) (hσ2:σ ≤ 2) (hη:0 < η) (hη1:η < 1) (hηm:η ≤ m-2-σ)
    {χ:ℝ→ℝ} (hχb:∀s,|χ s| ≤ 1) (hχ:ContDiff ℝ 2 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hone:∀ s,0 ≤ s → s ≤ ρ → χ s=1) (hcut:∀ s,3*ρ ≤ s → χ s=0) (hM:0 < M) (hCc:0 ≤ Cc) (hR:0 < R) (hα:0 < α) (hα1:α < 1) :
    ∃P C:ℝ,0 < P ∧ 0 < C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p →
      ∀z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),∀c:Fin N×Fin 2→ℝ,
      let a:=(Real.exp (-(d.p*concentrationRate d.κ)))^η
      let F:=-d.closedResidual+closedNonlinearPair hb d.p (d.κ*d.p) d.hp d.hq d.closedV d.closedU z
      d.Solution χ (closedDatumExtension F.1) (closedDatumExtension F.2)
        (closedDatumExtension z.1) (closedDatumExtension z.2) c →
      ‖z‖ ≤ M*a → (∑j,|c j|) ≤ Cc*a/d.p →
      ∀i,
      let δ:=Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1))
      let v:=fun y:E=>closedDatumExtension z.1 (d.ξ i+δ•y)
      let w:=fun y:E=>closedDatumExtension z.2 (d.ξ i+δ•y)
      ContDiffOn ℝ 2 v (ball 0 (3*R)) ∧ ContDiffOn ℝ 2 w (ball 0 (3*R)) ∧
      (∀y∈closedBall (0:E) R,∀n:ℕ,n≤2 →
        ‖iteratedFDeriv ℝ n v y‖+‖iteratedFDeriv ℝ n w y‖≤C*a) ∧
      (∀y∈closedBall (0:E) R,∀y'∈closedBall (0:E) R,∀n:ℕ,n≤2 →
        ‖iteratedFDeriv ℝ n v y-iteratedFDeriv ℝ n v y'‖+
        ‖iteratedFDeriv ℝ n w y-iteratedFDeriv ℝ n w y'‖≤C*a*‖y-y'‖^α) := by
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by norm_num)
  obtain ⟨P₁,C₁,hP₁,hC₁,hHolder⟩ := actual_nonlinear_inner_C2_holder
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ hnear hone hcut hM hCc hR hα hα1
  obtain ⟨P₂,C₂,hP₂,_hC₂,hTwo⟩ := actual_nonlinear_inner_w22
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ1 hnear hM hCc hR
  refine ⟨P₁+P₂,2*C₁,by positivity,by positivity,?_⟩
  intro d hd z c a F hs hz hc i δ v w
  obtain ⟨hv,hw⟩ := hHolder d (by linarith) z c hs hz hc i
  obtain ⟨hv2,hw2,_,_⟩ := hTwo d (by linarith) z c hs hz hc i
  have huniq : UniqueDiffOn ℝ (closedBall (0:E) R) := by
    apply uniqueDiffOn_convex (convex_closedBall (0:E) R)
    rw [interior_closedBall (0:E) hR.ne']
    exact ⟨0,mem_ball_self hR⟩
  have hjv := hv.iterated_jets huniq
  have hjw := hw.iterated_jets huniq
  have hvj (y:E) (hy:y∈closedBall (0:E) R) (n:ℕ) (hn:n≤2) :
      iteratedFDerivWithin ℝ n v (closedBall (0:E) R) y=iteratedFDeriv ℝ n v y := by
    apply iteratedFDerivWithin_eq_iteratedFDeriv huniq _ hy
    exact (hv2.contDiffAt (isOpen_ball.mem_nhds
      (closedBall_subset_ball (by linarith : R<3*R) hy))).of_le (by exact_mod_cast hn)
  have hwj (y:E) (hy:y∈closedBall (0:E) R) (n:ℕ) (hn:n≤2) :
      iteratedFDerivWithin ℝ n w (closedBall (0:E) R) y=iteratedFDeriv ℝ n w y := by
    apply iteratedFDerivWithin_eq_iteratedFDeriv huniq _ hy
    exact (hw2.contDiffAt (isOpen_ball.mem_nhds
      (closedBall_subset_ball (by linarith : R<3*R) hy))).of_le (by exact_mod_cast hn)
  refine ⟨hv2,hw2,?_,?_⟩
  · intro y hy n hn
    have h1 := hjv.1 y hy n hn
    have h2 := hjw.1 y hy n hn
    rw [hvj y hy n hn] at h1
    rw [hwj y hy n hn] at h2
    nlinarith only [h1,h2]
  · intro y hy y' hy' n hn
    have h1 := hjv.2 y hy y' hy' n hn
    have h2 := hjw.2 y hy y' hy' n hn
    rw [hvj y hy n hn,hvj y' hy' n hn,dist_eq_norm] at h1
    rw [hwj y hy n hn,hwj y' hy' n hn,dist_eq_norm] at h2
    nlinarith only [h1,h2]

end PlanarArxiv.Construction
