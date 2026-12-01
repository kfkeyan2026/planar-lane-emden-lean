import PaperActualCommonBubbleLimit
import LinearPhysicalOrthogonalDilation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
open scoped NNReal
noncomputable section
open Set Filter Metric MeasureTheory RadialShooting
open scoped Topology ContDiff BigOperators
namespace PlanarArxiv.Construction
open RadialPower RadialPower.LinearInverse RadialPower.ProjectedLinear
open PlanarPDE.NormalizedBoundary
open ProjectedLinear ProjectionCell Residual Geometric Matching MatchingGreen ProjectionWeak
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Every actual finite-domain orthogonality constraint passes along the one
common subsequence; each physical entire pair is its corresponding dilation. -/
theorem actual_projected_common_dilation_limit {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α : ℝ≥0} (hholder : ∀x∈frontier Ω,BoundaryGeometry.HolderGeometry.C2alphaGraphBoundaryAt α Ω x)
    (hα : 0<α) (hα1 : α<1)
    {k₀ k₁ m l r ρ H Cg Cr σ B:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l r) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm : 2 < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr)
    {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hσ:0≤2+σ) (hσ2:σ≤2) {χ:ℝ→ℝ} (hχb:∀s,|χ s|≤B)
    (hχ:ContDiff ℝ 1 χ) (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1) :
    ∃P:ℝ,0<P ∧ ∀ (p κ:ℕ→ℝ) (κ₀:ℝ),
      Tendsto p atTop atTop → Tendsto κ atTop (𝓝 κ₀) → 0<κ₀ →
      (∀n,κ n∈Icc k₀ k₁) → (∀n,P≤p n) →
      ∀ (hp:∀n,1<p n) (hq:∀n,1<κ n*p n),
      ∀ (ξ:ℕ→Fin N→E), (∀n,ξ n∈K) →
      ∀ (z:ℕ→Fin N→ℝ×ℝ) (RU RV:ℕ→Fin N→E→ℝ),
      (∀n j,|(z n j).1|≤H ∧ |(z n j).2|≤H) →
      (∀n,ActualProjectionSpec hΩ hb hgraph (p n) (κ n) (hp n) (hq n)
        (ξ n) (z n) (RU n) (RV n)) →
      (∀n,matchingSystem (p n) (κ n) (canonicalRobin hΩ hb hgraph)
        (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) (ξ n) (z n)=0) →
      (∀n i x,x∈ball (ξ n i) (3*ρ) →
        |actualErrorU hΩ hb hgraph (p n) (κ n) (ξ n) (z n) i x|+
        |actualErrorV hΩ hb hgraph (p n) (κ n) (ξ n) (z n) i x|≤Cg*‖x-ξ n i‖) →
      (∀n i x,x∈ball (ξ n i) (3*ρ) →
        |localRemainderU hΩ hb hgraph (p n) (κ n) (hp n) (hq n) (ξ n) (z n) (RU n) i x|+
        |localRemainderV hΩ hb hgraph (p n) (κ n) (hp n) (hq n) (ξ n) (z n) (RV n) i x|≤
          Cr*(Real.exp (-(p n*concentrationRate (κ n))))^(m-2)/p n) →
      ∀(u v f g:ℕ→E→ℝ) (c:ℕ→Fin N×Fin 2→ℝ) (M:ℝ),0≤M →
      (∀n,ContDiffOn ℝ 1 (f n) Ω) → (∀n,ContDiffOn ℝ 1 (g n) Ω) →
      (∀n,ContinuousOn (f n) (closure Ω)) → (∀n,ContinuousOn (g n) (closure Ω)) →
      (∀n,ContinuousOn (u n) (closure Ω)) → (∀n,ContinuousOn (v n) (closure Ω)) →
      (∀n,IsH01Poisson Ω (fun x=>projectedPotentialU hΩ hb hgraph (p n) (κ n)
        (hp n) (hq n) (ξ n) (z n) (RV n) x*v n x+
        (f n x+matchedMultiplierSource χ (p n) (κ n) (ξ n) (z n) (c n) x)) (u n)) →
      (∀n,IsH01Poisson Ω (fun x=>projectedPotentialV hΩ hb hgraph (p n) (κ n)
        (hp n) (hq n) (ξ n) (z n) (RU n) x*u n x+
        (g n x+matchedMultiplierSource χ (p n) (κ n) (ξ n) (z n) (c n) x)) (v n)) →
      (∀n x,x∈Ω→|u n x|+|v n x|≤M) →
      Tendsto (fun n=>
        starGauge Ω (residualWeight σ (fun j=>Real.exp (-(p n*concentrationRate (κ n)+(z n j).1))) (ξ n)) (f n)+
        starGauge Ω (residualWeight σ (fun j=>Real.exp (-(p n*concentrationRate (κ n)+(z n j).1))) (ξ n)) (g n))
        atTop (𝓝 0) → Tendsto (fun n=>∑j,|c n j|) atTop (𝓝 0) →
      (∀ n (i : Fin N) (j : Fin 2), (∫ x in Ω,
        translationTestingWeight χ (Real.exp (-(p n*concentrationRate (κ n)+(z n i).1)))
          (ξ n i) j x * (u n x+v n x))=0) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ U V : Fin N → E → ℝ, ∃ b : Fin N → ℝ,
        ∀ i : Fin N, ActualBubbleLimitAt p κ κ₀ M ξ z u v i φ (U i) (V i) ∧
          ∀ x, U i x=translationCoefficientU κ₀*b i*(2+fderiv ℝ
              (fun y:E=>(globalSolution (massRatioParameter globalSolution κ₀)).u ‖y‖) x x) ∧
            V i x=translationCoefficientV κ₀*b i*(2+fderiv ℝ
              (fun y:E=>(globalSolution (massRatioParameter globalSolution κ₀)).v ‖y‖) x x) := by
  classical
  obtain ⟨P, hP, hex⟩ := actual_projected_common_bubble_limit hΩ hb hgraph hholder hα hα1 hJ hk₀ hk hm
    hρ hH hCg hCr hK hinside hσ hσ2 hχb hχ hnear
  refine ⟨P, hP, ?_⟩
  intro p κ κ₀ hpl hκl hκ₀ hκI hpP hp hq ξ hξ z RU RV hz hspec hmatch herr hrem
    u v f g c M hM hf hg hfc hgc huc hvc hu hv hval hstar hc ho
  obtain ⟨φ, hφ, U, V, hlim⟩ := hex p κ κ₀ hpl hκl hκ₀ hκI hpP hp hq ξ hξ
    z RU RV hz hspec hmatch herr hrem u v f g c M hM hf hg hfc hgc huc hvc
    hu hv hval hstar hc
  have hdil : ∀ i : Fin N, ∃ b : ℝ, ∀ x,
      U i x=translationCoefficientU κ₀*b*(2+fderiv ℝ
        (fun y:E=>(globalSolution (massRatioParameter globalSolution κ₀)).u ‖y‖) x x) ∧
      V i x=translationCoefficientV κ₀*b*(2+fderiv ℝ
        (fun y:E=>(globalSolution (massRatioParameter globalSolution κ₀)).v ‖y‖) x x) := by
    intro i
    rcases hlim i with ⟨hU, hV, hbUV, heU, heV, hconv⟩
    exact matching_blowup_orthogonality_is_dilation hΩ hρ hpl hκl hκ₀
      (fun n => (hz n i).1) (fun n => ξ n i)
      (fun n => (ball_subset_ball (by linarith : ρ ≤ 4*ρ)).trans (hinside (ξ n) (hξ n) i))
      (fun n => (huc n).mono subset_closure) (fun n => (hvc n).mono subset_closure)
      hM hval hU hV heU heV hbUV hφ (fun R => (hconv R).1)
      (fun R => (hconv R).2.1) hχ.continuous hnear hχb (fun n j => ho n i j)
  choose b hb' using hdil
  exact ⟨φ, hφ, U, V, b, fun i => ⟨hlim i, hb' i⟩⟩

end PlanarArxiv.Construction
