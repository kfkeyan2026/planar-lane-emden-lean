import LinearActualRescaledSources
import LinearActualBranchMultiplier

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology BigOperators
namespace RadialPower.LinearInverse
open Matching Geometric ProjectionCell MatchingGreen ProjectionWeak Residual ProjectedLinear
  ProjectionBoundaryRegularity.ClassicalBridge

/-- Actual geometric matching constructs the projections and supplies every
input of the uniform physical right-hand-side bound. The same selected
branch and projections also retain their uniform shift and local geometric
error/remainder bounds, for the actual rescaled coefficient limit. -/
theorem actual_branch_geometric_rescaled_sources {n : ℕ} {Ω : Set GramPlane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {k₀ k₁ m l r ρ σ B : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l r) (hk₀ : 0 < k₀)
    (hk : k₀ ≤ k₁) (hm : 2 < m) {K : Set (Fin n → GramPlane)} (hK : IsCompact K)
    (hsub : K ⊆ admissibleConfigurations n Ω) (hρ : 0 < ρ)
    (hσ : 0 ≤ 2+σ) (hσ2 : σ ≤ 2)
    (hinside : ∀ ξ∈K,∀ i,ball (ξ i) (4*ρ) ⊆ Ω)
    (hsep : ∀ ξ∈K,∀ i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    {χ : ℝ → ℝ} (hχb : ∀ q,|χ q| ≤ B) :
    ∃ (U : Set (Fin n → GramPlane)) (P C Cg E : ℝ),
      IsOpen U ∧ K ⊆ U ∧ 0 < P ∧ 0 < C ∧ 0 < Cg ∧ 0 ≤ E ∧
      ∀ p κ : ℝ,P ≤ p → κ∈Icc k₀ k₁ → 2 < p ∧ 2 < κ*p ∧
      ∀ (hp : 1 < p) (hq : 1 < κ*p),
      ∃ z : (Fin n → GramPlane) → (Fin n → ℝ×ℝ),ContDiffOn ℝ 1 z U ∧
        (∀ ξ∈U,matchingSystem p κ (canonicalRobin hΩ hb hgraph)
          (fun x y => canonicalGreen hΩ hb hgraph (x,y)) ξ (z ξ)=0 ∧
          ‖z ξ-leadingConfiguration κ (canonicalRobin hΩ hb hgraph)
            (fun x y => canonicalGreen hΩ hb hgraph (x,y)) ξ‖ < 1) ∧
        ∀ ξ∈K,∃ RU RV : Fin n → GramPlane → ℝ,
          ActualProjectionSpec hΩ hb hgraph p κ hp hq ξ (z ξ) RU RV ∧
          (∀ i,|(z ξ i).1| ≤ E ∧ |(z ξ i).2| ≤ E) ∧
          (∀i x,x∈ball (ξ i) (3*ρ) →
            |actualErrorU hΩ hb hgraph p κ ξ (z ξ) i x|+
              |actualErrorV hΩ hb hgraph p κ ξ (z ξ) i x| ≤ Cg*‖x-ξ i‖) ∧
          (∀i x,x∈ball (ξ i) (3*ρ) →
            |localRemainderU hΩ hb hgraph p κ hp hq ξ (z ξ) RU i x|+
              |localRemainderV hΩ hb hgraph p κ hp hq ξ (z ξ) RV i x| ≤
                Cg*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p) ∧
          ∀ f g : GramPlane → ℝ, ContinuousOn f (closure Ω) → ContinuousOn g (closure Ω) →
          ∀ u v : GramPlane → ℝ,∀ M : ℝ,0 ≤ M → (∀x∈Ω,|u x|+|v x| ≤ M) →
          ∀ c : Fin n×Fin 2 → ℝ,
          let δ := fun j => Real.exp (-(p*concentrationRate κ+(z ξ j).1))
          let H := starGauge Ω (residualWeight σ δ ξ) f+starGauge Ω (residualWeight σ δ ξ) g
          ∀ i : Fin n,∀ x∈Ω,
            (δ i)^2*(|projectedPotentialU hΩ hb hgraph p κ hp hq ξ (z ξ) RV x*v x+
              (f x+matchedMultiplierSource χ p κ ξ (z ξ) c x)|+
              |projectedPotentialV hΩ hb hgraph p κ hp hq ξ (z ξ) RU x*u x+
              (g x+matchedMultiplierSource χ p κ ξ (z ξ) c x)|) ≤ C*(M+H+∑j,|c j|) := by
  obtain ⟨U,P₀,C₀,hU,hKU,hP₀,hC₀,hGeo⟩ := actual_full_local_geometric_errors
    hΩ hb hgraph hJ hk₀ hk hm hK hsub hρ hinside hsep
  obtain ⟨L,hL,hlead⟩ := canonical_leading_configuration_bound (k₁:=k₁)
    hΩ hb hgraph hk₀ hK hsub
  have hE : 0 ≤ L+1 := by linarith
  obtain ⟨P₁,C,hP₁,hC,hMain⟩ := uniform_actual_rescaled_sources (n:=n)
    hΩ hb hgraph hJ hk₀ hk hm hρ hE hC₀.le hC₀.le hK hinside hσ hσ2 hχb
  refine ⟨U,max P₀ P₁,C,C₀,L+1,hU,hKU,hP₀.trans_le (le_max_left _ _),hC,hC₀,hE,?_⟩
  intro p κ hpP hκ
  obtain ⟨hp2,hq2,hgeo⟩ := hGeo p κ ((le_max_left _ _).trans hpP) hκ
  refine ⟨hp2,hq2,?_⟩
  intro hp hq
  obtain ⟨z,hzC,hz,hloc⟩ := hgeo hp hq
  refine ⟨z,hzC,hz,?_⟩
  intro ξ hξ
  obtain ⟨RU,RV,hspec,hg⟩ := hloc ξ hξ
  have hzbound : ‖z ξ‖ ≤ L+1 :=
    (norm_le_norm_sub_add (z ξ) (leadingConfiguration κ (canonicalRobin hΩ hb hgraph)
      (fun x y => canonicalGreen hΩ hb hgraph (x,y)) ξ)).trans
      (by linarith [(hz ξ (hKU hξ)).2,hlead κ hκ ξ hξ])
  have hzi (i : Fin n) : |(z ξ i).1| ≤ L+1 ∧ |(z ξ i).2| ≤ L+1 := by
    have hn := (norm_le_pi_norm (z ξ) i).trans hzbound
    exact ⟨by simpa only [Real.norm_eq_abs] using (norm_fst_le (z ξ i)).trans hn,
      by simpa only [Real.norm_eq_abs] using (norm_snd_le (z ξ i)).trans hn⟩
  have herr : ∀i x,x∈ball (ξ i) (3*ρ) →
      |actualErrorU hΩ hb hgraph p κ ξ (z ξ) i x|+
        |actualErrorV hΩ hb hgraph p κ ξ (z ξ) i x| ≤ C₀*‖x-ξ i‖ :=
    fun i x hx => ((hg i).2.2 x hx).2.2.1
  have hrem : ∀i x,x∈ball (ξ i) (3*ρ) →
      |localRemainderU hΩ hb hgraph p κ hp hq ξ (z ξ) RU i x|+
        |localRemainderV hΩ hb hgraph p κ hp hq ξ (z ξ) RV i x| ≤
          C₀*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p :=
    fun i x hx => ((hg i).2.2 x hx).2.2.2.2.2.2
  exact ⟨RU,RV,hspec,hzi,herr,hrem,(hMain p κ ((le_max_right _ _).trans hpP) hκ).2.2
    hp hq ξ hξ (z ξ) hzi RU RV hspec (hz ξ (hKU hξ)).1 herr hrem⟩

end RadialPower.LinearInverse
