import LinearBarrierActualPotential
import GeometricComplete

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Metric
open scoped Topology ContDiff BigOperators
namespace RadialPower.LinearBarrier
open Residual Matching Geometric ProjectionCell MatchingGreen ProjectionWeak
  ProjectionBoundaryRegularity.ClassicalBridge

/-- The exterior barrier for the genuinely constructed matching branch and
the same genuine projected profiles. All expansion, potential and remainder
bounds are derived; none is a hypothesis of this final barrier endpoint. -/
theorem actual_matching_branch_barrier {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {k₀ k₁ m l u ρ σ : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0<k₀)
    (hk : k₀≤k₁) (hσ : 0<σ) (hm : 2 + σ < m)
    {K : Set (Fin n→Plane)} (hK : IsCompact K)
    (hsub : K⊆admissibleConfigurations n Ω) (hρ : 0<ρ)
    (hinside : ∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep : ∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) :
    ∃ (V : Set (Fin n→Plane)) (w : Plane→ℝ) (R U c P : ℝ),
      IsOpen V ∧ K⊆V ∧ 1≤R ∧ 0<U ∧ 0<c ∧ 0<P ∧
      ContDiffOn ℝ 2 w (closure Ω) ∧ IsH01Poisson Ω (fun _=>1) w ∧
      EqOn w (fun _=>0) (frontier Ω) ∧
      ∀p κ : ℝ,P≤p→κ∈Icc k₀ k₁→2<p ∧ 2<κ*p ∧
      ∀hp : 1<p,∀hq : 1<κ*p,
      ∃z : (Fin n→Plane)→(Fin n→ℝ×ℝ),ContDiffOn ℝ 1 z V ∧
        (∀ξ∈V,matchingSystem p κ (canonicalRobin hΩ hΩb hgraph)
          (fun x y=>canonicalGreen hΩ hΩb hgraph (x,y)) ξ (z ξ)=0) ∧
        ∀ξ∈K,∃RU RV : Fin n→Plane→ℝ,
          (∀i,
            IsH01Poisson Ω (fun x=>(max (matchedCellV p κ hp hq ξ (z ξ) i x) 0)^p)
              (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ (z ξ) RU i) ∧
            IsH01Poisson Ω (fun x=>(max (matchedCellU p κ hp hq ξ (z ξ) i x) 0)^(κ*p))
              (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ (z ξ) RV i) ∧
            ContDiffOn ℝ 2 (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ (z ξ) RU i) (closure Ω) ∧
            ContDiffOn ℝ 2 (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ (z ξ) RV i) (closure Ω) ∧
            EqOn (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ (z ξ) RU i) (fun _=>0) (frontier Ω) ∧
            EqOn (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ (z ξ) RV i) (fun _=>0) (frontier Ω)) ∧
          let δ := fun i=>Real.exp (-(p*concentrationRate κ+(z ξ i).1))
          ∀x∈exteriorDomain Ω R δ ξ,
            ContDiffAt ℝ 2 (barrier w σ R δ ξ) x ∧
            1≤barrier w σ R δ ξ x ∧ barrier w σ R δ ξ x≤U ∧
            c*residualWeight σ δ ξ x≤ -Laplacian.laplacian (barrier w σ R δ ξ) x-
              (projectedPotentialU hΩ hΩb hgraph p κ hp hq ξ (z ξ) RV x+
                projectedPotentialV hΩ hΩb hgraph p κ hp hq ξ (z ξ) RU x)*barrier w σ R δ ξ x := by
  have hm2 : 2 < m := by linarith
  obtain ⟨V,P₀,C₀,hV,hKV,hP₀,hC₀,hGeo⟩ := actual_full_local_geometric_errors
    hΩ hΩb hgraph hJ hk₀ hk hm2 hK hsub hρ hinside hsep
  obtain ⟨L,hL,hlead⟩ := canonical_leading_configuration_bound (k₁:=k₁)
    hΩ hΩb hgraph hk₀ hK hsub
  have hE : 0≤L+1 := by linarith
  obtain ⟨w,R,U,c,P₁,hR,hU,hc,_hP₁,hw,hPw,hwz,hB⟩ := uniform_actual_projected_barrier
    hΩ hΩb hgraph hJ hk₀ hk hσ hm hρ hE hC₀.le hC₀.le hK hinside
  refine ⟨V,w,R,U,c,max P₀ P₁,hV,hKV,hR,hU,hc,
    hP₀.trans_le (le_max_left _ _),hw,hPw,hwz,?_⟩
  intro p κ hpP hκ
  have hp₀ : P₀≤p := (le_max_left _ _).trans hpP
  have hp₁ : P₁≤p := (le_max_right _ _).trans hpP
  obtain ⟨hp2,hq2,hGeo⟩ := hGeo p κ hp₀ hκ
  refine ⟨hp2,hq2,?_⟩
  intro hp hq
  obtain ⟨z,hz,hmatch,hGeo⟩ := hGeo hp hq
  refine ⟨z,hz,fun ξ hξ=>(hmatch ξ hξ).1,?_⟩
  intro ξ hξ
  obtain ⟨RU,RV,hspec,hloc⟩ := hGeo ξ hξ
  refine ⟨RU,RV,hspec,?_⟩
  have hzbound : ‖z ξ‖≤L+1 := (norm_le_norm_sub_add (z ξ)
    (leadingConfiguration κ (canonicalRobin hΩ hΩb hgraph)
      (fun x y=>canonicalGreen hΩ hΩb hgraph (x,y)) ξ)).trans
    (by linarith [(hmatch ξ (hKV hξ)).2,hlead κ hκ ξ hξ])
  have hzi : ∀i,|(z ξ i).1|≤L+1 ∧ |(z ξ i).2|≤L+1 := by
    intro i
    have hn := (norm_le_pi_norm (z ξ) i).trans hzbound
    exact ⟨by simpa only [Real.norm_eq_abs] using (norm_fst_le (z ξ i)).trans hn,
      by simpa only [Real.norm_eq_abs] using (norm_snd_le (z ξ i)).trans hn⟩
  apply (hB p κ hp₁ hκ).2.2 hp hq ξ hξ (z ξ) hzi RU RV hspec (hmatch ξ (hKV hξ)).1
  · intro i x hx
    exact ((hloc i).2.2 x hx).2.2.1
  · intro i x hx
    exact ((hloc i).2.2 x hx).2.2.2.2.2.2

end RadialPower.LinearBarrier
