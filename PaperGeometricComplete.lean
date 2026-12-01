import PaperGeometricActualErrors
import PaperGeometricClassicalUniformRemainder
import GeometricConfigurationRadius

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
open Set Metric
open scoped BigOperators
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Geometric RadialPower.Matching RadialPower.ProjectionCell RadialPower.MatchingGreen RadialPower.ProjectionWeak
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem canonical_leading_configuration_bound {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ : ℝ} (hk₀ : 0<k₀) {K : Set (Fin n→Plane)} (hK : IsCompact K)
    (hsub : K⊆admissibleConfigurations n Ω) :
    ∃L : ℝ, 0<L ∧ ∀κ∈Icc k₀ k₁, ∀ξ∈K,
      ‖leadingConfiguration κ (canonicalRobin hΩ hΩb hgraph)
        (fun x y=>canonicalGreen hΩ hΩb hgraph (x,y)) ξ‖≤L := by
  have hR : ∀ξ∈K, ∀i, ContDiffAt ℝ 1 (canonicalRobin hΩ hΩb hgraph) (ξ i) := by
    intro ξ hξ i
    have hi := (hsub hξ).1 i
    exact ((canonicalRobin_contDiffOn_one hΩ hΩb hgraph) (ξ i) hi).contDiffAt (hΩ.mem_nhds hi)
  have hD : IsOpen {y : Plane×Plane | y.1∈Ω ∧ y.2∈Ω ∧ y.1≠y.2} :=
    (hΩ.preimage continuous_fst).inter ((hΩ.preimage continuous_snd).inter
      (isOpen_ne_fun continuous_fst continuous_snd))
  have hG : ∀ξ∈K, ∀i j, i≠j →
      ContDiffAt ℝ 1 (canonicalGreen hΩ hΩb hgraph) (ξ i,ξ j) := by
    intro ξ hξ i j hij
    have hz : (ξ i,ξ j)∈{y : Plane×Plane | y.1∈Ω ∧ y.2∈Ω ∧ y.1≠y.2} :=
      ⟨(hsub hξ).1 i,(hsub hξ).1 j,(hsub hξ).2 i j hij⟩
    exact ((canonicalGreen_contDiffOn_one hΩ hΩb hgraph) (ξ i,ξ j) hz).contDiffAt (hD.mem_nhds hz)
  obtain ⟨L,hL,hb⟩ := leadingConfiguration_uniform_C1 (k₁:=k₁)
    (G:=fun x y=>canonicalGreen hΩ hΩb hgraph (x,y)) hk₀ hK hR hG
  exact ⟨L,hL,fun κ hκ ξ hξ=>(hb κ hκ ξ hξ).1⟩

/-- Original Lemma 3.12, with the original fixed exponent/shooting interval
and separated core radius. The matching branch is constructed by the verified Proposition 3.11 backend; the
same actual classical zero-Dirichlet projections yield the local formula.
No geometric error, gradient bound or projection remainder is assumed. -/
theorem actual_full_local_geometric_errors {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α : ℝ≥0} (hholder : ∀ x ∈ frontier Ω,C2alphaGraphBoundaryAt α Ω x)
    (hα : 0 < α) (hα1 : α < 1)
    {k₀ k₁ m l u ρ : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0<k₀)
    (hk : k₀≤k₁) (hm : 2 < m) {K : Set (Fin n→Plane)} (hK : IsCompact K)
    (hsub : K⊆admissibleConfigurations n Ω) (hρ : 0<ρ)
    (hinside : ∀ξ∈K, ∀i, ball (ξ i) (4*ρ)⊆Ω)
    (hsep : ∀ξ∈K, ∀i j, i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) :
    ∃(U : Set (Fin n→Plane)) (P C : ℝ), IsOpen U ∧ K⊆U ∧ 0<P ∧ 0<C ∧
      ∀p κ : ℝ, P≤p → κ∈Icc k₀ k₁ → 2<p ∧ 2<κ*p ∧
      ∀hp : 1<p, ∀hq : 1<κ*p,
      ∃z : (Fin n→Plane)→(Fin n→ℝ×ℝ), ContDiffOn ℝ 1 z U ∧
        (∀ξ∈U, matchingSystem p κ (canonicalRobin hΩ hΩb hgraph)
          (fun x y=>canonicalGreen hΩ hΩb hgraph (x,y)) ξ (z ξ)=0 ∧
          ‖z ξ-leadingConfiguration κ (canonicalRobin hΩ hΩb hgraph)
            (fun x y=>canonicalGreen hΩ hΩb hgraph (x,y)) ξ‖<1) ∧
        ∀ξ∈K, ∃RU RV : Fin n→Plane→ℝ,
          (∀i, IsH01Poisson Ω (fun x=>(max (matchedCellV p κ hp hq ξ (z ξ) i x) 0)^p)
            (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ (z ξ) RU i) ∧
            IsH01Poisson Ω (fun x=>(max (matchedCellU p κ hp hq ξ (z ξ) i x) 0)^(κ*p))
            (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ (z ξ) RV i) ∧
            ContDiffOn ℝ 2 (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ (z ξ) RU i) (closure Ω) ∧
            ContDiffOn ℝ 2 (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ (z ξ) RV i) (closure Ω) ∧
            EqOn (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ (z ξ) RU i) (fun _=>0) (frontier Ω) ∧
            EqOn (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ (z ξ) RV i) (fun _=>0) (frontier Ω)) ∧
          ∀i : Fin n,
            actualErrorU hΩ hΩb hgraph p κ ξ (z ξ) i (ξ i)=0 ∧
            actualErrorV hΩ hΩb hgraph p κ ξ (z ξ) i (ξ i)=0 ∧
            ∀x∈ball (ξ i) (3*ρ),
              ContDiffAt ℝ 1 (actualErrorU hΩ hΩb hgraph p κ ξ (z ξ) i) x ∧
              ContDiffAt ℝ 1 (actualErrorV hΩ hΩb hgraph p κ ξ (z ξ) i) x ∧
              |actualErrorU hΩ hΩb hgraph p κ ξ (z ξ) i x|+
                |actualErrorV hΩ hΩb hgraph p κ ξ (z ξ) i x|≤C*‖x-ξ i‖ ∧
              ‖gradient (actualErrorU hΩ hΩb hgraph p κ ξ (z ξ) i) x‖+
                ‖gradient (actualErrorV hΩ hΩb hgraph p κ ξ (z ξ) i) x‖≤C ∧
              (∑j,matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ (z ξ) RU j x)=
                matchedCellU p κ hp hq ξ (z ξ) i x+
                  (amplitudeU p (κ*p) (p*concentrationRate κ+(z ξ i).1)/(κ*p))*
                    actualErrorU hΩ hΩb hgraph p κ ξ (z ξ) i x+
                  localRemainderU hΩ hΩb hgraph p κ hp hq ξ (z ξ) RU i x ∧
              (∑j,matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ (z ξ) RV j x)=
                matchedCellV p κ hp hq ξ (z ξ) i x+
                  (amplitudeV p (κ*p) (p*concentrationRate κ+(z ξ i).1)/p)*
                    actualErrorV hΩ hΩb hgraph p κ ξ (z ξ) i x+
                  localRemainderV hΩ hΩb hgraph p κ hp hq ξ (z ξ) RV i x ∧
              |localRemainderU hΩ hΩb hgraph p κ hp hq ξ (z ξ) RU i x|+
                |localRemainderV hΩ hΩb hgraph p κ hp hq ξ (z ξ) RV i x|≤
                  C*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p := by
  obtain ⟨U,P₀,_C₀,hU,hKU,_hUa,hP₀,_hC₀,hbranch⟩ :=
    actual_full_matching hΩ hΩb hgraph hk₀ hk hK hsub
  obtain ⟨L,hL,hlead⟩ := canonical_leading_configuration_bound (k₁:=k₁) hΩ hΩb hgraph hk₀ hK hsub
  have hE : 0≤L+1 := by linarith
  obtain ⟨P₁,C₁,hP₁,hC₁,hrem⟩ := uniform_classical_actual_local_remainder (n:=n)
    hΩ hΩb hgraph hholder hα hα1 hJ hk₀ hk hm hρ hE
  obtain ⟨P₂,C₂,hP₂,hC₂,herr⟩ := uniform_actual_geometric_errors
    hΩ hΩb hgraph hJ hk₀ hk hE hK hρ hinside hsep
  refine ⟨U,max P₀ (max P₁ P₂),max C₁ C₂,hU,hKU,
    hP₀.trans_le (le_max_left _ _),hC₁.trans_le (le_max_left _ _),?_⟩
  intro p κ hp hκ
  have hp₀ : P₀≤p := (le_max_left _ _).trans hp
  have hp₁ : P₁≤p := (le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hp₂ : P₂≤p := (le_max_right _ _).trans ((le_max_right _ _).trans hp)
  obtain ⟨_hp1,_hq1,z,hzOn,hz⟩ := hbranch p κ hp₀ hκ
  obtain ⟨hp2,hq2,hr⟩ := hrem p κ hp₁ hκ
  have he := (herr p κ hp₂ hκ).2.2
  refine ⟨hp2,hq2,?_⟩
  intro hpp hqp
  refine ⟨z,hzOn,fun ξ hξ=>⟨(hz ξ hξ).2.2.2.1,(hz ξ hξ).2.2.1⟩,?_⟩
  intro ξ hξ
  have hzbound : ‖z ξ‖≤L+1 := (norm_le_norm_sub_add (z ξ)
    (leadingConfiguration κ (canonicalRobin hΩ hΩb hgraph)
      (fun x y=>canonicalGreen hΩ hΩb hgraph (x,y)) ξ)).trans
    (by linarith [(hz ξ (hKU hξ)).2.2.1,hlead κ hκ ξ hξ])
  have hzi : ∀i, |(z ξ i).1|≤L+1 ∧ |(z ξ i).2|≤L+1 := by
    intro i
    have hn := (norm_le_pi_norm (z ξ) i).trans hzbound
    exact ⟨by simpa only [Real.norm_eq_abs] using (norm_fst_le (z ξ i)).trans hn,
      by simpa only [Real.norm_eq_abs] using (norm_snd_le (z ξ i)).trans hn⟩
  obtain ⟨RU,RV,hproj,hloc⟩ := hr hpp hqp ξ (z ξ) hzi (hinside ξ hξ) (hsep ξ hξ)
    (hz ξ (hKU hξ)).2.2.2.1
  refine ⟨RU,RV,hproj,?_⟩
  intro i
  obtain ⟨hzu,hzv,hbounds⟩ := he ξ hξ (z ξ) hzi i
  refine ⟨hzu,hzv,?_⟩
  intro x hx
  obtain ⟨hcu,hcv,hval,hgrad⟩ := hbounds x hx
  obtain ⟨hlu,hlv,hrb⟩ := hloc i x hx
  refine ⟨hcu,hcv,hval.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)),
    hgrad.trans (le_max_right _ _),hlu,hlv,?_⟩
  exact hrb.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by linarith))

end PlanarArxiv.Construction
