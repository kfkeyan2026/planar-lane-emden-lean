import PaperTransportMatchedResidualCurve
import PaperTransportProjectionOperatorCanonical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Metric Filter InnerProductSpace
open scoped Topology ContDiff BigOperators
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport RadialPower.Geometric PlanarPDE.NormalizedBoundary
open MatchingGreen ProjectionCell Geometric Residual LinearInverse
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Actual finite-cell and projection calculus make the literal Laplacian
residual derivative independent of the evaluation path beyond its first jet. -/
theorem actual_canonical_residual_curve_hasDerivAt {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l u d : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2 < m) (hd : 0 < d)
    {K : Set (Fin n → Plane)} (hK : IsCompact K)
    (hsub : K ⊆ admissibleConfigurations n Ω)
    (hinside : ∀ ξ∈K, ∀ j, Metric.ball (ξ j) d⊆Ω) :
    let R := canonicalRobin hΩ hb hgraph
    let G := fun x ξ => canonicalGreen hΩ hb hgraph (x,ξ)
    ∃ (U : Set (Fin n → Plane)) (P : ℝ),
      IsOpen U ∧ K⊆U ∧ closure U⊆admissibleConfigurations n Ω ∧ 0<P ∧
      ∀ p κ : ℝ, P≤p → κ∈Icc k₀ k₁ →
      ∃ (hp : 1<p) (hq : 1<κ*p) (z : (Fin n → Plane) → Fin n → ℝ×ℝ),
        ContDiffOn ℝ 1 z U ∧
        (∀ ξ∈U, ContDiffAt ℝ 1 z ξ ∧ matchingSystem p κ R G ξ (z ξ)=0 ∧
          ‖z ξ-leadingConfiguration κ R G ξ‖<1 ∧
          ∀ y : Fin n → ℝ×ℝ, ‖y-leadingConfiguration κ R G ξ‖≤1 →
            matchingSystem p κ R G ξ y=0 → y=z ξ) ∧
        ∀ ξ∈K, ∀ v : Fin n → Plane, ‖v‖≤1 →
        ∀ RU RV : ℝ → Fin n → Plane → ℝ,
        (∀ᶠt in 𝓝 (0:ℝ),ActualProjectionSpec hΩ hb hgraph p κ hp hq
          (ξ+t • v) (z (ξ+t • v)) (RU t) (RV t)) →
        (∀ j, ∀ᶠ t in 𝓝 (0:ℝ),
          ContinuousOn (RU t j) (closure Ω) ∧ ContinuousOn (RV t j) (closure Ω) ∧
          HarmonicOnNhd (RU t j) Ω ∧ HarmonicOnNhd (RV t j) Ω ∧
          EqOn (RU t j) (physicalRemainderU (matchedProfile p κ (z (ξ+t • v) j).2 hp hq)
            (z (ξ+t • v) j).1 ((ξ+t • v) j)) (frontier Ω) ∧
          EqOn (RV t j) (physicalRemainderV (matchedProfile p κ (z (ξ+t • v) j).2 hp hq)
            (z (ξ+t • v) j).1 ((ξ+t • v) j)) (frontier Ω)) →
        ∀ x∈Ω,∀W : Plane,∀X : ℝ→Plane,HasDerivAt X W 0 → X 0=x →
          HasDerivAt (fun t : ℝ=>projectedResidualU hΩ hb hgraph p κ hp hq
            (ξ+t • v) (z (ξ+t • v)) (RU t) (RV t) (X t))
            (deriv (fun t : ℝ=>projectedResidualU hΩ hb hgraph p κ hp hq
              (ξ+t • v) (z (ξ+t • v)) (RU t) (RV t) (x+t • W)) 0) 0 ∧
          HasDerivAt (fun t : ℝ=>projectedResidualV hΩ hb hgraph p κ hp hq
            (ξ+t • v) (z (ξ+t • v)) (RU t) (RV t) (X t))
            (deriv (fun t : ℝ=>projectedResidualV hΩ hb hgraph p κ hp hq
              (ξ+t • v) (z (ξ+t • v)) (RU t) (RV t) (x+t • W)) 0) 0 := by
  dsimp only
  have hR : ∀ ξ∈K, ∀ i, ContDiffAt ℝ 1 (canonicalRobin hΩ hb hgraph) (ξ i) := by
    intro ξ hξ i
    exact ((canonicalRobin_contDiffOn_one hΩ hb hgraph) (ξ i) ((hsub hξ).1 i)).contDiffAt
      (hΩ.mem_nhds ((hsub hξ).1 i))
  have hopen : IsOpen {y : Plane×Plane | y.1∈Ω ∧ y.2∈Ω ∧ y.1≠y.2} :=
    (hΩ.preimage continuous_fst).inter ((hΩ.preimage continuous_snd).inter
      (isOpen_ne_fun continuous_fst continuous_snd))
  have hG : ∀ ξ∈K, ∀ i j, i≠j → ContDiffAt ℝ 1 (canonicalGreen hΩ hb hgraph) (ξ i,ξ j) := by
    intro ξ hξ i j hij
    have hpair := And.intro ((hsub hξ).1 i) (And.intro ((hsub hξ).1 j) ((hsub hξ).2 i j hij))
    exact ((canonicalGreen_contDiffOn_one hΩ hb hgraph) (ξ i,ξ j) hpair).contDiffAt (hopen.mem_nhds hpair)
  obtain ⟨A,hA,hlead⟩ := leadingConfiguration_uniform_C1 (k₁ := k₁)
    (G := fun x ξ => canonicalGreen hΩ hb hgraph (x,ξ)) hk₀ hK hR hG
  obtain ⟨U,P₀,hU,hKU,hUc,hP₀,hbranch⟩:=actual_canonical_projection_curve_hasDerivAt
    hΩ hb hgraph hJ hk₀ hk hm hd hK hsub hinside
  obtain ⟨P₁,_hP₁,hres⟩:=uniform_matched_residual_curve_hasDerivAt hJ hk₀
  obtain ⟨P₂,_hP₂,hshift⟩:=hJ.uniform_shift hk₀ hk (show 0≤A+1 by positivity)
  refine ⟨U,max P₀ (max P₁ P₂),hU,hKU,hUc,hP₀.trans_le (le_max_left _ _),?_⟩
  intro p κ hpP hκ
  have hp₀: P₀≤p:=(le_max_left _ _).trans hpP
  have hp₁: P₁≤p:=(le_max_left _ _).trans ((le_max_right _ _).trans hpP)
  have hp₂: P₂≤p:=(le_max_right _ _).trans ((le_max_right _ _).trans hpP)
  obtain ⟨hp,hq,z,hzOn,hz,hproj⟩:=hbranch p κ hp₀ hκ
  refine ⟨hp,hq,z,hzOn,hz,?_⟩
  intro ξ hξ v hv RU RV hnear hRnear x hx W X hX hX0
  have hznorm : ‖z ξ‖≤A+1 := by
    have he : z ξ=(z ξ-leadingConfiguration κ (canonicalRobin hΩ hb hgraph)
        (fun x ξ=>canonicalGreen hΩ hb hgraph (x,ξ)) ξ)+
        leadingConfiguration κ (canonicalRobin hΩ hb hgraph)
          (fun x ξ=>canonicalGreen hΩ hb hgraph (x,ξ)) ξ:=by abel
    rw [he]
    exact (norm_add_le _ _).trans (by linarith [(hz ξ (hKU hξ)).2.2.1,(hlead κ hκ ξ hξ).1])
  have hs : ∀j,physicalMatchingS p κ z j ξ∈Icc l u := by
    intro j
    exact hshift p κ (z ξ j).2 hp₂ hκ
      ((norm_snd_le _).trans ((norm_le_pi_norm (z ξ) j).trans hznorm))
  exact hres p hp₁ κ hκ hp hq n Ω hΩ hb hgraph z ξ v
    ((hz ξ (hKU hξ)).1.differentiableAt (by norm_num)) hs RU RV hnear x hx W
    (hproj ξ hξ v hv RU RV hRnear x hx W) X hX hX0

end PlanarArxiv.Construction
