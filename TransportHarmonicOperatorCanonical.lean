import TransportHarmonicOperatorMatched
import TransportActualMatching
import ProjectionParameterShift

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Metric Filter InnerProductSpace
open scoped ContDiff Topology
namespace RadialPower.Matching
open MatchingGreen ProjectionCell Geometric ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- One canonical matching branch supplies the same moving harmonic remainders with
the original exponentially small bound, uniformly before every parameter. -/
theorem actual_canonical_harmonic_operator_C1 {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    {k₀ k₁ m l u d : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2 < m) (hd : 0 < d)
    {K : Set (Fin n → Plane)} (hK : IsCompact K)
    (hsub : K ⊆ admissibleConfigurations n Ω)
    (hinside : ∀ ξ∈K, ∀ j, Metric.ball (ξ j) d⊆Ω) :
    let R := canonicalRobin hΩ hb hgraph
    let G := fun x ξ => canonicalGreen hΩ hb hgraph (x,ξ)
    ∃ (U : Set (Fin n → Plane)) (P C : ℝ),
      IsOpen U ∧ K⊆U ∧ closure U⊆admissibleConfigurations n Ω ∧ 0<P ∧ 0<C ∧
      ∀ p κ : ℝ, P≤p → κ∈Icc k₀ k₁ →
      ∃ (hp : 1<p) (hq : 1<κ*p) (z : (Fin n → Plane) → Fin n → ℝ×ℝ),
        ContDiffOn ℝ 1 z U ∧
        (∀ ξ∈U, ContDiffAt ℝ 1 z ξ ∧ matchingSystem p κ R G ξ (z ξ)=0 ∧
          ‖z ξ-leadingConfiguration κ R G ξ‖<1 ∧
          ∀ y : Fin n → ℝ×ℝ, ‖y-leadingConfiguration κ R G ξ‖≤1 →
            matchingSystem p κ R G ξ y=0 → y=z ξ) ∧
        ∀ ξ∈K, ∀ j : Fin n, ∀ v : Fin n → Plane, ‖v‖≤1 →
        ∀ RU RV : ℝ → Plane → ℝ,
        (∀ᶠ t in 𝓝 (0:ℝ),
          ContinuousOn (RU t) (closure Ω) ∧ ContinuousOn (RV t) (closure Ω) ∧
          HarmonicOnNhd (RU t) Ω ∧ HarmonicOnNhd (RV t) Ω ∧
          EqOn (RU t) (physicalRemainderU (matchedProfile p κ (z (ξ+t • v) j).2 hp hq)
            (z (ξ+t • v) j).1 ((ξ+t • v) j)) (frontier Ω) ∧
          EqOn (RV t) (physicalRemainderV (matchedProfile p κ (z (ξ+t • v) j).2 hp hq)
            (z (ξ+t • v) j).1 ((ξ+t • v) j)) (frontier Ω)) →
        ∃ DU DV : Plane → ℝ, ContDiffOn ℝ 1 DU (closure Ω) ∧
          ContDiffOn ℝ 1 DV (closure Ω) ∧ (∀ x∈closure Ω,
          HasDerivAt (fun t => RU t x) (DU x) 0 ∧
          HasDerivAt (fun t => RV t x) (DV x) 0 ∧
          HasDerivAt (fun t => fderivWithin ℝ (RU t) (closure Ω) x)
            (fderivWithin ℝ DU (closure Ω) x) 0 ∧
          HasDerivAt (fun t => fderivWithin ℝ (RV t) (closure Ω) x)
            (fderivWithin ℝ DV (closure Ω) x) 0 ∧
          (|DU x|+‖fderivWithin ℝ DU (closure Ω) x‖+
            |DV x|+‖fderivWithin ℝ DV (closure Ω) x‖ ≤
            C*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p) ∧
          (|RU 0 x|+‖fderivWithin ℝ (RU 0) (closure Ω) x‖+
            |RV 0 x|+‖fderivWithin ℝ (RV 0) (closure Ω) x‖ ≤
            C*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p)) ∧
          ∀ (X : ℝ→Plane) (w : Plane), HasDerivAt X w 0 → X 0∈Ω →
            HasDerivAt (fun t => RU t (X t))
              (deriv (fun t => RU t (X 0)) 0+fderiv ℝ (RU 0) (X 0) w) 0 ∧
            HasDerivAt (fun t => RV t (X t))
              (deriv (fun t => RV t (X 0)) 0+fderiv ℝ (RV 0) (X 0) w) 0 := by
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
  obtain ⟨U,P₀,M,hU,hKU,hUc,hP₀,hM,hbranch⟩ := actual_differentiated_matching hΩ hb hgraph hk₀ hk hK hsub
  obtain ⟨P₁,C,hP₁,hC,htail⟩ := uniform_matched_harmonic_operator_C1
    hΩ hb hgraph hJ hk₀ hk hm (show 0≤A+1 by positivity) hM.le hd
  obtain ⟨P₂,_hP₂,hshift⟩ := hJ.uniform_shift hk₀ hk (show 0≤A+1 by positivity)
  refine ⟨U,max P₀ (max P₁ P₂),C,hU,hKU,hUc,
    hP₀.trans_le (le_max_left _ _),hC,?_⟩
  intro p κ hpP hκ
  have hp₀ := (le_max_left P₀ (max P₁ P₂)).trans hpP
  have hp₁ := (le_max_left P₁ P₂).trans ((le_max_right P₀ (max P₁ P₂)).trans hpP)
  have hp₂ := (le_max_right P₁ P₂).trans ((le_max_right P₀ (max P₁ P₂)).trans hpP)
  obtain ⟨hp,hq,z,hzOn,hz,hvel⟩ := hbranch p κ hp₀ hκ
  refine ⟨hp,hq,z,hzOn,hz,?_⟩
  intro ξ hξ j v hv RU RV hRnear
  have hznorm : ‖z ξ‖≤A+1 := by
    have he : z ξ=(z ξ-leadingConfiguration κ (canonicalRobin hΩ hb hgraph)
        (fun x ξ => canonicalGreen hΩ hb hgraph (x,ξ)) ξ)+
        leadingConfiguration κ (canonicalRobin hΩ hb hgraph)
        (fun x ξ => canonicalGreen hΩ hb hgraph (x,ξ)) ξ := by abel
    rw [he]
    exact (norm_add_le _ _).trans (by linarith [(hz ξ (hKU hξ)).2.2.1,(hlead κ hκ ξ hξ).1])
  have hell : |(z ξ j).1|≤A+1 := (norm_fst_le _).trans ((norm_le_pi_norm (z ξ) j).trans hznorm)
  have ht : |(z ξ j).2|≤A+1 := (norm_snd_le _).trans ((norm_le_pi_norm (z ξ) j).trans hznorm)
  have hs : physicalMatchingS p κ z j ξ∈Icc l u := hshift p κ (z ξ j).2 hp₂ hκ ht
  exact htail p κ hp₁ hκ hp hq n z ξ ((hz ξ (hKU hξ)).1.differentiableAt (by norm_num))
    j hell hs (hvel ξ hξ j) v hv (hinside ξ hξ j) RU RV hRnear

end RadialPower.Matching
