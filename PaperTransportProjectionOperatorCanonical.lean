import PaperTransportProjectionOperatorMatched
import PaperTransportActualMatching
import ProjectionParameterShift

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Metric Filter InnerProductSpace
open scoped ContDiff Topology
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport RadialPower.Geometric PlanarPDE.NormalizedBoundary
open MatchingGreen ProjectionCell Geometric ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The literal projected sum has unchanged first derivative when a straight
spatial path is replaced by any curve with the same initial velocity.
All actual finite profiles and harmonic remainders are handled internally. -/
theorem actual_canonical_projection_curve_hasDerivAt {n : ℕ} {Ω : Set Plane}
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
        (∀ j, ∀ᶠ t in 𝓝 (0:ℝ),
          ContinuousOn (RU t j) (closure Ω) ∧ ContinuousOn (RV t j) (closure Ω) ∧
          HarmonicOnNhd (RU t j) Ω ∧ HarmonicOnNhd (RV t j) Ω ∧
          EqOn (RU t j) (physicalRemainderU (matchedProfile p κ (z (ξ+t • v) j).2 hp hq)
            (z (ξ+t • v) j).1 ((ξ+t • v) j)) (frontier Ω) ∧
          EqOn (RV t j) (physicalRemainderV (matchedProfile p κ (z (ξ+t • v) j).2 hp hq)
            (z (ξ+t • v) j).1 ((ξ+t • v) j)) (frontier Ω)) →
        ∀ x∈Ω, ∀ W : Plane, ∀ X : ℝ→Plane, HasDerivAt X W 0 → X 0=x →
          HasDerivAt (fun t : ℝ => ∑j,matchedProjectionU hΩ hb hgraph p κ hp hq
              (ξ+t • v) (z (ξ+t • v)) (RU t) j (X t))
            (deriv (fun t : ℝ => ∑j,matchedProjectionU hΩ hb hgraph p κ hp hq
              (ξ+t • v) (z (ξ+t • v)) (RU t) j (x+t • W)) 0) 0 ∧
          HasDerivAt (fun t : ℝ => ∑j,matchedProjectionV hΩ hb hgraph p κ hp hq
              (ξ+t • v) (z (ξ+t • v)) (RV t) j (X t))
            (deriv (fun t : ℝ => ∑j,matchedProjectionV hΩ hb hgraph p κ hp hq
              (ξ+t • v) (z (ξ+t • v)) (RV t) j (x+t • W)) 0) 0 := by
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
  obtain ⟨P₁,_hP₁,htail⟩ := uniform_matched_projection_curve_hasDerivAt
    hΩ hb hgraph hJ hk₀ hk hm (show 0≤A+1 by positivity) hM.le hd
  obtain ⟨P₂,_hP₂,hshift⟩ := hJ.uniform_shift hk₀ hk (show 0≤A+1 by positivity)
  refine ⟨U,max P₀ (max P₁ P₂),hU,hKU,hUc,
    hP₀.trans_le (le_max_left _ _),?_⟩
  intro p κ hpP hκ
  have hp₀ := (le_max_left P₀ (max P₁ P₂)).trans hpP
  have hp₁ := (le_max_left P₁ P₂).trans ((le_max_right P₀ (max P₁ P₂)).trans hpP)
  have hp₂ := (le_max_right P₁ P₂).trans ((le_max_right P₀ (max P₁ P₂)).trans hpP)
  obtain ⟨hp,hq,z,hzOn,hz,hvel⟩ := hbranch p κ hp₀ hκ
  refine ⟨hp,hq,z,hzOn,hz,?_⟩
  intro ξ hξ v hv RU RV hRnear x hx W X hX hX0
  have hznorm : ‖z ξ‖≤A+1 := by
    have he : z ξ=(z ξ-leadingConfiguration κ (canonicalRobin hΩ hb hgraph)
        (fun x ξ => canonicalGreen hΩ hb hgraph (x,ξ)) ξ)+
        leadingConfiguration κ (canonicalRobin hΩ hb hgraph)
        (fun x ξ => canonicalGreen hΩ hb hgraph (x,ξ)) ξ := by abel
    rw [he]
    exact (norm_add_le _ _).trans (by linarith [(hz ξ (hKU hξ)).2.2.1,(hlead κ hκ ξ hξ).1])
  have hper (j : Fin n) (Z : ℝ→Plane) (hZ : HasDerivAt Z W 0) (hZ0 : Z 0=x) := by
    have hell : |(z ξ j).1|≤A+1 := (norm_fst_le _).trans ((norm_le_pi_norm (z ξ) j).trans hznorm)
    have ht : |(z ξ j).2|≤A+1 := (norm_snd_le _).trans ((norm_le_pi_norm (z ξ) j).trans hznorm)
    have hs : physicalMatchingS p κ z j ξ∈Icc l u := hshift p κ (z ξ j).2 hp₂ hκ ht
    exact htail p κ hp₁ hκ hp hq n z ξ ((hz ξ (hKU hξ)).1.differentiableAt (by norm_num))
      j hell ht hs (hvel ξ hξ j) v hv (hinside ξ hξ j) RU RV (hRnear j) x hx W Z hZ hZ0
  let Y := fun t : ℝ=>x+t • W
  have hY : HasDerivAt Y W 0 := by
    simpa only [Y,one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const W).const_add x
  have hY0 : Y 0=x := by simp [Y]
  have hUX := HasDerivAt.sum (fun j (_ : j∈Finset.univ) => (hper j X hX hX0).1)
  have hVX := HasDerivAt.sum (fun j (_ : j∈Finset.univ) => (hper j X hX hX0).2)
  have hUY := HasDerivAt.sum (fun j (_ : j∈Finset.univ) => (hper j Y hY hY0).1)
  have hVY := HasDerivAt.sum (fun j (_ : j∈Finset.univ) => (hper j Y hY hY0).2)
  have hsum (f : Fin n→ℝ→ℝ) : (∑j,f j)=(fun t=>∑j,f j t) := by
    funext t
    exact Finset.sum_apply t Finset.univ f
  constructor
  · simpa only [hsum,Y] using hUX.congr_deriv hUY.deriv.symm
  · simpa only [hsum,Y] using hVX.congr_deriv hVY.deriv.symm

end PlanarArxiv.Construction
