import TransportCutoffCellDerivative
import PaperTransportActualMatching
import TransportCutoffVelocityBound
import ProjectionParameterShift

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Metric
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport RadialPower.Geometric PlanarPDE.NormalizedBoundary
open MatchingGreen ProjectionCell Geometric ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The original cutoff transport differentiates every actual finite cell on
the whole physical domain. Its normalized profile velocities are uniformly
bounded, and the physical derivatives are uniformly O(1/p), with the same
canonical matching branch and common parameter threshold. -/
theorem actual_canonical_cutoff_transport_bound {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {k₀ k₁ : ℝ} (hk₀ : 0<k₀) (hk : k₀≤k₁)
    {K : Set (Fin n → Plane)} (hK : IsCompact K)
    (hsub : K⊆admissibleConfigurations n Ω) {ρ : ℝ} (hρ : 0<ρ)
    (hsep : ∀ ξ ∈ K, ∀ i j, i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    {ζ : ℝ → ℝ} (hζabs : ∀ r≥0, |ζ r|≤1)
    (hζone : ∀ r, 0≤r → r≤13*ρ/4 → ζ r=1)
    (hζcut : ∀ r, 7*ρ/2≤r → ζ r=0) :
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
      ∀ ξ∈K, ∀ j : Fin n,
        ‖fderiv ℝ (physicalMatchingL p κ z j) ξ‖+p^2*‖fderiv ℝ (physicalMatchingS p κ z j) ξ‖≤C ∧
        ∀ v : Fin n → Plane, ‖v‖≤1 → ∀ x∈Ω,
          let W := configurationTransportVelocity ζ ξ v x
          let prof := fun t : ℝ => matchedNormalizedPair p κ hp hq (ξ+t • v) (z (ξ+t • v)) j (x+t • W)
          let cu := fun t : ℝ => matchedCellU p κ hp hq (ξ+t • v) (z (ξ+t • v)) j (x+t • W)
          let cv := fun t : ℝ => matchedCellV p κ hp hq (ξ+t • v) (z (ξ+t • v)) j (x+t • W)
          HasDerivAt prof (deriv prof 0) 0 ∧ |(deriv prof 0).1|+|(deriv prof 0).2|≤C ∧
          HasDerivAt cu (deriv cu 0) 0 ∧ HasDerivAt cv (deriv cv 0) 0 ∧
          |deriv cu 0|+|deriv cv 0|≤C/p := by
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
  obtain ⟨m,l,u,hm,hJ⟩ := matching_parameter_interval_exists hk₀ hk
  obtain ⟨R₀,_hR₀,hRbound⟩ := hb.exists_pos_norm_le
  obtain ⟨P₁,C,hP₁,hC,hbound⟩ := uniform_matched_advected_transport
    (R := 2*R₀) (B := (n:ℝ)) (ρ := 3*ρ) hJ hk₀ hk hm
    (show 0≤A+1 by positivity) hM.le (by positivity) (by positivity)
  obtain ⟨P₂,_hP₂,hshift⟩ := hJ.uniform_shift hk₀ hk (show 0≤A+1 by positivity)
  refine ⟨U,max P₀ (max P₁ P₂),C+M,hU,hKU,hUc,
    hP₀.trans_le (le_max_left _ _),by positivity,?_⟩
  intro p κ hpP hκ
  have hp₀ := (le_max_left P₀ (max P₁ P₂)).trans hpP
  have hp₁ := (le_max_left P₁ P₂).trans ((le_max_right P₀ (max P₁ P₂)).trans hpP)
  have hp₂ := (le_max_right P₁ P₂).trans ((le_max_right P₀ (max P₁ P₂)).trans hpP)
  obtain ⟨hp,hq,z,hzOn,hz,hvel⟩ := hbranch p κ hp₀ hκ
  refine ⟨hp,hq,z,hzOn,hz,?_⟩
  intro ξ hξ j
  refine ⟨(hvel ξ hξ j).trans (le_add_of_nonneg_left hC.le),?_⟩
  intro v hv x hx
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
  have hxR : ‖x-ξ j‖≤2*R₀ := (norm_sub_le _ _).trans
    (by linarith [hRbound x hx,hRbound (ξ j) ((hsub hξ).1 j)])
  obtain ⟨hdp,hpb,hdu,hdv,hcb⟩ := hbound p hp₁ κ hκ hp hq n z ξ
    ((hz ξ (hKU hξ)).1.differentiableAt (by norm_num)) j hell hs (hvel ξ hξ j) v hv x
    (configurationTransportVelocity ζ ξ v x) hxR (configurationTransportVelocity_norm_le hζabs ξ v hv x)
    (fun hx' => configurationTransportVelocity_on_core hρ (hsep ξ hξ) hζone hζcut v j hx')
  exact ⟨hdp,hpb.trans (le_add_of_nonneg_right hM.le),hdu,hdv,
    hcb.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right hM.le) (zero_lt_one.trans hp).le)⟩

end PlanarArxiv.Construction
