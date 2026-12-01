import ReducedCanonicalMatchingJetBounds
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperTransportActualMatching
import ProjectionParameterShift

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.Matching
namespace PlanarArxiv.Construction
open MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Any actual branch in the canonical matching tube has uniform value,
derivative and physical L/s bounds. Equality on a true neighborhood is
obtained from matching uniqueness before differentiating. -/
theorem uniform_actual_matching_jet_bounds {n:ℕ} {Ω:Set Plane}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l u:ℝ} (hJ:ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀:0<k₀) (hk:k₀≤k₁) {K:Set (Fin n→Plane)} (hK:IsCompact K)
    (hsub:K⊆admissibleConfigurations n Ω) :
    ∃P E M V:ℝ,1<P ∧ 0<E ∧ 0<M ∧ 0<V ∧ ∀p κ:ℝ,P≤p → κ∈Icc k₀ k₁ →
      ∀z:(Fin n→Plane)→Fin n→ℝ×ℝ,∀ξ∈K,
      (∀ᶠβ in 𝓝 ξ,
        ‖z β-leadingConfiguration κ (canonicalRobin hΩ hb hgraph)
          (fun x q=>canonicalGreen hΩ hb hgraph (x,q)) β‖≤1 ∧
        matchingSystem p κ (canonicalRobin hΩ hb hgraph)
          (fun x q=>canonicalGreen hΩ hb hgraph (x,q)) β (z β)=0) →
      ‖z ξ‖≤E ∧ ‖fderiv ℝ z ξ‖≤M ∧ ∀j:Fin n,
        physicalMatchingS p κ z j ξ∈Icc l u ∧
        ‖fderiv ℝ (physicalMatchingL p κ z j) ξ‖+
          p^2*‖fderiv ℝ (physicalMatchingS p κ z j) ξ‖≤V := by
  have hR:∀ξ∈K,∀i,ContDiffAt ℝ 1 (canonicalRobin hΩ hb hgraph) (ξ i):=by
    intro ξ hξ i
    exact ((canonicalRobin_contDiffOn_one hΩ hb hgraph) (ξ i) ((hsub hξ).1 i)).contDiffAt
      (hΩ.mem_nhds ((hsub hξ).1 i))
  have hopen:IsOpen {y:Plane×Plane|y.1∈Ω ∧ y.2∈Ω ∧ y.1≠y.2}:=
    (hΩ.preimage continuous_fst).inter ((hΩ.preimage continuous_snd).inter
      (isOpen_ne_fun continuous_fst continuous_snd))
  have hG:∀ξ∈K,∀i j,i≠j → ContDiffAt ℝ 1 (canonicalGreen hΩ hb hgraph) (ξ i,ξ j):=by
    intro ξ hξ i j hij
    exact ((canonicalGreen_contDiffOn_one hΩ hb hgraph) (ξ i,ξ j)
      ⟨(hsub hξ).1 i,(hsub hξ).1 j,(hsub hξ).2 i j hij⟩).contDiffAt
        (hopen.mem_nhds ⟨(hsub hξ).1 i,(hsub hξ).1 j,(hsub hξ).2 i j hij⟩)
  obtain ⟨A,hA,hlead⟩:=leadingConfiguration_uniform_C1 (k₁:=k₁)
    (G:=fun x q=>canonicalGreen hΩ hb hgraph (x,q)) hk₀ hK hR hG
  obtain ⟨U,P₀,B,hU,hKU,_hUc,_hP₀,hB,hbranch⟩:=actual_full_matching hΩ hb hgraph hk₀ hk hK hsub
  obtain ⟨P₁,_hP₁,hshift⟩:=hJ.uniform_shift hk₀ hk (show 0≤A+1 by positivity)
  refine ⟨max 2 (max P₀ P₁),A+1,A+B,A+2*B,
    lt_of_lt_of_le (by norm_num) (le_max_left _ _),by positivity,by positivity,by positivity,?_⟩
  intro p κ hpP hκ z ξ hξ hnear
  have hp₀:P₀≤p:=(le_max_left P₀ P₁).trans ((le_max_right 2 _).trans hpP)
  have hp₁:P₁≤p:=(le_max_right P₀ P₁).trans ((le_max_right 2 _).trans hpP)
  obtain ⟨hp,_hq,Z,_hZOn,hZ⟩:=hbranch p κ hp₀ hκ
  have he:z=ᶠ[𝓝 ξ] Z:=by
    filter_upwards [hnear,hU.mem_nhds (hKU hξ)] with β hβ hβU
    exact (hZ β hβU).2.2.2.2.2 (z β) hβ.1 hβ.2
  have he0:z ξ=Z ξ:=he.self_of_nhds
  have heD:fderiv ℝ z ξ=fderiv ℝ Z ξ:=he.fderiv_eq (𝕜:=ℝ)
  obtain ⟨hZc,_hZval,hZtube,_hZeq,hZder,_hZu⟩:=hZ ξ (hKU hξ)
  let L:=leadingConfiguration (n:=n) κ (canonicalRobin hΩ hb hgraph)
    (fun x q=>canonicalGreen hΩ hb hgraph (x,q))
  have hLc:ContDiffAt ℝ 1 L ξ:=leadingConfiguration_contDiffAt
    (G:=fun x q=>canonicalGreen hΩ hb hgraph (x,q)) κ (hR ξ hξ) (hG ξ hξ)
  have hznorm:‖z ξ‖≤A+1:=by
    rw [he0]
    have he':Z ξ=(Z ξ-L ξ)+L ξ:=by abel
    rw [he']
    exact (norm_add_le _ _).trans (by linarith [(hlead κ hκ ξ hξ).1])
  have hzD:‖fderiv ℝ z ξ‖≤A+B:=by
    rw [heD]
    have he':fderiv ℝ Z ξ=fderiv ℝ (Z-L) ξ+fderiv ℝ L ξ:=by
      rw [fderiv_sub (hZc.differentiableAt (by norm_num)) (hLc.differentiableAt (by norm_num))]
      abel
    rw [he']
    have hzder':‖fderiv ℝ (Z-L) ξ‖≤B/p:=hZder
    have hLbound:‖fderiv ℝ L ξ‖≤A:=(hlead κ hκ ξ hξ).2
    exact (norm_add_le _ _).trans (by linarith [hLbound,hzder',div_le_self hB.le hp.le])
  refine ⟨hznorm,hzD,?_⟩
  intro j
  have hs:physicalMatchingS p κ z j ξ∈Icc l u:=hshift p κ (z ξ j).2 hp₁ hκ
    ((norm_snd_le _).trans ((norm_le_pi_norm (z ξ) j).trans hznorm))
  have hzDiff:ContDiffAt ℝ 1 z ξ:=hZc.congr_of_eventuallyEq he
  have hdiff:(fun β=>z β-L β)=ᶠ[𝓝 ξ] (fun β=>Z β-L β):=he.sub (Filter.EventuallyEq.rfl)
  have hzder:‖fderiv ℝ (fun β=>z β-L β) ξ‖≤B/p:=by
    rw [hdiff.fderiv_eq (𝕜:=ℝ)]
    exact hZder
  exact ⟨hs,physical_matching_derivative_bound hp.le hzDiff hLc (hlead κ hκ ξ hξ).2 hzder j⟩

end PlanarArxiv.Construction
