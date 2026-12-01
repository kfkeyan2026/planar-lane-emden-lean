import MatchingJointBranchContinuity
import PaperProjectedCoefficientContinuity
import PaperGeometricComplete

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open Set Filter
open scoped Topology BoundedContinuousFunction
namespace PlanarArxiv.Construction
open RadialPower RadialPower.ProjectedLinear
open Matching MatchingGreen Geometric Residual LinearInverse ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Any choices of the genuine matching root in the original unit tube
form the same jointly continuous family. In particular independent choices
made for separate kappas cannot introduce a discontinuous branch. -/
theorem canonical_matching_family_joint_continuous {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0<k₀) (hk : k₀≤k₁) {K : Set (Fin n→Plane)}
    (hK : IsCompact K) (hsub : K⊆admissibleConfigurations n Ω) :
    ∃ P : ℝ, 0<P ∧ ∀p : ℝ,P≤p →
      ∀ z:Icc k₀ k₁ × K → Fin n→ℝ×ℝ,
      (∀t,matchingSystem p t.1 (canonicalRobin hΩ hb hgraph)
        (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) t.2 (z t)=0) →
      (∀t,‖z t-leadingConfiguration t.1 (canonicalRobin hΩ hb hgraph)
        (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) t.2‖≤1) → Continuous z := by
  let R:=canonicalRobin hΩ hb hgraph
  let G:=fun x y=>canonicalGreen hΩ hb hgraph (x,y)
  have hR : ∀ξ∈K,∀i,ContDiffAt ℝ 1 R (ξ i) := by
    intro ξ hξ i
    have hi := (hsub hξ).1 i
    exact ((canonicalRobin_contDiffOn_one hΩ hb hgraph) (ξ i) hi).contDiffAt (hΩ.mem_nhds hi)
  have hD : IsOpen {y:Plane×Plane | y.1∈Ω ∧ y.2∈Ω ∧ y.1≠y.2} :=
    (hΩ.preimage continuous_fst).inter ((hΩ.preimage continuous_snd).inter
      (isOpen_ne_fun continuous_fst continuous_snd))
  have hG : ∀ξ∈K,∀i j,i≠j → ContDiffAt ℝ 1 (fun y:Plane×Plane=>G y.1 y.2) (ξ i,ξ j) := by
    intro ξ hξ i j hij
    have hz : (ξ i,ξ j)∈{y:Plane×Plane | y.1∈Ω ∧ y.2∈Ω ∧ y.1≠y.2} :=
      ⟨(hsub hξ).1 i,(hsub hξ).1 j,(hsub hξ).2 i j hij⟩
    exact ((canonicalGreen_contDiffOn_one hΩ hb hgraph) (ξ i,ξ j) hz).contDiffAt (hD.mem_nhds hz)
  obtain ⟨P₁,hP₁,hcont⟩ := hJ.uniform_matching_root_continuity hk₀ hk hK hR hG
  obtain ⟨U,P₀,C,hU,hKU,hUa,hP₀,hC,hbranch⟩ := actual_full_matching hΩ hb hgraph hk₀ hk hK hsub
  refine ⟨max P₀ P₁,hP₀.trans_le (le_max_left _ _),?_⟩
  intro p hp z hz htube
  apply hcont p ((le_max_right _ _).trans hp) z hz htube
  intro t y hy heq
  obtain ⟨a,ha,hap⟩ := (hbranch p t.1 ((le_max_left _ _).trans hp) t.1.property).2.2
  have hu := (hap t.2 (hKU t.2.property)).2.2.2.2.2
  exact (hu y hy heq).trans (hu (z t) (htube t) (hz t)).symm

/-- Actual manuscript A/B on the same matching/projection branch depend
continuously on both configuration and kappa in the closed-domain sup norm.
No continuity of z, A/B or the selected harmonic remainders is assumed. -/
theorem actual_same_branch_coefficients_continuous {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0<k₀) (hk : k₀≤k₁) {K : Set (Fin n→Plane)}
    (hK : IsCompact K) (hsub : K⊆admissibleConfigurations n Ω) :
    ∃ P : ℝ, 0<P ∧ ∀p : ℝ,P≤p →
      ∀ (hp : 1<p) (hq : ∀κ:Icc k₀ k₁,1<(κ:ℝ)*p)
      (z:Icc k₀ k₁ × K → Fin n→ℝ×ℝ),
      (∀t,matchingSystem p t.1 (canonicalRobin hΩ hb hgraph)
        (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) t.2 (z t)=0) →
      (∀t,‖z t-leadingConfiguration t.1 (canonicalRobin hΩ hb hgraph)
        (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) t.2‖≤1) →
      ∀ RU RV:Icc k₀ k₁ × K → Fin n→Plane→ℝ,
      (∀t,ActualProjectionSpec hΩ hb hgraph p t.1 hp (hq t.1) t.2 (z t) (RU t) (RV t)) →
      ∃ A B:(Icc k₀ k₁ × K)→closure Ω →ᵇ ℝ, Continuous A ∧ Continuous B ∧
        ∀ t (x:closure Ω),
          A t x=projectedPotentialU hΩ hb hgraph p t.1 hp (hq t.1) t.2 (z t) (RV t) x ∧
          B t x=projectedPotentialV hΩ hb hgraph p t.1 hp (hq t.1) t.2 (z t) (RU t) x := by
  obtain ⟨L,hL,hlead⟩ := canonical_leading_configuration_bound (k₁:=k₁) hΩ hb hgraph hk₀ hK hsub
  obtain ⟨P₀,hP₀,hzcont⟩ := canonical_matching_family_joint_continuous hΩ hb hgraph hJ hk₀ hk hK hsub
  obtain ⟨P₁,hP₁,hcoef⟩ := uniform_projected_coefficients_continuous hΩ hb hgraph hJ hk₀ hk
    (show 0≤L+1 by linarith)
  refine ⟨max P₀ P₁,hP₀.trans_le (le_max_left _ _),?_⟩
  intro p hpP hp hq z hz htube RU RV hspec
  have hzc := hzcont p ((le_max_left _ _).trans hpP) z hz htube
  have hzbound (t:Icc k₀ k₁ × K) (j:Fin n) : |(z t j).2|≤L+1 := by
    have hl := hlead t.1 t.1.property t.2 t.2.property
    have hn := norm_le_norm_sub_add (z t) (leadingConfiguration t.1 (canonicalRobin hΩ hb hgraph)
      (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) t.2)
    have hzN : ‖z t‖≤L+1 := by linarith [htube t]
    simpa only [Real.norm_eq_abs] using
      (norm_snd_le (z t j)).trans ((norm_le_pi_norm (z t) j).trans hzN)
  exact hcoef (Icc k₀ k₁ × K) n (fun _=>p) (fun t=>t.1) (fun t=>t.2) z
    continuous_const (continuous_subtype_val.comp continuous_fst)
    (continuous_subtype_val.comp continuous_snd) hzc
    (fun _=>(le_max_right _ _).trans hpP) (fun t=>t.1.property) hzbound
    (fun _=>hp) (fun t=>hq t.1) RU RV hspec

end PlanarArxiv.Construction
