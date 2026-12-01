import PaperTransportActualExteriorLeading
import TransportCutoffVelocityBound
import PaperTransportActualMatching

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open scoped NNReal
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open Set Metric
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport RadialPower.Geometric PlanarPDE.NormalizedBoundary
open Geometric MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The true projected Green leading sums have exterior transport derivatives
O(1/p) on the same actual canonical matching branch, under the original
configuration cutoff velocity. All coefficient and Green bounds are derived. -/
theorem actual_canonical_exterior_leading_transport_bound {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ : ℝ} (hk₀ : 0<k₀) (hk : k₀≤k₁)
    {K : Set (Fin n → Plane)} (hK : IsCompact K)
    (hsub : K⊆admissibleConfigurations n Ω) {ρ : ℝ} (hρ : 0<ρ)
    {ζ : ℝ → ℝ} (hζabs : ∀ r≥0, |ζ r|≤1) :
    let R := canonicalRobin hΩ hb hgraph
    let G := fun x ξ => canonicalGreen hΩ hb hgraph (x,ξ)
    ∃ (U : Set (Fin n → Plane)) (P C : ℝ),
      IsOpen U ∧ K⊆U ∧ closure U⊆admissibleConfigurations n Ω ∧ 0<P ∧ 0<C ∧
      ∀ p κ : ℝ, P≤p → κ∈Icc k₀ k₁ →
      ∃ (_hp : 1<p) (_hq : 1<κ*p) (z : (Fin n → Plane) → Fin n → ℝ×ℝ),
        ContDiffOn ℝ 1 z U ∧
        (∀ ξ ∈ U, ContDiffAt ℝ 1 z ξ ∧ matchingSystem p κ R G ξ (z ξ)=0 ∧
          ‖z ξ-leadingConfiguration κ R G ξ‖<1 ∧
          ∀ y : Fin n → ℝ×ℝ, ‖y-leadingConfiguration κ R G ξ‖≤1 →
            matchingSystem p κ R G ξ y=0 → y=z ξ) ∧
        ∀ ξ ∈ K, ∀ v : Fin n → Plane, ‖v‖≤1 → ∀ x∈Ω, (∀ j,ρ≤‖x-ξ j‖) →
          let W := configurationTransportVelocity ζ ξ v x
          let fu := fun t : ℝ => actualLeadingGreenU hΩ hb hgraph p κ (ξ+t • v) (z (ξ+t • v)) (x+t • W)
          let fv := fun t : ℝ => actualLeadingGreenV hΩ hb hgraph p κ (ξ+t • v) (z (ξ+t • v)) (x+t • W)
          HasDerivAt fu (deriv fu 0) 0 ∧ HasDerivAt fv (deriv fv 0) 0 ∧
          |fu 0|+|fv 0|≤C/p ∧ |deriv fu 0|+|deriv fv 0|≤C/p := by
  dsimp only
  have hR : ∀ ξ ∈ K, ∀ i, ContDiffAt ℝ 1 (canonicalRobin hΩ hb hgraph) (ξ i) := by
    intro ξ hξ i
    exact ((canonicalRobin_contDiffOn_one hΩ hb hgraph) (ξ i) ((hsub hξ).1 i)).contDiffAt
      (hΩ.mem_nhds ((hsub hξ).1 i))
  have hopen : IsOpen {y : Plane×Plane | y.1∈Ω ∧ y.2∈Ω ∧ y.1≠y.2} :=
    (hΩ.preimage continuous_fst).inter ((hΩ.preimage continuous_snd).inter
      (isOpen_ne_fun continuous_fst continuous_snd))
  have hG : ∀ ξ ∈ K, ∀ i j, i≠j →
      ContDiffAt ℝ 1 (canonicalGreen hΩ hb hgraph) (ξ i,ξ j) := by
    intro ξ hξ i j hij
    have hpair := And.intro ((hsub hξ).1 i) (And.intro ((hsub hξ).1 j) ((hsub hξ).2 i j hij))
    exact ((canonicalGreen_contDiffOn_one hΩ hb hgraph) (ξ i,ξ j) hpair).contDiffAt
      (hopen.mem_nhds hpair)
  obtain ⟨A,hA,hlead⟩ := leadingConfiguration_uniform_C1 (k₁ := k₁)
    (G := fun x ξ => canonicalGreen hΩ hb hgraph (x,ξ)) hk₀ hK hR hG
  obtain ⟨U,P₀,B,hU,hKU,hUc,hP₀,hB,hbranch⟩ := actual_full_matching hΩ hb hgraph hk₀ hk hK hsub
  obtain ⟨m,l,u,_hm,hJ⟩ := matching_parameter_interval_exists hk₀ hk
  obtain ⟨P₁,C,hP₁,hC,hbound⟩ := uniform_actual_exterior_leading_curves (B := (n:ℝ)) hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk
    (show 0≤A+1 by positivity) (show 0≤A+B by positivity) hK (fun ξ hξ j => (hsub hξ).1 j) hρ (by positivity)
  refine ⟨U,max P₀ P₁,2*C,hU,hKU,hUc,hP₀.trans_le (le_max_left _ _),by positivity,?_⟩
  intro p κ hpP hκ
  have hp₀ := (le_max_left P₀ P₁).trans hpP
  have hp₁ := (le_max_right P₀ P₁).trans hpP
  obtain ⟨hp,hq,z,hzOn,hz⟩ := hbranch p κ hp₀ hκ
  refine ⟨hp,hq,z,hzOn,?_,?_⟩
  · intro ξ hξ
    obtain ⟨hc,_hv,hr,he,_hd,hu⟩ := hz ξ hξ
    exact ⟨hc,he,hr,hu⟩
  · intro ξ hξ v hv x hx hfar
    obtain ⟨hzc,_hzval,hztube,_hzeq,hzder,_hzunique⟩ := hz ξ (hKU hξ)
    let L := leadingConfiguration (n := n) κ (canonicalRobin hΩ hb hgraph)
      (fun x ξ => canonicalGreen hΩ hb hgraph (x,ξ))
    have hLc : ContDiffAt ℝ 1 L ξ := leadingConfiguration_contDiffAt
      (G := fun x ξ => canonicalGreen hΩ hb hgraph (x,ξ)) κ (hR ξ hξ) (hG ξ hξ)
    have hznorm : ‖z ξ‖≤A+1 := by
      have he : z ξ=(z ξ-L ξ)+L ξ := by abel
      rw [he]
      exact (norm_add_le _ _).trans (by linarith [(hlead κ hκ ξ hξ).1])
    have hzD : ‖fderiv ℝ z ξ‖≤A+B := by
      have he : fderiv ℝ z ξ=fderiv ℝ (fun y => z y-L y) ξ+fderiv ℝ L ξ := by
        change fderiv ℝ z ξ=fderiv ℝ (z-L) ξ+fderiv ℝ L ξ
        rw [fderiv_sub (hzc.differentiableAt (by norm_num)) (hLc.differentiableAt (by norm_num))]
        abel
      rw [he]
      have hBp : B/p≤B := div_le_self hB.le hp.le
      exact (norm_add_le _ _).trans (by linarith [(hlead κ hκ ξ hξ).2])
    have hcurve : HasDerivAt (fun t : ℝ => ξ+t • v) v 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add ξ
    have hzcD := (hzc.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hcurve
      (by simp : ξ=ξ+(0:ℝ) • v)
    have hzvel : ‖deriv (fun t : ℝ => z (ξ+t • v)) 0‖≤A+B := by
      rw [show deriv (fun t : ℝ => z (ξ+t • v)) 0 = _ from hzcD.deriv]
      exact ((fderiv ℝ z ξ).le_opNorm v).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hv).trans hzD)
    have hz0 : ∀ j, |(z (ξ+(0:ℝ) • v) j).1|≤A+1 ∧ |(z (ξ+(0:ℝ) • v) j).2|≤A+1 := by
      intro j
      simp only [zero_smul,add_zero]
      exact ⟨(norm_fst_le (z ξ j)).trans ((norm_le_pi_norm (z ξ) j).trans hznorm),
        (norm_snd_le (z ξ j)).trans ((norm_le_pi_norm (z ξ) j).trans hznorm)⟩
    obtain ⟨hu,hv'⟩ := hbound p κ hp₁ hκ ξ hξ (fun t : ℝ => z (ξ+t • v))
      hzcD.differentiableAt hz0 hzvel v hv x hx hfar
      (configurationTransportVelocity ζ ξ v x) (configurationTransportVelocity_norm_le hζabs ξ v hv x)
    refine ⟨hu.1.hasDerivAt,hv'.1.hasDerivAt,?_,?_⟩
    · have hh := add_le_add hu.2.1 hv'.2.1
      exact hh.trans_eq (by ring)
    · have hud := hu.2.2
      have hvd := hv'.2.2
      rw [← norm_deriv_eq_norm_fderiv] at hud hvd
      exact (add_le_add hud hvd).trans_eq (by ring)

end PlanarArxiv.Construction
