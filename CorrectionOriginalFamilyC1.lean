import CorrectionNeighborhoodFamilyC1
import CorrectionOriginalRadiusSupply

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace RadialPower.TransportCorrection
open Matching MatchingGreen Geometric ProjectedLinear LinearInverse NonlinearFixedPoint ProjectionCell
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The genuine original-radius correction family has a common open
neighbourhood of the whole compact configuration set on which its centre
representative is C1. The neighbourhood construction keeps the cutoff and
the selected functions fixed, and restores the original radius by actual
background construction and uniqueness rather than by changing a record. -/
theorem original_correction_family_C1 {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    {k₀ k₁ m l u ρ σ η : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2+σ < m) (hρ : 0 < ρ) {K : Set (Fin N → E)} (hK : IsCompact K)
    (hsub : K ⊆ admissibleConfigurations N Ω)
    (hinside : ∀ ξ ∈ K, ∀ i, ball (ξ i) (4*ρ) ⊆ Ω)
    (hsep : ∀ ξ ∈ K, ∀ i j, i ≠ j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0 < σ) (hσ2 : σ ≤ 2) (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m-2-σ)
    {χ : ℝ → ℝ} (hχb : ∀ s, |χ s| ≤ 1) (hχ : ContDiff ℝ 2 χ)
    (hnear : ∀ᶠ s in 𝓝 (0 : ℝ), χ s = 1)
    (hone : ∀ s, 0 ≤ s → s ≤ ρ → χ s = 1)
    (hcut : ∀ s, 2*ρ ≤ s → χ s = 0) :
    ∃ U : Set (Fin N → E), IsOpen U ∧ K ⊆ U ∧
    ∃ H Cg P M C : ℝ, 0 ≤ H ∧ 0 < Cg ∧ 0 < P ∧ 0 < M ∧ 0 < C ∧
    ∀ p ≥ P,
    ∃ d : (Icc k₀ k₁ × K) → ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cg m K,
      (∀ t, (d t).p = p) ∧ (∀ t, (d t).κ = t.1) ∧ (∀ t, (d t).ξ = t.2) ∧
      (∀ t, ‖(d t).z-leadingConfiguration t.1 (canonicalRobin hΩ hb hgraph)
        (fun x y => canonicalGreen hΩ hb hgraph (x,y)) t.2‖ < 1) ∧
    ∃ z : (Icc k₀ k₁ × K) → (closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ),
    ∃ c : (Icc k₀ k₁ × K) → (Fin N × Fin 2 → ℝ),
      Continuous z ∧ Continuous c ∧
      (∀ t, ‖z t‖ ≤ M*(Real.exp (-(p*concentrationRate t.1)))^η) ∧
      (∀ t, ∃ w : ActualNonlinearCorrection (d t) χ η C,
        w.φ = closedDatumExtension (z t).1 ∧ w.ψ = closedDatumExtension (z t).2 ∧ w.c = c t) ∧
      ∀ κ : Icc k₀ k₁,
      ∃ Z : (Fin N → E) → ((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) × (Fin N × Fin 2 → ℝ),
        (∀ ξ : K, Z ξ = (z (κ,ξ),c (κ,ξ))) ∧ ContDiffOn ℝ 1 Z U := by
  let Kplus := cthickening (ρ/16) K
  obtain ⟨_hKplus,hKU,_hρg,Hp,Cgp,PN,M,C,_hHp,_hCgp,hPN,hM,hC,hfamily⟩ :=
    actual_neighborhood_correction_family_C1 hΩ hb hgraph hJ hk₀ hk hm hρ hK hinside hsep
      hσ hσ2 hη hη1 hηm hχb hχ hnear hone hcut
  obtain ⟨H,Cg,PR,hH,hCg,hPR,hsupply⟩ := original_radius_backgrounds_for_selected_family
    hΩ hb hgraph hJ hk₀ hk (by linarith) hρ hK hsub hinside hsep
  refine ⟨interior Kplus,isOpen_interior,hKU,H,Cg,PN+PR,M,C,hH,hCg,by positivity,hM,hC,?_⟩
  intro p hp
  obtain ⟨dp,hdpp,hdkp,hdxp,htp,zp,cp,hzp,hcp,hsmallp,hwp,hC1p⟩ := hfamily p (by linarith)
  let lift : Icc k₀ k₁ × K → Icc k₀ k₁ × Kplus :=
    fun t => (t.1,⟨t.2,interior_subset (hKU t.2.property)⟩)
  have hlift : Continuous lift :=
    continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  let donor := fun t => dp (lift t)
  have hdpd (t) : (donor t).p=p := hdpp (lift t)
  have hdkd (t) : (donor t).κ=t.1 := hdkp (lift t)
  have hdxd (t) : (donor t).ξ=t.2 := hdxp (lift t)
  have htd (t) : ‖(donor t).z-leadingConfiguration t.1 (canonicalRobin hΩ hb hgraph)
      (fun x y => canonicalGreen hΩ hb hgraph (x,y)) t.2‖ ≤ 1 := (htp (lift t)).le
  obtain ⟨d,hdp,hdk,hdx,htube,_he,htransfer⟩ := hsupply p (by linarith)
    (15*ρ/16) Hp Cgp Cgp Kplus donor hdpd hdkd hdxd htd
  refine ⟨d,hdp,hdk,hdx,htube,zp ∘ lift,cp ∘ lift,hzp.comp hlift,hcp.comp hlift,
    fun t => hsmallp (lift t),?_,?_⟩
  · intro t
    obtain ⟨wp,hφp,hψp,hcp'⟩ := hwp (lift t)
    obtain ⟨w,hφ,hψ,hc⟩ := htransfer χ η C t wp
    exact ⟨w,hφ.trans hφp,hψ.trans hψp,hc.trans hcp'⟩
  · intro κ
    obtain ⟨Z,hZ,hZc,_hZat⟩ := hC1p κ
    exact ⟨Z,fun ξ => hZ ⟨ξ,interior_subset (hKU ξ.property)⟩,hZc⟩

end RadialPower.TransportCorrection
