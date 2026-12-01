import CorrectionConstructedFamilyC1
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperCorrectionActualFamilyC1
import PaperNonlinearActualFamily

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection RadialPower.NonlinearFixedPoint
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching MatchingGreen Geometric ProjectedLinear LinearInverse NonlinearFixedPoint ProjectionCell
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A genuine nonlinear correction family, with no regularity, inverse or
fixed-point hypotheses supplied by the caller, has ambient C1 centre
representatives on the interior of the configuration set. -/
theorem constructed_nonlinear_family_contDiffOn {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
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
    (hcut : ∀ s, 3*ρ ≤ s → χ s = 0) :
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
        (∀ ξ : K, Z ξ = (z (κ,ξ),c (κ,ξ))) ∧ ContDiffOn ℝ 1 Z (interior K) := by
  obtain ⟨H,Cg,PF,M,D,hH,hCg,hPF,hM,hD,hfamily⟩ := actual_matching_nonlinear_family
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hK hsub hinside hsep hσ hσ2 hη hη1 hηm hχb hχ hnear hcut
  obtain ⟨PC,hPC,hc1⟩ := actual_selected_family_contDiffOn (D:=D)
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg.le hCg.le hK hsub hinside hsep
    hσ hσ2 hη hη1 hηm hM hχb hχ hnear hone hcut
  refine ⟨H,Cg,PF+PC,M,max (2*M) D,hH,hCg,by positivity,hM,
    hD.trans_le (le_max_right _ _),?_⟩
  intro p hp
  obtain ⟨d,hdp,hdk,hdx,htube,S,z,c,_hS,hz,hc,hdata,_hspace⟩ := hfamily p (by linarith)
  have hsmall (t) : ‖z t‖ ≤ M*(Real.exp (-(p*concentrationRate t.1)))^η := by
    simpa only [hdp,hdk] using (hdata t).1
  have hcoef (t) : (∑ i,|c t i|) ≤ D*(Real.exp (-(p*concentrationRate t.1)))^η/p := by
    simpa only [hdp,hdk] using (hdata t).2.2.2.2.2.2.1
  have hsolve (t) := (hdata t).2.2.2.2.2.1
  refine ⟨d,hdp,hdk,hdx,htube,z,c,hz,hc,hsmall,?_,?_⟩
  · intro t
    have ha : 0 ≤ (Real.exp (-((d t).p*concentrationRate (d t).κ)))^η :=
      Real.rpow_nonneg (Real.exp_pos _).le _
    apply actual_fixed_point_correction_realization (d t) hχ.continuous (z t) (c t)
    · exact (hdata t).2.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ha)
    · exact (hdata t).2.2.2.2.2.2.1.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) ha) (by linarith [(d t).hp]))
    · exact hsolve t
  · exact hc1 p (by linarith) d hdp hdk hdx (fun t => (htube t).le) z c hz hc hsmall hcoef hsolve

end PlanarArxiv.Construction
