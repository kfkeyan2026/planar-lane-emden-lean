import PaperRefinedCoreBounds
import PaperActualReducedFamilyData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.FineScales RadialPower.IndividualPeaks
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open Set Filter Metric RadialShooting
open scoped Topology ContDiff NNReal
namespace PlanarArxiv.Construction
open ReducedEquations NonlinearFixedPoint LinearInverse ProjectionCell Matching Geometric
  MatchingGreen TransportCorrection ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Refined conclusions for the identical family and selected centers. No new
correction, peak branch, or center selection occurs in this predicate. -/
def SelectedRefinedCoreBounds {N:ℕ} {Ω:Set Plane} {hΩ:IsOpen Ω}
    {hb:Bornology.IsBounded Ω} {hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x}
    {k₀ k₁ ρ H Cg m η M Cc P₀:ℝ} {χ:ℝ→ℝ} {K:Set (Fin N→Plane)}
    (hχ:Continuous χ)
    (A:(p:ℝ)→P₀≤p→ActualReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η M Cc p χ K)
    (Ξ:(p:ℝ)→P₀≤p→Icc k₀ k₁→K) : Prop :=
  ∃ρ₀ Q Cp Ch Cf:ℝ,0 < ρ₀ ∧ ρ₀ ≤ ρ/2 ∧ P₀ ≤ Q ∧ 0 < Q ∧
    0 < Cp ∧ 0 < Ch ∧ 0 < Cf ∧
    ∀p (hp:P₀≤p),Q≤p→∀κ:Icc k₀ k₁,
      let t:=(κ,Ξ p hp κ)
      let d:=(A p hp).d t
      let a:=(A p hp).toCorrection hχ t
      ActualIndividualPeakBounds d a ρ₀ Cp Ch ∧ ActualFineScalesBounds d a ρ₀ Cf

theorem actual_selected_refined_core_bounds {N:ℕ} {Ω:Set Plane}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀:ℝ≥0} (hholder:∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀:0 < α₀) (hα₀1:α₀ < 1)
    {k₀ k₁ m l u ρ H Cg σ η M Cc P₀:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2+σ < m) (hρ:0 < ρ) (hH:0 ≤ H) (hCg:0 ≤ Cg)
    {K:Set (Fin N → Plane)} (hK:IsCompact K) (hsub:K⊆admissibleConfigurations N Ω)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0 < σ) (hσ2:σ ≤ 2) (hη:0 < η) (hη1:η < 1) (hηm:η ≤ m-2-σ)
    {χ:ℝ → ℝ} (hχb:∀s,|χ s| ≤ 1) (hχ:ContDiff ℝ 2 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hone:∀s,0 ≤ s → s ≤ ρ → χ s=1) (hcut:∀s,3*ρ ≤ s → χ s=0)
    (hM:0 < M)
    (A:(p:ℝ)→P₀≤p→ActualReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η M Cc p χ K)
    (Ξ:(p:ℝ)→P₀≤p→Icc k₀ k₁→K) : SelectedRefinedCoreBounds hχ.continuous A Ξ := by
  have hC:0 < max (2*M) Cc:=(by positivity : (0:ℝ)<2*M).trans_le (le_max_left _ _)
  obtain ⟨ρ₀,P,Cp,Ch,Cf,hρ₀,hρ₀ρ,hP,hCp,hCh,hCf,hcore⟩:=
    actual_refined_core_bounds hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCg
      hK hsub hinside hsep hσ hσ2 hη hη1 hηm hχb hχ hnear hone hcut hC
  refine ⟨ρ₀,max P₀ P,Cp,Ch,Cf,hρ₀,hρ₀ρ,le_max_left _ _,
    hP.trans_le (le_max_right _ _),hCp,hCh,hCf,?_⟩
  intro p hp hlarge κ t d a
  have hdp:d.p=p:=(A p hp).hdp t
  have htube:‖d.z-leadingConfiguration d.κ (canonicalRobin hΩ hb hg)
      (fun x y=>canonicalGreen hΩ hb hg (x,y)) d.ξ‖ ≤ 1:=by
    simpa only [d,(A p hp).hdk,(A p hp).hdx] using ((A p hp).htube t).le
  exact hcore d (by rw [hdp]; exact (le_max_right P₀ P).trans hlarge) htube a

end PlanarArxiv.Construction
