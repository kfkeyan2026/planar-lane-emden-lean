import SharpActualZeroMomentSolution
import PaperNonlinearActualSecondBound
import PaperNonlinearClosedBackground
import PaperSharpActualZeroMomentInverse
import PaperSharpClosedDataTransfer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric
open scoped Topology BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.SharpInverse
open scoped NNReal
namespace PlanarArxiv.Construction
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Geometric Matching
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The corrected zero-moment problem for arbitrary continuous data has a
unique actual weak solution, all finite W2,t regularity and both manuscript
bounds. This is the zero-moment clause, not the Holder-space isomorphism. -/
theorem actual_sharp_zero_moment_solution {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l t ρ H Cg Cr σ η M:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l t) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2+σ < m) (hρ:0 < ρ) (hH:0 ≤ H) (hCg:0 ≤ Cg) (hCr:0 ≤ Cr)
    {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0 < σ) (hσ2:σ ≤ 2) (hη:0 < η) (hη1:η < 1) (hηm:η < m-2) (hM:0 < M)
    {χ:ℝ→ℝ} (hχb:∀s,|χ s| ≤ 1) (hχ:ContDiff ℝ 2 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1) (hcut:∀s,3*ρ ≤ s→χ s=0) :
    ∃P C:ℝ,0 < P ∧ 0 < C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p→
      ∀z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),
      ‖z‖ ≤ M*(Real.exp (-(d.p*concentrationRate d.κ)))^η→
      ∀f g:E→ℝ,ContinuousOn f (closure Ω) → ContinuousOn g (closure Ω) →
      ∃u v:E→ℝ,∃c:Fin N×Fin 2→ℝ,
        d.SharpSolution z χ f g u v c 0 ∧
        DeGiorgi.MemH01 u Ω ∧ DeGiorgi.MemH01 v Ω ∧
        ContDiffOn ℝ 1 u (closure Ω) ∧ ContDiffOn ℝ 1 v (closure Ω) ∧
        EqOn u (fun _=>0) (frontier Ω) ∧ EqOn v (fun _=>0) (frontier Ω) ∧
        (∀s:ℝ,1 < s→
          DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp 2 (ENNReal.ofReal s) u Ω ∧
          DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp 2 (ENNReal.ofReal s) v Ω) ∧
        starGauge Ω (fun _=>1) u+starGauge Ω (fun _=>1) v ≤ C*d.p*d.forcingSize σ f g ∧
        (∑j,|c j|) ≤ C*d.forcingSize σ f g ∧
        ∀u' v' c',d.SharpSolution z χ f g u' v' c' 0→
          EqOn u' u (closure Ω) ∧ EqOn v' v (closure Ω) ∧ c'=c := by
  obtain ⟨P,C,hP,hC,hInv⟩:=actual_sharp_zero_moment_inverse hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk
    hm hρ hH hCg hCr hK hinside hsep hσ hσ2 hη hη1 hηm hM hχb hχ hnear hcut
  refine ⟨P,C,hP,hC,?_⟩
  intro d hd z hz f g hf hg
  obtain ⟨U,J,hU⟩:=hInv d hd z hz
  let F:=(closedContinuousDatum hb f hf,closedContinuousDatum hb g hg)
  let u:=closedDatumExtension (U F).1
  let v:=closedDatumExtension (U F).2
  let c:=(J F).2
  rcases hU F with ⟨_hJ,hs,_hu,_hv,_hu0,_hv0,hn,hc,hUnique⟩
  have hSharp:d.SharpSolution z χ (closedDatumExtension F.1) (closedDatumExtension F.2)
      u v c 0:=(d.sharpSolution_zero_iff_closed_base z F (U F) χ c).mpr hs
  have hF:EqOn (closedDatumExtension F.1) f (closure Ω):=closedDatumExtension_datum_eqOn hb f hf
  have hG:EqOn (closedDatumExtension F.2) g (closure Ω):=closedDatumExtension_datum_eqOn hb g hg
  have hActual:d.SharpSolution z χ f g u v c 0:=hSharp.congr hΩ hF hG
    (fun _ _=>rfl) (fun _ _=>rfl)
  rcases d.sharpSolution_regularity z (hχ.of_le (by norm_num)) hnear hf hg hActual with
    ⟨hH1,hH2,hu,hv,hu0,hv0,hW⟩
  refine ⟨u,v,c,hActual,hH1,hH2,hu,hv,hu0,hv0,hW,?_,?_,?_⟩
  · simpa only [u,v,F,closedDatum_starGauge_one hb,pairWeightedSize,
      closedWeightedSize_closedContinuousDatum,ActualLinearBackground.forcingSize] using hn
  · simpa only [c,F,pairWeightedSize,closedWeightedSize_closedContinuousDatum,
      ActualLinearBackground.forcingSize] using hc
  · intro u' v' c' hs'
    have hh:d.SharpSolution z χ (closedDatumExtension F.1) (closedDatumExtension F.2)
        u' v' c' 0:=hs'.congr hΩ hF.symm hG.symm (fun _ _=>rfl) (fun _ _=>rfl)
    apply d.sharp_closed_uniqueness_transfer z F (U F) χ c 0 _ u' v' c' hh
    intro w c' hw
    exact hUnique w c' ((d.sharpSolution_zero_iff_closed_base z F w χ c').mp hw)

end PlanarArxiv.Construction
