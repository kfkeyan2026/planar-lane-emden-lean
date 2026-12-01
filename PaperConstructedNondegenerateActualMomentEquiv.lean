import ConstructedNondegenerateMatrix
import ConstructedNondegenerateActualMomentEquiv
import PaperNonlinearActualCorrection
import PaperSharpEquationBridge
import PaperClosedDirichletGraph
import PaperContinuousDirichletRegularity
import PaperConstructedNondegenerateMomentCLM
import PaperConstructedNondegenerateDifferentialSupply

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ConstructedNondegenerate
open scoped NNReal
namespace PlanarArxiv.Construction
open ProjectedLinear LinearInverse NonlinearFixedPoint ProjectionCell Geometric
  ReducedEquations TransportCorrection Matching ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The moment operator of the actual total tangent of the given selected
family is an equivalence. Every coordinate transport record and its bound
is produced internally on the genuine interior configuration neighbourhood. -/
theorem actual_family_moment_equiv {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ H Cg σ η Ccorr C:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2+σ < m) (hρ:0 < ρ) (hH:0 ≤ H) (hCg:0 ≤ Cg) (hCc:0 < Ccorr)
    {K:Set (Fin N→E)} (hK:IsCompact K) (hsub:K⊆admissibleConfigurations N Ω)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0 < σ) (hσ2:σ ≤ 2) (hη:0 < η) (hη1:η < 1) (hηm:η ≤ m-2-σ)
    {χ ζ:ℝ→ℝ} (hχ01:∀s,χ s∈Icc (0:ℝ) 1) (hχ:ContDiff ℝ 2 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hχone:∀s,0 ≤ s→s ≤ ρ→χ s=1) (hχcut:∀s,2*ρ ≤ s→χ s=0)
    (hζ:ContDiff ℝ ∞ ζ) (hζabs:∀s≥0,|ζ s| ≤ 1)
    (hone:∀s,0 ≤ s→s ≤ 13*ρ/4→ζ s=1) (hcut:∀s,7*ρ/2 ≤ s→ζ s=0) :
    ∃P:ℝ,0 < P ∧∀p≥P,
      ∀A:ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr C p χ K,
      ∀G:(closure Ω →ᵇ ℝ)→L[ℝ](closure Ω →ᵇ ℝ),
      ∀B:NondegenerateActualFamily A G hχ,∀κ:Icc k₀ k₁,∀ξ:K,
      (ξ:Fin N→E)∈interior K →
      let Q:=fun μ=>closedContinuousDatum hb ((A.d (κ,ξ)).testingWeight χ μ)
        (translationTestingWeight_continuous hχ.continuous _ _ _).continuousOn
      ∃E0:(Fin N×Fin 2→ℝ)≃L[ℝ](Fin N×Fin 2→ℝ),∀t,
        bcfFiniteMoment (closedIntegralCLM hΩ hb) Q
          (fderiv ℝ (B.T κ) ξ (nativeConfigurationCoordinates N t)).1=E0 t := by
  have hχb:∀s,|χ s| ≤ 1:=fun s=>by rw [abs_of_nonneg (hχ01 s).1]; exact (hχ01 s).2
  obtain ⟨PD,Cd,hPD,hCd,hSupply⟩:=chosen_family_transport_differential_data hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk hm
    hρ hH hK hsub hinside hsep hσ hσ2 hη hη1 hηm hχb hχ hnear hχcut hζabs hone hcut
  obtain ⟨PE,_hPE,hE⟩:=actual_tangent_moment_equiv
    (M:=Ccorr) (Cc:=Ccorr) (Ca:=Ccorr) (Cd:=Cd)
    hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCg hK hinside hsep hσ hσ2 hη hη1 hηm
    hχ01 hχ hnear hχone hχcut hCc hCc.le hCd.le hCc.le hζ hone hcut
  refine ⟨max PD PE,hPD.trans_le (le_max_left _ _),?_⟩
  intro p hp A G B κ ξ hξ Q
  have hpD:PD ≤ p:=(le_max_left _ _).trans hp
  have hpE:PE ≤ p:=(le_max_right _ _).trans hp
  obtain ⟨D,hD⟩:=hSupply p hpD A G B κ ξ hξ
  obtain ⟨E0,he⟩:=hE (A.d (κ,ξ)) (by simpa only [A.hdp] using hpE) (A.a (κ,ξ)) D
    (fun ν=>(hD ν).2.2.2.1) (A.a (κ,ξ)).multiplierSmall (fun ν=>(hD ν).2.2.2.2.2.1)
  let L:(Fin N→E)→L[ℝ]((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)):=
    (ContinuousLinearMap.fst ℝ _ _).comp (fderiv ℝ (B.T κ) ξ)
  have hLU (ν:Fin N×Fin 2) (x:E) (hx:x∈Ω):
      closedDatumExtension (L (configurationCoordinateDirection ν.1 ν.2)).1 x=dataTangentU (D ν) x:=by
    change closedDatumExtension (fderiv ℝ (B.T κ) ξ (configurationCoordinateDirection ν.1 ν.2)).1.1 x=_
    rw [←(hD ν).2.2.2.2.2.2.1]
    simp only [dataTangentU,closedDatumExtension_apply _ x (subset_closure hx),BoundedContinuousFunction.add_apply]
  have hLV (ν:Fin N×Fin 2) (x:E) (hx:x∈Ω):
      closedDatumExtension (L (configurationCoordinateDirection ν.1 ν.2)).2 x=dataTangentV (D ν) x:=by
    change closedDatumExtension (fderiv ℝ (B.T κ) ξ (configurationCoordinateDirection ν.1 ν.2)).1.2 x=_
    rw [←(hD ν).2.2.2.2.2.2.2]
    simp only [dataTangentV,closedDatumExtension_apply _ x (subset_closure hx),BoundedContinuousFunction.add_apply]
  refine ⟨E0,?_⟩
  intro t
  funext μ
  exact (actual_moment_clm_of_coordinate_tangents (A.d (κ,ξ)) hχ.continuous (A.a (κ,ξ)) D L hLU hLV t μ).trans
    (he t μ).symm

end PlanarArxiv.Construction
