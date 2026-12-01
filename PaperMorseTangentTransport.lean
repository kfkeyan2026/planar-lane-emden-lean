import PaperConstructedNondegenerateActualMomentEquiv
import PaperTransportCorrectionPointwiseBounds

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

/-- The ordinary centre derivative of the given family is the negative
localized spatial derivative, with a uniform physical error of order 1/p. -/
theorem actual_center_tangent_transport {N:ℕ} {Ω:Set E}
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
    ∃P Cb:ℝ,0<P ∧ 0<Cb ∧ ∀p≥P,
      ∀A:ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr C p χ K,
      ∀G:(closure Ω →ᵇ ℝ)→L[ℝ](closure Ω →ᵇ ℝ),
      ∀B:NondegenerateActualFamily A G hχ,∀κ:Icc k₀ k₁,∀ξ:K,
      (ξ:Fin N→E)∈interior K → ∀ν:Fin N×Fin 2,∀x:E,∀hx:x∈Ω,
      let t:=fderiv ℝ (B.T κ) ξ (configurationCoordinateDirection ν.1 ν.2)
      let d:=A.d (κ,ξ)
      let a:=A.a (κ,ξ)
      |(t.1.1 ⟨x,subset_closure hx⟩+t.1.2 ⟨x,subset_closure hx⟩)+
        ζ ‖x-d.ξ ν.1‖*coordinatePartial (fun y=>(d.sumU y+a.φ y)+(d.sumV y+a.ψ y)) ν.2 x|≤Cb/p:=by
  have hχb:∀s,|χ s|≤1:=fun s=>by rw [abs_of_nonneg (hχ01 s).1];exact (hχ01 s).2
  obtain ⟨PD,Cd,hPD,hCd,hSupply⟩:=chosen_family_transport_differential_data hΩ hb hg
    hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hK hsub hinside hsep hσ hσ2 hη hη1 hηm
    hχb hχ hnear hχcut hζabs hone hcut
  obtain ⟨PT,Ct,_,hCt,hT⟩:=actual_correction_transport_pointwise_bounds
    hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCg hK hinside hsep hσ hσ2 hη hη1 hηm
    hχb hχ hnear hχone hχcut hCc hCc.le hCd.le hζ hone hcut
  let lam0:=k₀/(2*(1+k₁))
  have hRate:0<lam0:=(concentrationRate_compact_bounds hk₀ (show k₀∈Icc k₀ k₁ from ⟨le_rfl,hk⟩)).1
  let K₁:=(1/(lam0*(η/2)))^2
  refine ⟨max PD PT,Cd+Ct*K₁,hPD.trans_le (le_max_left _ _),by dsimp [K₁];positivity,?_⟩
  intro p hp A G B κ ξ hξ ν x hx t d a
  obtain ⟨D,hD⟩:=hSupply p ((le_max_left _ _).trans hp) A G B κ ξ hξ
  have hest:=(hD ν).2.2.2.2.2.1
  have hPT:PT≤d.p:=by rw [A.hdp];exact (le_max_right _ _).trans hp
  have hc:=(hT d hPT Ccorr a ν.1 ν.2 (D ν) (hD ν).2.2.2.1 a.multiplierSmall hest).2.2.1
  have ht:=differential_total_transport_bound (D ν) hest hc x hx
  have hTU:t.1.1 ⟨x,subset_closure hx⟩=dataTangentU (D ν) x:=by
    dsimp only [t];rw [←(hD ν).2.2.2.2.2.2.1]
    simp only [dataTangentU,closedDatumExtension_apply _ x (subset_closure hx),BoundedContinuousFunction.add_apply]
  have hTV:t.1.2 ⟨x,subset_closure hx⟩=dataTangentV (D ν) x:=by
    dsimp only [t];rw [←(hD ν).2.2.2.2.2.2.2]
    simp only [dataTangentV,closedDatumExtension_apply _ x (subset_closure hx),BoundedContinuousFunction.add_apply]
  rw [hTU,hTV]
  have hdec:=scaled_exponential_power_reciprocal (zero_lt_one.trans d.hp) hRate
    (concentrationRate_compact_bounds hk₀ d.hκ).2.1 hη
  change d.p*(Real.exp (-(d.p*concentrationRate d.κ)))^η≤K₁/d.p at hdec
  calc
    _ ≤ Cd/d.p+Ct*d.p*(Real.exp (-(d.p*concentrationRate d.κ)))^η:=ht
    _ ≤ Cd/d.p+Ct*(K₁/d.p):=by rw [mul_assoc];gcongr
    _ = (Cd+Ct*K₁)/p:=by rw [A.hdp];ring

end PlanarArxiv.Construction
