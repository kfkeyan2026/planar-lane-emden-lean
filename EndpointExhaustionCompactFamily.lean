import ConstructionOriginalQuantifiers

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace RadialPower.ReducedEquations
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Matching Geometric
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- One actual construction on a fixed compact ratio interval. All fields
come from the accepted original construction, with one common A and Xi. -/
structure EndpointCompactConstruction {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    (k₀ k₁ : ℝ) (ξstar : Fin N → E) where
  m : ℝ
  l : ℝ
  u : ℝ
  σ : ℝ
  η : ℝ
  hJ : ExpansionParameterInterval k₀ k₁ m l u
  hm2 : 2 < m
  hm : 2+σ < m
  hσ : 0 < σ
  hσ2 : σ ≤ 2
  hη : 0 < η
  hη1 : η < 1
  hηm : η ≤ m-2-σ
  K : Set (Fin N → E)
  hK : IsCompact K
  hKad : K ⊆ admissibleConfigurations N Ω
  hstar : ξstar ∈ interior K
  ρ : ℝ
  χ : ℝ → ℝ
  H : ℝ
  Cg : ℝ
  P : ℝ
  M : ℝ
  Cc : ℝ
  C : ℝ
  hρ : 0 < ρ
  hχ : ContDiff ℝ ∞ χ
  hχ2 : ContDiff ℝ 2 χ
  hχc : HasCompactSupport χ
  hχ01 : ∀ s, χ s ∈ Icc (0 : ℝ) 1
  hχb : ∀ s, |χ s| ≤ 1
  hχone : ∀ s, 0 ≤ s → s ≤ ρ → χ s = 1
  hχzero : ∀ s, 2*ρ ≤ s → χ s = 0
  hnear : ∀ᶠ s in 𝓝 (0 : ℝ), χ s = 1
  hinside : ∀ ξ ∈ K, ∀ i, ball (ξ i) (4*ρ) ⊆ Ω
  hsep : ∀ ξ ∈ K, ∀ i j, i ≠ j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))
  hH : 0 ≤ H
  hCg : 0 < Cg
  hP : 0 < P
  hM : 0 < M
  hCc : 0 < Cc
  hC : 0 < C
  A : (p : ℝ) → P ≤ p → ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K
  Ξ : (p : ℝ) → P ≤ p → Icc k₀ k₁ → K
  inner : SelectedInnerScale A Ξ
  outer : SelectedOuterLimit A Ξ ξstar
  energy : SelectedEnergyLimit A Ξ ξstar
  peaks : SelectedLocalPeaks A Ξ
  selected : ∀ p hp, ∀ κ : Icc k₀ k₁,
    (∀ i, (A p hp).force (κ,Ξ p hp κ) i = 0) ∧
    (∀ j, (A p hp).c (κ,Ξ p hp κ) j = 0) ∧
    ‖(Ξ p hp κ : Fin N → E)-ξstar‖ ≤ C*Real.log p/p ∧
    ‖WithLp.toLp 2 (Ξ p hp κ : Fin N → E)-WithLp.toLp 2 ξstar‖ ≤ C*Real.log p/p ∧
    ContDiffOn ℝ 2 ((A p hp).correctedU (κ,Ξ p hp κ)) Ω ∧
    ContDiffOn ℝ 2 ((A p hp).correctedV (κ,Ξ p hp κ)) Ω ∧
    (∀ x ∈ Ω, 0 < (A p hp).correctedU (κ,Ξ p hp κ) x ∧
      0 < (A p hp).correctedV (κ,Ξ p hp κ) x) ∧
    (∀ x ∈ frontier Ω, (A p hp).correctedU (κ,Ξ p hp κ) x = 0 ∧
      (A p hp).correctedV (κ,Ξ p hp κ) x = 0) ∧
    ∀ x ∈ Ω,
      -Laplacian.laplacian ((A p hp).correctedU (κ,Ξ p hp κ)) x =
        ((A p hp).correctedV (κ,Ξ p hp κ) x)^p ∧
      -Laplacian.laplacian ((A p hp).correctedV (κ,Ξ p hp κ)) x =
        ((A p hp).correctedU (κ,Ξ p hp κ) x)^((κ : ℝ)*p)

/-- No existence or convergence is assumed: the same-stage record is
constructed directly from the original nondegenerate configuration data. -/
theorem endpoint_compact_construction_exists {N : ℕ} [NeZero N] {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    (hconn : IsPreconnected Ω)
    {k₀ k₁ : ℝ} (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    {ξstar : Fin N → E} (hadmissible : ξstar ∈ admissibleConfigurations N Ω)
    (L : (Fin N → E) ≃L[ℝ] (Fin N → E))
    (hHess : HasFDerivAt (canonicalInteractionGradient hΩ hb hgraph) L.toContinuousLinearMap ξstar)
    (hcrit : canonicalInteractionGradient hΩ hb hgraph ξstar = 0) :
    Nonempty (EndpointCompactConstruction hΩ hb hgraph k₀ k₁ ξstar) := by
  obtain ⟨m,l,u,σ,η,hJ,hm2,hm,hσ,hσ2,hη,hη1,hηm,
    K,hK,hKad,hstar,ρ,χ,H,Cg,P,M,Cc,D,C,hρ,hχ,hχ2,hχc,hχ01,hχb,
    hone,hzero,hnear,hinside,hsep,hH,hCg,hP,hM,hCc,_hD,hC,A,_hforce,
    Ξ,hinner,houter,henergy,hpeaks,hselected⟩ :=
    original_nondegenerate_construction hΩ hb hgraph hconn hk₀ hk hadmissible L hHess hcrit
  exact ⟨{
    m:=m
    l:=l
    u:=u
    σ:=σ
    η:=η
    hJ:=hJ
    hm2:=hm2
    hm:=hm
    hσ:=hσ
    hσ2:=hσ2
    hη:=hη
    hη1:=hη1
    hηm:=hηm
    K:=K
    hK:=hK
    hKad:=hKad
    hstar:=hstar
    ρ:=ρ
    χ:=χ
    H:=H
    Cg:=Cg
    P:=P
    M:=M
    Cc:=Cc
    C:=C
    hρ:=hρ
    hχ:=hχ
    hχ2:=hχ2
    hχc:=hχc
    hχ01:=hχ01
    hχb:=hχb
    hχone:=hone
    hχzero:=hzero
    hnear:=hnear
    hinside:=hinside
    hsep:=hsep
    hH:=hH
    hCg:=hCg
    hP:=hP
    hM:=hM
    hCc:=hCc
    hC:=hC
    A:=A
    Ξ:=Ξ
    inner:=hinner
    outer:=houter
    energy:=henergy
    peaks:=hpeaks
    selected:=hselected
  }⟩

end RadialPower.ReducedEquations
