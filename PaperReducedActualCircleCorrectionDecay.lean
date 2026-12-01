import PaperReducedCanonicalGreenSymmetry
import PaperConstructionMatching
import PaperNonlinearCorrectedClassical
import PaperReducedActualCircleCorrectionGradient

import PaperReducedActualCorrectionGramDecay



set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 6000000

noncomputable section

open Set Filter Metric

open scoped Topology BigOperators BoundedContinuousFunction

open PlanarArxiv.BoundaryGeometry.HolderGeometry
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.ReducedEquations RadialPower.NonlinearFixedPoint
open scoped NNReal
namespace PlanarArxiv.Construction

open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Matching Geometric MatchingGreen

  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge

local notation "E" => EuclideanSpace ℝ (Fin 2)



/-- After multiplication by p, the actual correction's fixed-circle gradient

is O(1/p), uniformly on the same branch and with the same actual solution. -/

theorem actual_nonlinear_normalized_circle_gradient {N:ℕ} {Ω:Set E}

    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)

    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀ x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)

    {k₀ k₁ m l u ρ H Cg Cr σ η M Cc:ℝ}

    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀  ≤  k₁)

    (hm:2+σ < m) (hρ:0 < ρ) (hH:0  ≤  H) (hCg:0  ≤  Cg) (hCr:0  ≤  Cr)

    {K:Set (Fin N→E)} (hK:IsCompact K)

    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)

    (hsep:∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))

    (hσ:0 < σ) (hσ2:σ  ≤  2) (hη:0 < η) (hη1:η < 1) (hηm:η  ≤  m-2-σ)

    {χ:ℝ→ℝ} (hχb:∀s,|χ s|  ≤  1) (hχ:ContDiff ℝ 1 χ)

    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1) (hM:0 < M) (hCc:0  ≤  Cc) :

    ∃P C:ℝ,0 < P ∧ 0 < C ∧

      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p →

      ∀z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),∀c:Fin N×Fin 2→ℝ,

      let a:=(Real.exp (-(d.p*concentrationRate d.κ)))^η

      let F:=-d.closedResidual+closedNonlinearPair hb d.p (d.κ*d.p) d.hp d.hq d.closedV d.closedU z

      d.Solution χ (closedDatumExtension F.1) (closedDatumExtension F.2)

        (closedDatumExtension z.1) (closedDatumExtension z.2) c →

      ‖z‖ ≤ M*a → (∑j,|c j|) ≤ Cc*a/d.p →

      ∀i:Fin N,∀θ:ℝ,

        d.p*(‖fderiv ℝ (closedDatumExtension z.1 : E→ℝ) (d.ξ i+(3*ρ) • circleNormal θ)‖+

        ‖fderiv ℝ (closedDatumExtension z.2 : E→ℝ) (d.ξ i+(3*ρ) • circleNormal θ)‖) ≤ C/d.p := by

  obtain ⟨P,D,hP,hD,hGrad⟩ := actual_nonlinear_fixed_circle_gradient

    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep hσ hσ2 hη hη1 hηm

    hχb hχ hnear hM hCc

  let lam0:ℝ:=k₀/(2*(1+k₁))

  have hlam:0<lam0:=by

    dsimp only [lam0]

    have hk₁:0<k₁:=hk₀.trans_le hk

    positivity

  let B:ℝ:=(1/(lam0*(η/2)))^2

  have hB:0<B:=by dsimp only [B]; positivity

  refine ⟨P,D*B,hP,mul_pos hD hB,?_⟩

  intro d hd z c a F hs hz hc i θ

  have hp:0<d.p:=by linarith [d.hp]

  have he:=scaled_exponential_power_reciprocal hp hlam

    (concentrationRate_compact_bounds hk₀ d.hκ).2.1 hη

  have hg:=mul_le_mul_of_nonneg_left (hGrad d hd z c hs hz hc i θ) hp.le

  change d.p*a≤B/d.p at he

  have hsmall:=mul_le_mul_of_nonneg_left he hD.le

  change d.p*(‖fderiv ℝ (closedDatumExtension z.1:E→ℝ) (d.ξ i+(3*ρ) • circleNormal θ)‖+

    ‖fderiv ℝ (closedDatumExtension z.2:E→ℝ) (d.ξ i+(3*ρ) • circleNormal θ)‖)≤D*B/d.p

  calc

    _ ≤ d.p*(D*a) := hg

    _ = D*(d.p*a) := by ring

    _ ≤ D*(B/d.p) := hsmall

    _ = _ := by ring



end PlanarArxiv.Construction

