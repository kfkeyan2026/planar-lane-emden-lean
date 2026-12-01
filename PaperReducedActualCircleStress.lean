import PaperReducedCanonicalGreenSymmetry
import PaperConstructionMatching
import PaperNonlinearCorrectedClassical
import PaperReducedActualCorrectedCircle

import ReducedCanonicalCircleGradientBound

import ReducedCanonicalOuterCoefficientBounds

import PaperReducedCanonicalGreenSymmetry

import ReducedCircleStability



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



theorem actual_corrected_circle_stress_interaction {N:ℕ} {Ω:Set E}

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

      ∀i:Fin N,

      ‖d.p^2 • circleStressFlux (d.ξ i) (3*ρ)

        (DeGiorgi.smoothGradField (fun y=>d.sumU y+closedDatumExtension z.1 y))

        (DeGiorgi.smoothGradField (fun y=>d.sumV y+closedDatumExtension z.2 y))-

        (canonicalOuterCoefficientU d.κ*canonicalOuterCoefficientV d.κ) •

          canonicalInteractionGradient hΩ hb hgraph d.ξ i‖ ≤ C*(1+Real.log d.p)/d.p := by

  obtain ⟨P,D,hP,hD,hFields⟩:=actual_corrected_canonical_circle_gradient

    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep

    hσ hσ2 hη hη1 hηm hχb hχ hnear hM hCc

  obtain ⟨B,hB,hGreen⟩:=canonical_green_testing_circles_uniform_C1

    hΩ hb hgraph hK hρ hinside hsep

  obtain ⟨L,b,hL,_hb,hCoef⟩:=canonical_outer_coefficients_uniform_bounds hk₀ hk

  let A:ℝ:=1+(N:ℝ)*L*B

  have hA:0 < A:=by dsimp [A]; positivity

  let C:ℝ:=12*Real.pi*(3*ρ)*(A+D)*D

  refine ⟨P,C,hP,by dsimp [C]; positivity,?_⟩

  intro d hd z c a F hs hz hc i

  let U:=fun y:E=>canonicalOuterCoefficientU d.κ*canonicalGreenSum hΩ hb hgraph d.ξ y

  let V:=fun y:E=>canonicalOuterCoefficientV d.κ*canonicalGreenSum hΩ hb hgraph d.ξ y

  let u:=fun y:E=>d.p*(d.sumU y+closedDatumExtension z.1 y)

  let v:=fun y:E=>d.p*(d.sumV y+closedDatumExtension z.2 y)

  let γ:=fun θ:ℝ=>d.ξ i+(3*ρ) • circleNormal θ

  let q:ℝ:=(1+Real.log d.p)/d.p

  have hp:0 < d.p:=by linarith [d.hp]

  have hq:0 ≤ q:=by dsimp [q]; have :=Real.log_nonneg d.hp.le; positivity

  have hq1:q ≤ 1:=by

    apply (div_le_one hp).mpr

    have hh:=Real.log_le_sub_one_of_pos hp

    linarith

  have hfield (θ:ℝ):ContDiffAt ℝ 1 u (γ θ) ∧ ContDiffAt ℝ 1 v (γ θ) ∧

      ContDiffAt ℝ 1 U (γ θ) ∧ ContDiffAt ℝ 1 V (γ θ) ∧

      ‖DeGiorgi.smoothGradField u (γ θ)-DeGiorgi.smoothGradField U (γ θ)‖+

      ‖DeGiorgi.smoothGradField v (γ θ)-DeGiorgi.smoothGradField V (γ θ)‖ ≤ D*q:=by

    simpa only [u,v,U,V,γ,q,mul_div_assoc] using hFields d hd z c hs hz hc i θ

  have hγ:Continuous γ:=by

    have hn:Continuous (fun θ:ℝ=>(3*ρ) • circleNormal θ):=by

      convert circleNormal_continuous.const_smul (3*ρ) using 1

      funext θ

      rfl

    exact continuous_const.add hn

  have huc:=smoothGradField_continuousAlong hγ (fun θ=>(hfield θ).1)

  have hvc:=smoothGradField_continuousAlong hγ (fun θ=>(hfield θ).2.1)

  have hUc:=smoothGradField_continuousAlong hγ (fun θ=>(hfield θ).2.2.1)

  have hVc:=smoothGradField_continuousAlong hγ (fun θ=>(hfield θ).2.2.2.1)

  have hUerr (θ:ℝ):‖DeGiorgi.smoothGradField u (γ θ)-DeGiorgi.smoothGradField U (γ θ)‖ ≤ D*q:=

    (le_add_of_nonneg_right (norm_nonneg _)).trans (hfield θ).2.2.2.2

  have hVerr (θ:ℝ):‖DeGiorgi.smoothGradField v (γ θ)-DeGiorgi.smoothGradField V (γ θ)‖ ≤ D*q:=

    (le_add_of_nonneg_left (norm_nonneg _)).trans (hfield θ).2.2.2.2

  have hcoeffU:|canonicalOuterCoefficientU d.κ| ≤ L:=

    (le_add_of_nonneg_right (abs_nonneg _)).trans (hCoef d.κ d.hκ).1

  have hcoeffV:|canonicalOuterCoefficientV d.κ| ≤ L:=

    (le_add_of_nonneg_left (abs_nonneg _)).trans (hCoef d.κ d.hκ).1

  have hcanonical (θ:ℝ) (a:ℝ) (ha:|a| ≤ L):

      ‖DeGiorgi.smoothGradField (fun y=>a*canonicalGreenSum hΩ hb hgraph d.ξ y) (γ θ)‖ ≤ A:=by

    have hh:=finite_sum_gradient_bound (fun j y=>canonicalGreen hΩ hb hgraph (y,d.ξ j)) a hB.le

      (fun j=>(hGreen d.ξ d.hξ i j θ).1) (fun j=>(hGreen d.ξ d.hξ i j θ).2.2)

    have he:(N:ℝ)*|a| *B ≤ (N:ℝ)*L*B:=by gcongr

    exact hh.trans (he.trans (by dsimp [A]; linarith))

  have hUM (θ:ℝ):‖DeGiorgi.smoothGradField U (γ θ)‖ ≤ A+D:=

    (hcanonical θ _ hcoeffU).trans (by linarith)

  have hvM (θ:ℝ):‖DeGiorgi.smoothGradField v (γ θ)‖ ≤ A+D:=by

    have htri:=norm_le_norm_sub_add (DeGiorgi.smoothGradField v (γ θ)) (DeGiorgi.smoothGradField V (γ θ))

    have hcan:=hcanonical θ _ hcoeffV

    have herr:=(hVerr θ).trans (mul_le_mul_of_nonneg_left hq1 hD.le)

    dsimp only [V] at htri herr ⊢

    linarith

  have hstress:=circleStressFlux_difference_le (by positivity : 0 ≤ 3*ρ)

    (by positivity : 0 ≤ A+D) (mul_nonneg hD.le hq) huc hvc hUc hVc hUerr hVerr hvM hUM

  have hscale:circleStressFlux (d.ξ i) (3*ρ) (DeGiorgi.smoothGradField u) (DeGiorgi.smoothGradField v)=

      d.p^2 • circleStressFlux (d.ξ i) (3*ρ)

        (DeGiorgi.smoothGradField (fun y=>d.sumU y+closedDatumExtension z.1 y))

        (DeGiorgi.smoothGradField (fun y=>d.sumV y+closedDatumExtension z.2 y)):=by

    dsimp only [u,v]

    rw [DeGiorgi.smoothGradField_smul,DeGiorgi.smoothGradField_smul,circleStressFlux_smul]

    congr 1

    ring

  have hcanonicalStress:=actual_canonical_green_interaction_stress hΩ hb hgraph hρ d.ξ

    (hinside d.ξ d.hξ) (hsep d.ξ d.hξ) i (canonicalOuterCoefficientU d.κ) (canonicalOuterCoefficientV d.κ)

  change circleStressFlux (d.ξ i) (3*ρ) (DeGiorgi.smoothGradField U) (DeGiorgi.smoothGradField V)=_ at hcanonicalStress

  rw [hscale,hcanonicalStress] at hstress

  exact hstress.trans_eq (by dsimp [C,q]; ring)



end PlanarArxiv.Construction

