import PaperReducedCanonicalGreenSymmetry
import PaperConstructionMatching
import PaperNonlinearCorrectedClassical
import PaperNonlinearExteriorLaplacian

import NonlinearScaledGradient

import ReducedPoleFlux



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



/-- The same actual nonlinear solution has uniformly small spatial gradients

on every original fixed circle. The estimate is derived from the actual

nonlinear equations and local Poisson estimates, with no gradient premise. -/

theorem actual_nonlinear_fixed_circle_gradient {N:ℕ} {Ω:Set E}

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

        ‖fderiv ℝ (closedDatumExtension z.1 : E→ℝ) (d.ξ i+(3*ρ) • circleNormal θ)‖+

        ‖fderiv ℝ (closedDatumExtension z.2 : E→ℝ) (d.ξ i+(3*ρ) • circleNormal θ)‖ ≤ C*a := by

  obtain ⟨P,D,hP,hD,hExt⟩ := actual_nonlinear_exterior_laplacian_small

    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep hσ hσ2 hη hη1 hηm

    hχb hχ hnear hM hCc hρ

  obtain ⟨G,hG,hLocal⟩ := actual_scaled_interior_gradient_bound

  let r:ℝ:=ρ/4

  have hr:0<r:=by dsimp only [r]; positivity

  refine ⟨P,2*G*(1+r^2)*D/r,hP,by positivity,?_⟩

  intro d hd z c a F hs hz hc i θ

  obtain ⟨hu,hv,hExtBound⟩ := hExt d hd z c hs hz hc

  let x:=d.ξ i+(3*ρ) • circleNormal θ

  have hxd:‖x-d.ξ i‖=3*ρ:=by

    simp only [x,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,circleNormal_norm,mul_one,

      abs_of_pos (by positivity : 0<3*ρ)]

  have hball : ball x (2*r)⊆ball (d.ξ i) (4*ρ) := by

    intro y hy

    have hyx : ‖y-x‖<2*r := by simpa only [mem_ball,dist_eq_norm] using hy

    have ht := norm_sub_le_norm_sub_add_norm_sub y x (d.ξ i)

    apply mem_ball.mpr

    rw [dist_eq_norm]

    dsimp only [r] at hyx

    linarith

  have hΩball : ball x (2*r)⊆Ω := hball.trans (hinside d.ξ d.hξ i)

  have hfar (y:E) (hy:y∈ball x (2*r)) (j:Fin N) : ρ≤‖y-d.ξ j‖ := by

    by_cases he:j=i

    · subst j

      have hyx : ‖x-y‖<2*r := by simpa only [mem_ball,dist_eq_norm,norm_sub_rev] using hy

      have ht := norm_sub_le_norm_sub_add_norm_sub x y (d.ξ i)

      dsimp only [r] at hyx

      linarith

    · have hn : y∉ball (d.ξ j) (4*ρ) := fun hj=>

        Set.disjoint_left.mp (hsep d.ξ d.hξ i j (Ne.symm he)) (hball hy) hj

      have hh : 4*ρ≤‖y-d.ξ j‖ := by simpa only [mem_ball,dist_eq_norm,not_lt] using hn

      linarith

  have hsmall : ball x r⊆ball x (2*r) := ball_subset_ball (by linarith)

  have ha:0≤a:=Real.rpow_nonneg (Real.exp_pos _).le _

  have hbound (y:E) (hy:y∈ball x r) :

      |closedDatumExtension z.1 y|+|closedDatumExtension z.2 y|+

        |Laplacian.laplacian (closedDatumExtension z.1:E→ℝ) y|+

        |Laplacian.laplacian (closedDatumExtension z.2:E→ℝ) y|≤D*a :=

    hExtBound y (hΩball (hsmall hy)) (hfar y (hsmall hy))

  have hDa : 0≤D*a := mul_nonneg hD.le ha

  have hDaR : 0≤r^2*(D*a) := mul_nonneg (sq_nonneg r) hDa

  have huB (y:E) (hy:y∈ball x r) : |closedDatumExtension z.1 y|≤(1+r^2)*D*a := by

    have hh:=hbound y hy

    have hnon:=sq_nonneg r

    nlinarith [abs_nonneg (closedDatumExtension z.2 y),

      abs_nonneg (Laplacian.laplacian (closedDatumExtension z.1:E→ℝ) y),

      abs_nonneg (Laplacian.laplacian (closedDatumExtension z.2:E→ℝ) y)]

  have hvB (y:E) (hy:y∈ball x r) : |closedDatumExtension z.2 y|≤(1+r^2)*D*a := by

    have hh:=hbound y hy

    have hnon:=sq_nonneg r

    nlinarith [abs_nonneg (closedDatumExtension z.1 y),

      abs_nonneg (Laplacian.laplacian (closedDatumExtension z.1:E→ℝ) y),

      abs_nonneg (Laplacian.laplacian (closedDatumExtension z.2:E→ℝ) y)]

  have huL (y:E) (hy:y∈ball x r) : r^2*|Laplacian.laplacian (closedDatumExtension z.1:E→ℝ) y|≤(1+r^2)*D*a := by

    have hh:=hbound y hy

    have he : |Laplacian.laplacian (closedDatumExtension z.1:E→ℝ) y|≤D*a := by

      linarith [abs_nonneg (closedDatumExtension z.1 y),abs_nonneg (closedDatumExtension z.2 y),

        abs_nonneg (Laplacian.laplacian (closedDatumExtension z.2:E→ℝ) y)]

    have hs:=mul_le_mul_of_nonneg_left he (sq_nonneg r)

    nlinarith

  have hvL (y:E) (hy:y∈ball x r) : r^2*|Laplacian.laplacian (closedDatumExtension z.2:E→ℝ) y|≤(1+r^2)*D*a := by

    have hh:=hbound y hy

    have he : |Laplacian.laplacian (closedDatumExtension z.2:E→ℝ) y|≤D*a := by

      linarith [abs_nonneg (closedDatumExtension z.1 y),abs_nonneg (closedDatumExtension z.2 y),

        abs_nonneg (Laplacian.laplacian (closedDatumExtension z.1:E→ℝ) y)]

    have hs:=mul_le_mul_of_nonneg_left he (sq_nonneg r)

    nlinarith

  have huG := hLocal (closedDatumExtension z.1) x r ((1+r^2)*D*a) hr (by positivity)

    (hu.mono hΩball) huB huL

  have hvG := hLocal (closedDatumExtension z.2) x r ((1+r^2)*D*a) hr (by positivity)

    (hv.mono hΩball) hvB hvL

  change ‖fderiv ℝ (closedDatumExtension z.1:E→ℝ) x‖+‖fderiv ℝ (closedDatumExtension z.2:E→ℝ) x‖≤_

  apply (mul_le_mul_iff_left₀ hr).mp

  have he : (2*G*(1+r^2)*D/r*a)*r=2*G*((1+r^2)*D*a) := by field_simp

  rw [he]

  nlinarith [abs_nonneg (closedDatumExtension z.1 x),abs_nonneg (closedDatumExtension z.2 x)]



end PlanarArxiv.Construction

