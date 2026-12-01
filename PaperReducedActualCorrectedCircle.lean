import PaperReducedCanonicalGreenSymmetry
import PaperConstructionMatching
import PaperNonlinearCorrectedClassical
import PaperReducedActualCanonicalCircle

import PaperReducedActualCircleCorrectionDecay

import ReducedCircleGradientAddition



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



theorem actual_corrected_canonical_circle_gradient {N:ℕ} {Ω:Set E}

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

      ∀i:Fin N,∀θ:ℝ,let x:=d.ξ i+(3*ρ) • circleNormal θ

      let U:=fun y:E=>canonicalOuterCoefficientU d.κ*canonicalGreenSum hΩ hb hgraph d.ξ y

      let V:=fun y:E=>canonicalOuterCoefficientV d.κ*canonicalGreenSum hΩ hb hgraph d.ξ y

      let u:=fun y:E=>d.p*(d.sumU y+closedDatumExtension z.1 y)

      let v:=fun y:E=>d.p*(d.sumV y+closedDatumExtension z.2 y)

      ContDiffAt ℝ 1 u x ∧ ContDiffAt ℝ 1 v x ∧

      ContDiffAt ℝ 1 U x ∧ ContDiffAt ℝ 1 V x ∧

      ‖DeGiorgi.smoothGradField u x-DeGiorgi.smoothGradField U x‖+

      ‖DeGiorgi.smoothGradField v x-DeGiorgi.smoothGradField V x‖

        ≤C*(1+Real.log d.p)/d.p := by

  obtain ⟨P₀,D₀,hP₀,hD₀,hBase⟩:=actual_projected_canonical_circle_gradient

    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk (by linarith) hρ hH hK hinside hsep

  obtain ⟨P₁,D₁,hP₁,hD₁,hCorr⟩:=actual_nonlinear_normalized_circle_gradient

    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep

    hσ hσ2 hη hη1 hηm hχb hχ hnear hM hCc

  refine ⟨P₀+P₁,D₀+D₁,by positivity,by positivity,?_⟩

  intro d hd z c a F hs hz hc i θ x U V u v

  have hp:0 < d.p:=by linarith [d.hp]

  have ha:0 ≤ a:=(Real.rpow_pos_of_pos (Real.exp_pos _) _).le

  have hzs:‖z.1‖+‖z.2‖ ≤ max (2*M) Cc*a:=by

    have hsum:‖z.1‖+‖z.2‖ ≤ 2*M*a:=by

      have :=norm_fst_le z

      have :=norm_snd_le z

      linarith

    exact hsum.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ha)

  have hcs:(∑j,|c j|) ≤ max (2*M) Cc*a/d.p:=

    hc.trans (div_le_div_of_nonneg_right

      (mul_le_mul_of_nonneg_right (le_max_right _ _) ha) hp.le)

  let correction:=closedSolutionCorrection d hχ.continuous z c hs hzs hcs

  have hx:x∈Ω:=by

    apply hinside d.ξ d.hξ i

    simp only [x,mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,

      circleNormal_norm,mul_one,abs_of_pos (by positivity : 0 < 3*ρ)]

    linarith

  have hφ:ContDiffAt ℝ 1 (closedDatumExtension z.1:E→ℝ) x:=

    ((correction.hφ.mono subset_closure) x hx).contDiffAt (hΩ.mem_nhds hx)

  have hψ:ContDiffAt ℝ 1 (closedDatumExtension z.2:E→ℝ) x:=

    ((correction.hψ.mono subset_closure) x hx).contDiffAt (hΩ.mem_nhds hx)

  obtain ⟨hu,hv,hU,hV,hBaseBound⟩:=hBase d (by linarith) i θ

  obtain ⟨huc,heU⟩:=normalized_add_gradient_bound (g:=U) hp.le hu hφ

  obtain ⟨hvc,heV⟩:=normalized_add_gradient_bound (g:=V) hp.le hv hψ

  have hcor:=hCorr d (by linarith) z c hs hz hc i θ

  have hsmall:D₁/d.p ≤ D₁*(1+Real.log d.p)/d.p:=by

    apply div_le_div_of_nonneg_right _ hp.le

    have :=Real.log_nonneg d.hp.le

    nlinarith

  refine ⟨huc,hvc,hU,hV,?_⟩

  change ‖DeGiorgi.smoothGradField u x-DeGiorgi.smoothGradField U x‖ ≤ _ at heU

  change ‖DeGiorgi.smoothGradField v x-DeGiorgi.smoothGradField V x‖ ≤ _ at heV

  change ‖DeGiorgi.smoothGradField (fun y=>d.p*d.sumU y) x-DeGiorgi.smoothGradField U x‖+

    ‖DeGiorgi.smoothGradField (fun y=>d.p*d.sumV y) x-DeGiorgi.smoothGradField V x‖ ≤ _ at hBaseBound

  change d.p*(‖fderiv ℝ (closedDatumExtension z.1:E→ℝ) x‖+

    ‖fderiv ℝ (closedDatumExtension z.2:E→ℝ) x‖) ≤ _ at hcor

  calc

    _ ≤ D₀*(1+Real.log d.p)/d.p+D₁/d.p := by linarith

    _ ≤ D₀*(1+Real.log d.p)/d.p+D₁*(1+Real.log d.p)/d.p:=add_le_add le_rfl hsmall

    _ = _ := by ring



end PlanarArxiv.Construction

