import SharpActualZeroMomentInverse
import PaperNonlinearActualSecondBound
import PaperNonlinearClosedBackground
import SharpWeightedNeumann

import PaperSharpPotentialMultiplier

import PaperNonlinearActualInverseMap



set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 10000000

noncomputable section

open Set Filter Metric RadialShooting

open scoped Topology BigOperators BoundedContinuousFunction

open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.SharpInverse
open scoped NNReal
namespace PlanarArxiv.Construction

open NonlinearFixedPoint ProjectedLinear ProjectionCell Residual Geometric Matching MatchingGreen

  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge LinearInverse

local notation "E" => EuclideanSpace ℝ (Fin 2)



/-- A genuine Neumann inverse on the same actual background and with the

same original multipliers. The original all-H01 solution is supplied for

the literal shifted datum f + (A-sharp-A, B-sharp-B) coupled with U f.

The shift is internally proved small; no sharpened inverse is assumed. -/

theorem actual_sharp_zero_moment_inverse {N:ℕ} {Ω:Set E}

    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)

    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)

    {k₀ k₁ m l r ρ H Cg Cr σ η M:ℝ}

    (hJ:ExpansionParameterInterval k₀ k₁ m l r) (hk₀:0<k₀) (hk:k₀≤k₁)

    (hm : 2+σ < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr)

    {K:Set (Fin N→E)} (hK:IsCompact K)

    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)

    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))

    (hσ:0<σ) (hσ2:σ≤2) (hη:0<η) (hη1:η<1) (hηm : η < m-2) (hM:0<M)

    {χ:ℝ→ℝ} (hχb:∀s,|χ s|≤1) (hχ:ContDiff ℝ 2 χ)

    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1) (hcut:∀s,3*ρ ≤ s → χ s=0) :

    ∃P C:ℝ,0<P ∧ 0<C ∧

      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,

      P≤d.p → ∀z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),

      ‖z‖≤M*(Real.exp (-(d.p*concentrationRate d.κ)))^η →

      ∃U:((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) →L[ℝ]

        ((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)),

      ∃J:((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) →L[ℝ]

        (((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))×(Fin N×Fin 2→ℝ)),

      ∀f:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),

        let w:=residualWeight σ

          (fun j=>Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1))) d.ξ

        let F:=f+d.sharpDifferenceOperator z (U f)

        let u:=closedDatumExtension (U f).1

        let v:=closedDatumExtension (U f).2

        (J f).1=U f ∧ d.Solution χ (closedDatumExtension F.1) (closedDatumExtension F.2) u v (J f).2 ∧

        ContDiffOn ℝ 1 u (closure Ω) ∧ ContDiffOn ℝ 1 v (closure Ω) ∧

        EqOn u (fun _=>0) (frontier Ω) ∧ EqOn v (fun _=>0) (frontier Ω) ∧

        ‖(U f).1‖+‖(U f).2‖≤C*d.p*pairWeightedSize w f ∧

        (∑j,|(J f).2 j|)≤C*pairWeightedSize w f ∧

        ∀v':(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),∀c',

          d.Solution χ

            (closedDatumExtension (f+d.sharpDifferenceOperator z v').1)

            (closedDatumExtension (f+d.sharpDifferenceOperator z v').2)

            (closedDatumExtension v'.1) (closedDatumExtension v'.2) c' →

          v'=U f ∧ c'=(J f).2 := by

  obtain ⟨P₁,A,hP₁,hA,hInverse⟩:=actual_closed_inverse_weighted_bound hΩ hb hgraph hholder hα₀ hα₀1

    hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep hσ hσ2 hη hη1 hηm hχb hχ hnear hcut

  obtain ⟨P₂,D,hP₂,hD,hDifference⟩:=actual_sharp_potential_difference hΩ hb hgraph hholder hα₀ hα₀1

    hJ hk₀ hk (by linarith) hm.le hρ hH hCg hCr hη hM hK hinside

  obtain ⟨P₃,hP₃,hSmall⟩:=actual_concentration_contraction_threshold

    (M:=1) (D:=4*A*(D+1)) (C₀:=1) hk₀ hk hη (by norm_num) (by positivity) (by norm_num)

  refine ⟨max (max P₁ P₂) P₃,4*A+1,hP₁.trans_le ((le_max_left _ _).trans (le_max_left _ _)),

    by positivity,?_⟩

  intro d hdp z hz

  have hp₁:P₁≤d.p:=(le_max_left _ _).trans ((le_max_left _ _).trans hdp)

  have hp₂:P₂≤d.p:=(le_max_right _ _).trans ((le_max_left _ _).trans hdp)

  have hp₃:P₃≤d.p:=(le_max_right _ _).trans hdp

  obtain ⟨S,L,hLdef,hS⟩:=hInverse d hp₁

  let a:ℝ:=(Real.exp (-(d.p*concentrationRate d.κ)))^η

  let w:=residualWeight σ (fun j=>Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1))) d.ξ

  let W:=fun f:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)=>pairWeightedSize w f

  have ha:0<a:=Real.rpow_pos_of_pos (Real.exp_pos _) _

  have hp:1≤d.p:=d.hp.le

  have hp0:0<d.p:=by linarith [d.hp]

  have hw:∀x∈Ω,1≤w x:=fun x _=>(residualWeight_bounds σ _ _ (fun _=>Real.exp_pos _) x).1

  have hDp:= (hDifference d hp₂ z hz).1

  have hSmall':4*A*(D+1)*d.p^2*a≤1/2:=(hSmall d.p d.κ hp₃ d.hκ).2.2

  have hsmall:(A*d.p)*(2*D*d.p*a)≤1/2:=by

    nlinarith [mul_nonneg (show 0≤A*d.p^2*a by positivity) (show 0≤D+2 by positivity)]

  have hfactor:1+2*(A*d.p)*(2*D*d.p*a+2*a)≤2:=by

    have hpa:d.p*a≤d.p^2*a:=by nlinarith [mul_nonneg (show 0≤d.p-1 by linarith) (show 0≤d.p*a by positivity)]

    nlinarith [mul_le_mul_of_nonneg_left hpa hA.le]

  have hL:∀f,‖L f‖≤(A*d.p)*W f:=by

    intro f

    rcases hS f with ⟨_,_,_,_,_,_,hn,_,_⟩

    exact hn

  have hDop:∀v,W (d.sharpDifferenceOperator z v)≤(2*D*d.p*a)*‖v‖:=by

    intro v

    have hh:=d.sharpDifferenceOperator_weighted z (show 0≤D*d.p*a by positivity)

      (fun x hx=>zero_lt_one.trans_le (hw x hx)) hDp v

    simpa only [W,mul_assoc] using hh

  have hc:∀f,(∑j,|(S f).2 j|)≤A*(W f+(2*a)*‖L f‖):=by

    intro f

    rcases hS f with ⟨_,_,_,_,_,_,_,hh,_⟩

    apply hh.trans

    have hs:=closed_pair_component_norms_le (L f)

    change A*(W f+a*(‖(L f).1‖+‖(L f).2‖))≤_

    nlinarith [mul_le_mul_of_nonneg_left hs (mul_nonneg hA.le ha.le)]

  obtain ⟨U,J,hJdef,hU⟩:=weighted_bordered_neumann_inverse W

    (fun c:Fin N×Fin 2→ℝ=>∑j,|c j|) S L (d.sharpDifferenceOperator z) hLdef

    (show 0≤A*d.p by positivity) hA.le (show 0≤2*D*d.p*a by positivity)

    (show 0≤2*a by positivity) (pairWeightedSize_add hb hw) hL hDop hc hsmall

  refine ⟨U,J,?_⟩

  intro f

  rcases hU f with ⟨hJf,he,hn,hc',hu⟩

  have hWF:0≤W f:=pairWeightedSize_nonneg hb hw f

  let F:=f+d.sharpDifferenceOperator z (U f)

  have hJF:J f=S F:=by rw [hJdef];rfl

  have hLF:L F=U f:=he.symm

  rcases hS F with ⟨hs,hcu,hcv,hzu,hzv,_,_,_,hunique⟩

  rw [hLF] at hs hcu hcv hzu hzv hunique

  rw [← hJF] at hs hunique

  refine ⟨hJf,hs,hcu,hcv,hzu,hzv,?_,?_,?_⟩

  · have hh:=closed_pair_component_norms_le (U f)

    change _≤(4*A+1)*d.p*W f

    nlinarith [mul_nonneg hp0.le hWF]

  · change _≤(4*A+1)*W f

    calc

      _≤A*(1+2*(A*d.p)*(2*D*d.p*a+2*a))*W f:=hc'

      _≤A*2*W f:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfactor hA.le) hWF

      _≤(4*A+1)*W f:=mul_le_mul_of_nonneg_right (by linarith) hWF

  · intro v' c' hv'

    let F':=f+d.sharpDifferenceOperator z v'

    rcases hS F' with ⟨_,_,_,_,_,_,_,_,hun⟩

    obtain ⟨h1,h2,hc1⟩:=hun (closedDatumExtension v'.1) (closedDatumExtension v'.2) c' hv'

    have hvL:v'=L F':=by

      apply Prod.ext

      · apply BoundedContinuousFunction.ext

        intro x

        simpa only [closedDatumExtension_apply _ x x.property] using h1 x.property

      · apply BoundedContinuousFunction.ext

        intro x

        simpa only [closedDatumExtension_apply _ x x.property] using h2 x.property

    have hvU:v'=U f:=hu v' hvL

    refine ⟨hvU,?_⟩

    have hFF:F'=F:=by dsimp only [F',F];rw [hvU]

    rw [hFF,← hJF] at hc1

    exact hc1



end PlanarArxiv.Construction

