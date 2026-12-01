import SharpActualLiftWeight
import PaperNonlinearActualSecondBound
import PaperNonlinearClosedBackground
import PaperSharpActualMomentLift

import SharpLiftLaplacianWeight

import PaperSharpActualPotentialDifference

import PaperNonlinearActualPotentialWeight



set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 6000000

noncomputable section

open Set Metric

open scoped BigOperators BoundedContinuousFunction

open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.SharpInverse
open scoped NNReal
namespace PlanarArxiv.Construction

open LinearInverse Residual ProjectedLinear ProjectionCell Geometric Matching MatchingGreen

  NonlinearFixedPoint ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge

local notation "E" => EuclideanSpace ℝ (Fin 2)



theorem actual_sharp_moment_lift_weight {N:ℕ} {Ω:Set E}

    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)

    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)

    {k₀ k₁ m l u ρ H Cg Cr σ η M:ℝ}

    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)

    (hm:2 < m) (hσ:0 ≤ σ) (hσm:2+σ ≤ m) (hρ:0 < ρ) (hH:0 ≤ H)

    (hCg:0 ≤ Cg) (hCr:0 ≤ Cr) (hη:0 < η) (hM:0 < M)

    {K:Set (Fin N→E)} (hK:IsCompact K)

    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω) :

    ∃P C:ℝ,0 < P ∧ 0 < C ∧

      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p→

      ∀z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),

      let a:=(Real.exp (-(d.p*concentrationRate d.κ)))^η

      let w:=residualWeight σ

        (fun j=>Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1))) d.ξ

      ‖z‖ ≤ M*a→∀j:Fin N×Fin 2,

      let v:=actualMomentLift d j

      let Fu:=fun x=>-Laplacian.laplacian v x-d.sharpPotentialU z x*v x

      let Fv:=fun x=>-Laplacian.laplacian v x-d.sharpPotentialV z x*v x

      (∀x∈Ω,|Fu x|+|Fv x| ≤ C*w x) ∧

        starGauge Ω w Fu+starGauge Ω w Fv ≤ 2*C := by

  obtain ⟨P₁,A,hP₁,hA,hpot⟩:=actual_background_potential_weight

    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hσm hρ hH hCg hCr hK hinside

  obtain ⟨P₂,B,hP₂,hB,hdiff⟩:=actual_sharp_potential_difference

    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hσm hρ hH hCg hCr hη hM hK hinside

  obtain ⟨P₃,hP₃,hsmall⟩:=actual_concentration_contraction_threshold

    (M:=1) (D:=0) (C₀:=1) hk₀ hk hη (by norm_num) (by norm_num) (by norm_num)

  obtain ⟨L,hL,hlap⟩:=momentLift_laplacian_weight hσ

  let C:ℝ:=2*L+(A+B)*momentNormalization⁻¹

  have hC:0 < C:=by dsimp [C]; have :=momentNormalization_pos; positivity

  refine ⟨P₁+P₂+P₃,C,by positivity,hC,?_⟩

  intro d hp z a w hz j v Fu Fv

  have hp₁:P₁ ≤ d.p:=by linarith

  have hp₂:P₂ ≤ d.p:=by linarith

  have hp₃:P₃ ≤ d.p:=by linarith

  have hp0:0 < d.p:=by linarith [d.hp]

  have hpa:d.p*a ≤ 1:=by

    have hh: a ≤ 1/d.p:=by simpa only [one_mul] using (hsmall d.p d.κ hp₃ d.hκ).2.1

    have hh':= (le_div_iff₀ hp0).mp hh

    nlinarith

  have hw:∀x,0 < w x:=fun x=>zero_lt_one.trans_le

    (residualWeight_bounds σ _ d.ξ (fun _=>Real.exp_pos _) x).1

  have hpoint:∀x∈Ω,|Fu x|+|Fv x| ≤ C*w x:=by

    intro x hx

    have hpt:=hpot d hp₁ x hx

    have hdf: |d.sharpPotentialU z x-d.potentialU x|+

        |d.sharpPotentialV z x-d.potentialV x| ≤ B*w x:=by

      have hh:=(hdiff d hp₂ z hz).1 x hx

      have hb:=mul_le_mul_of_nonneg_left hpa (mul_nonneg hB.le (hw x).le)

      change _ ≤ B*d.p*a*w x at hh

      nlinarith only [hh,hb]

    have ha:|d.sharpPotentialU z x| ≤ |d.sharpPotentialU z x-d.potentialU x|+d.potentialU x:=by

      have hh:=abs_add_le (d.sharpPotentialU z x-d.potentialU x) (d.potentialU x)

      simpa only [sub_add_cancel,abs_of_nonneg hpt.1] using hh

    have hb':|d.sharpPotentialV z x| ≤ |d.sharpPotentialV z x-d.potentialV x|+d.potentialV x:=by

      have hh:=abs_add_le (d.sharpPotentialV z x-d.potentialV x) (d.potentialV x)

      simpa only [sub_add_cancel,abs_of_nonneg hpt.2.1] using hh

    have hAB:|d.sharpPotentialU z x|+|d.sharpPotentialV z x| ≤ (A+B)*w x:=by

      have hh:=hpt.2.2

      change _ ≤ A*w x at hh

      nlinarith only [ha,hb',hh,hdf]

    have hval:|v x| ≤ momentNormalization⁻¹:=momentLift_bound _ _ _ _

    have hvlap:|Laplacian.laplacian v x| ≤ L*w x:=

      (hlap _ (Real.exp_pos _) _ _ _).trans

        (mul_le_mul_of_nonneg_left

          ((residualWeight_bounds σ (fun i=>Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1)))

            d.ξ (fun _=>Real.exp_pos _) x).2 j.1) hL.le)

    have hMul:|d.sharpPotentialU z x*v x|+|d.sharpPotentialV z x*v x| ≤

        (A+B)*momentNormalization⁻¹*w x:=by

      rw [abs_mul,abs_mul,←add_mul]

      have hh:=mul_le_mul hAB hval (abs_nonneg _)

        (mul_nonneg (add_pos hA hB).le (hw x).le)

      nlinarith only [hh]

    have h1:=norm_sub_le (-Laplacian.laplacian v x) (d.sharpPotentialU z x*v x)

    have h2:=norm_sub_le (-Laplacian.laplacian v x) (d.sharpPotentialV z x*v x)

    simp only [Real.norm_eq_abs,abs_neg] at h1 h2

    dsimp only [Fu,Fv,C]

    nlinarith only [h1,h2,hMul,hvlap]

  refine ⟨hpoint,?_⟩

  exact (paired_starGauge_bound hC.le (fun x _=>hw x) (fun x hx=>

    (div_le_iff₀ (hw x)).2 (hpoint x hx))).2.2



end PlanarArxiv.Construction

