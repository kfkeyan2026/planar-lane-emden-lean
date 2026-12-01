import SharpActualPrescribedLift
import PaperSharpEquationBridge
import PaperNonlinearActualSecondBound
import PaperNonlinearClosedBackground
import PaperSharpActualMomentLift

import SharpFiniteLiftAlgebra

import PaperSharpActualLiftWeight

import SharpLiftLaplacianWeight

import PaperSharpActualPotentialDifference

import PaperNonlinearActualPotentialWeight



set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 6000000

noncomputable section

open Set Metric

open scoped BigOperators BoundedContinuousFunction ContDiff

open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.SharpInverse
open scoped NNReal
namespace PlanarArxiv.Construction

open LinearInverse Residual ProjectedLinear ProjectionCell Geometric Matching MatchingGreen

  NonlinearFixedPoint ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge

local notation "E" => EuclideanSpace ℝ (Fin 2)



theorem actual_prescribed_lift_uniform {N:ℕ} {Ω:Set E}

    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)

    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)

    {k₀ k₁ m l u ρ H Cg Cr σ η M:ℝ}

    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)

    (hm:2 < m) (hσ:0 ≤ σ) (hσm:2+σ ≤ m) (hρ:0 < ρ) (hH:0 ≤ H)

    (hCg:0 ≤ Cg) (hCr:0 ≤ Cr) (hη:0 < η) (hM:0 < M)

    {K:Set (Fin N→E)} (hK:IsCompact K)

    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)

    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))

    {χ:ℝ→ℝ} (hχ:Continuous χ) (hone:∀s,0 ≤ s→s ≤ ρ→χ s=1)

    (hcut:∀s,3*ρ ≤ s→χ s=0) :

    ∃P C:ℝ,0 < P ∧ 0 < C ∧

      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p→

      ∀z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),

      ‖z‖ ≤ M*(Real.exp (-(d.p*concentrationRate d.κ)))^η→∀r:Fin N×Fin 2→ℝ,

      let v:=finiteLift (actualMomentLift d) r

      let Fu:=fun x=>-Laplacian.laplacian v x-d.sharpPotentialU z x*v x

      let Fv:=fun x=>-Laplacian.laplacian v x-d.sharpPotentialV z x*v x

      let w:=residualWeight σ

        (fun j=>Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1))) d.ξ

      ContDiff ℝ 2 v ∧ HasCompactSupport v ∧ tsupport v⊆Ω ∧

      ContinuousOn Fu (closure Ω) ∧ ContinuousOn Fv (closure Ω) ∧

      d.SharpSolution z χ Fu Fv v v 0 r ∧

      (∀x:E,|v x|+|v x| ≤ C*(∑j,|r j|)) ∧

      starGauge Ω w Fu+starGauge Ω w Fv ≤ C*(∑j,|r j|):=by

  classical

  obtain ⟨P₁,A,hP₁,hA,hMoment⟩:=actual_prescribed_moment_lifts

    (hΩ:=hΩ) (hb:=hb) (hgraph:=hgraph) (H:=H) (Cg:=Cg) (Cr:=Cr) (m:=m)

    hk₀ hk hρ hone hcut hinside hsep

  obtain ⟨P₂,B,hP₂,hB,hWeight⟩:=actual_sharp_moment_lift_weight

    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hσ hσm hρ hH hCg hCr hη hM hK hinside

  refine ⟨P₁+P₂,A+2*B,by positivity,by positivity,?_⟩

  intro d hp z hz r v Fu Fv w

  obtain ⟨hprop,hmom⟩:=hMoment d (by linarith)

  have hV:∀j,ContDiff ℝ 2 (actualMomentLift d j):=fun j=>

    (hprop j).1.of_le (show (2:ℕ∞ω)≤∞ from WithTop.coe_le_coe.mpr le_top)

  have hc:∀j,HasCompactSupport (actualMomentLift d j):=fun j=>(hprop j).2.1

  have hs:∀j,tsupport (actualMomentLift d j)⊆Ω:=fun j=>(hprop j).2.2.1

  have hv:ContDiff ℝ 2 v:=finiteLift_contDiff hV r

  obtain ⟨hvc,hvs⟩:=finiteLift_support hc r

  have hvΩ:tsupport v⊆Ω:=hvs.trans (iUnion_subset hs)

  have hLap:Continuous (Laplacian.laplacian v):=

    continuous_iff_continuousAt.mpr (fun _=>hv.contDiffAt.continuousAt_laplacian)

  have hFu:ContinuousOn Fu (closure Ω):=hLap.neg.continuousOn.sub

    ((d.sharpPotentialU_continuous z).mul hv.continuous.continuousOn)

  have hFv:ContinuousOn Fv (closure Ω):=hLap.neg.continuousOn.sub

    ((d.sharpPotentialV_continuous z).mul hv.continuous.continuousOn)

  have hQ:∀i,Continuous (d.testingWeight χ i):=fun _=>translationTestingWeight_continuous hχ _ _ _

  have hsol:=finiteLift_prescribed_solution hΩ hb (d.sharpPotentialU z) (d.sharpPotentialV z)

    (d.testingWeight χ) hQ hV hc hs hmom r

  have hrs:0 ≤ ∑j,|r j|:=Finset.sum_nonneg (fun _ _=>abs_nonneg _)

  refine ⟨hv,hvc,hvΩ,hFu,hFv,hsol,?_,?_⟩

  · intro x

    have hh:=weighted_pair_finite_sum r (fun j=>actualMomentLift d j x)

      (fun j=>actualMomentLift d j x) (C:=A) (w:=1)

      (fun j=>by simpa only [mul_one] using (hprop j).2.2.2.2.2 x)

    simp only [mul_one] at hh

    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith : A ≤ A+2*B) hrs)

  · have hw:∀x,0 < w x:=fun x=>zero_lt_one.trans_le

      (residualWeight_bounds σ _ d.ξ (fun _=>Real.exp_pos _) x).1

    have hbnd:∀x∈Ω,|Fu x|+|Fv x| ≤ (B*(∑j,|r j|))*w x:=by

      intro x hx

      change |-Laplacian.laplacian (finiteLift (actualMomentLift d) r) x-

          d.sharpPotentialU z x*finiteLift (actualMomentLift d) r x|+

        |-Laplacian.laplacian (finiteLift (actualMomentLift d) r) x-

          d.sharpPotentialV z x*finiteLift (actualMomentLift d) r x| ≤ _

      rw [finiteLift_operator hV,finiteLift_operator hV]

      exact weighted_pair_finite_sum r _ _ (fun j=>(hWeight d (by linarith) z hz j).1 x hx)

    have hh:=(paired_starGauge_bound (mul_nonneg hB.le hrs) (fun x _=>hw x)

      (fun x hx=>(div_le_iff₀ (hw x)).2 (hbnd x hx))).2.2

    have hn:=mul_nonneg hA.le hrs

    nlinarith only [hh,hn]



end PlanarArxiv.Construction

