import PaperReducedCanonicalGreenSymmetry
import PaperConstructionMatching
import PaperNonlinearCorrectedClassical
import PaperReducedActualCircleValues

import ReducedScalarCircleEnergy

import ReducedCircleStability

import ReducedVectorPohozaev



set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 6000000

noncomputable section

open Set Filter Metric

open scoped Topology ContDiff BigOperators BoundedContinuousFunction

open PlanarArxiv.BoundaryGeometry.HolderGeometry
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.ReducedEquations RadialPower.NonlinearFixedPoint
open scoped NNReal
namespace PlanarArxiv.Construction

open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Geometric Matching

  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge

local notation "E" => EuclideanSpace ℝ (Fin 2)



theorem circleEnergyFlux_const_mul (ξ:E) (R a:ℝ) (F:E→ℝ) :

    circleEnergyFlux ξ R (fun x=>a*F x)=a • circleEnergyFlux ξ R F:=by

  unfold circleEnergyFlux

  simp_rw [mul_smul]

  rw [intervalIntegral.integral_smul,smul_smul,smul_smul,mul_comm R]



theorem actual_corrected_circle_energy_decay {N:ℕ} {Ω:Set E}

    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)

    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀ x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)

    {k₀ k₁ m l u ρ H Cg Cr η M:ℝ}

    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)

    (hm:2 < m) (hρ:0 < ρ) (hH:0 ≤ H) (hη:0 < η) (hM:0 < M)

    {K:Set (Fin N→E)} (hK:IsCompact K)

    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)

    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) :

    ∃P D:ℝ,0 < P ∧ 0 < D ∧

      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p→

      ∀z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),

      ‖z‖ ≤ M*(Real.exp (-(d.p*concentrationRate d.κ)))^η→

      ∀i:Fin N,

      ‖d.p^2 • circleEnergyFlux (d.ξ i) (3*ρ)

        (nonlinearEnergy d.p (d.κ*d.p)

          (fun y=>d.sumU y+closedDatumExtension z.1 y)

          (fun y=>d.sumV y+closedDatumExtension z.2 y))‖ ≤ D/d.p := by

  obtain ⟨P₀,B,hP₀,hB,hValues⟩:=actual_corrected_circle_values

    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hη hM hK hinside hsep

  obtain ⟨P₁,hP₁,hPower⟩:=scalar_circle_energy_uniform_decay hk₀ hB

  refine ⟨P₀+P₁,2*Real.pi*(3*ρ),by positivity,by positivity,?_⟩

  intro d hd z hz i

  have hpoint (θ:ℝ):

      |d.p^2*nonlinearEnergy d.p (d.κ*d.p)

        (fun y=>d.sumU y+closedDatumExtension z.1 y)

        (fun y=>d.sumV y+closedDatumExtension z.2 y)

        (d.ξ i+(3*ρ) • circleNormal θ)| ≤ 1/d.p:=by

    obtain ⟨hu,hv⟩:=hValues d (by linarith) z hz i θ

    have hh:=hPower d.p d.κ _ _ (by linarith) d.hκ.1 hu hv

    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]

    simpa only [nonlinearEnergy,add_comm] using hh

  have hh:=circleEnergyFlux_norm_le (ξ:=d.ξ i)

    (F:=fun x=>d.p^2*nonlinearEnergy d.p (d.κ*d.p)

      (fun y=>d.sumU y+closedDatumExtension z.1 y)

      (fun y=>d.sumV y+closedDatumExtension z.2 y) x)

    (by positivity : 0 ≤ 3*ρ) hpoint

  rw [circleEnergyFlux_const_mul] at hh

  exact hh.trans_eq (by ring)



end PlanarArxiv.Construction

