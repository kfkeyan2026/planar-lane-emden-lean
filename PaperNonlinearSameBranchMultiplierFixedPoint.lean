import PaperActualContinuousMultiplier
import PaperNonlinearSameBranchC1FixedPoint
import NonlinearMultiplierSmallness
import PaperCoupledC1Continuity
import NonlinearFixedPointMapContinuity
import PaperNonlinearActualFixedPoint
import NonlinearMapContraction
import NonlinearRescaledContinuity
import PaperActualParameterOperator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.ProjectedLinear RadialPower.NonlinearFixedPoint
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
open Set Filter Metric
open scoped Topology BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open Residual ProjectedLinear LinearInverse ProjectionCell Geometric Matching MatchingGreen
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- All continuity and fixed-point statements hold for the same S,z,c,
including the actual shared multiplier bound C*epsilon^eta/p. The source
size and multiplier absorption are derived from their genuine estimates. -/
theorem actual_same_branch_nonlinear_fixed_points_with_multipliers {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ H Cg Cr σ η:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2+σ < m) (hρ:0 < ρ) (hH:0 ≤ H) (hCg:0 ≤ Cg) (hCr:0 ≤ Cr)
    {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0 < σ) (hσ2:σ ≤ 2) (hη:0 < η) (hη1:η < 1) (hηm:η ≤ m-2-σ)
    {χ:ℝ→ℝ} (hχb:∀s,|χ s| ≤ 1) (hχ:ContDiff ℝ 2 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1) (hcut:∀s,3*ρ ≤ s → χ s=0) :
    ∃P M C:ℝ,0 < P ∧ 0 < M ∧ 0 < C ∧ ∀p:ℝ,P ≤ p →
      ∀d:(Icc k₀ k₁ × K) → ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,
      (∀t,(d t).p=p) → (∀t,(d t).κ=t.1) → (∀t,(d t).ξ=t.2) →
      (∀t,‖(d t).z-leadingConfiguration t.1 (canonicalRobin hΩ hb hgraph)
        (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) t.2‖ ≤ 1) →
      ∃S:(Icc k₀ k₁ × K) → ((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) →L[ℝ]
        (((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))×(Fin N×Fin 2→ℝ)),
      ∃z:(Icc k₀ k₁ × K) → (closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),
      ∃c:(Icc k₀ k₁ × K) → (Fin N×Fin 2→ℝ),
      Continuous S ∧ Continuous z ∧ Continuous c ∧ (∀t,
        let a:=(Real.exp (-((d t).p*concentrationRate (d t).κ)))^η
        let F:=-(d t).closedResidual+closedNonlinearPair hb (d t).p ((d t).κ*(d t).p)
          (d t).hp (d t).hq (d t).closedV (d t).closedU (z t)
        ‖z t‖ ≤ M*a ∧ ‖(z t).1‖+‖(z t).2‖ ≤ 2*M*a ∧ 2*M*a ≤ 1/(d t).p ∧
        (S t F).1=z t ∧ (S t F).2=c t ∧
        (d t).Solution χ (closedDatumExtension F.1) (closedDatumExtension F.2)
          (closedDatumExtension (z t).1) (closedDatumExtension (z t).2) (c t) ∧
        (∑j,|c t j|) ≤ C*a/(d t).p ∧
        ∀z',‖z'‖ ≤ M*a →
          (S t (-(d t).closedResidual+closedNonlinearPair hb (d t).p ((d t).κ*(d t).p)
            (d t).hp (d t).hq (d t).closedV (d t).closedU z')).1=z' → z'=z t) ∧ ∀t₀:Icc k₀ k₁ × K,
      (∀t,ContDiffOn ℝ 1 (closedDatumExtension (z t).1) (closure Ω) ∧
        ContDiffOn ℝ 1 (closedDatumExtension (z t).2) (closure Ω)) ∧
      ∀ε>0,∀ᶠt in 𝓝 t₀,∀x∈closure Ω,
        |closedDatumExtension (z t).1 x-closedDatumExtension (z t₀).1 x|+
        ‖fderivWithin ℝ (closedDatumExtension (z t).1) (closure Ω) x-
          fderivWithin ℝ (closedDatumExtension (z t₀).1) (closure Ω) x‖+
        (|closedDatumExtension (z t).2 x-closedDatumExtension (z t₀).2 x|+
        ‖fderivWithin ℝ (closedDatumExtension (z t).2) (closure Ω) x-
          fderivWithin ℝ (closedDatumExtension (z t₀).2) (closure Ω) x‖)<ε := by
  classical
  have hm2:2 < m:=by linarith
  have hηm':η < m-2:=by linarith
  obtain ⟨PF,M,hPF,hM,hFix⟩:=actual_same_branch_nonlinear_fixed_points_C1 hΩ hb hgraph hholder hα₀ hα₀1
    hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep hσ hσ2 hη hη1 hηm hχb hχ hnear hcut
  obtain ⟨PL,CC,hPL,hCC,hCoef⟩:=actual_continuous_multiplier_bound hΩ hb hgraph
    hJ hk₀ hk hm2 hρ hH hCg hCr hinside hsep hσ hη hη1 hηm' hχ hnear hχb hcut
  obtain ⟨PN,CN,hPN,hCN,hNon⟩:=actual_nonlinear_remainder_bounds (C₀:=1)
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm2 hm.le hρ hH hCg hCr (by norm_num) hK hinside
  obtain ⟨PR,CR,hPR,hCR,hRes⟩:=uniform_actual_residual_bound
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm2 hσ.le hη hη1 hηm hρ hH hCg hCr hK hinside hsep
  obtain ⟨PC,C,hPC,hC,hMul⟩:=uniform_nonlinear_multiplier_smallness
    hk₀ hk hη hCR.le hCN.le hM.le hCC.le
  refine ⟨PF+PL+PN+PR+PC,M,C,by positivity,hM,hC,?_⟩
  intro p hp d hdp hdk hdx htube
  have hpF:PF ≤ p:=by linarith
  have hpL:PL ≤ p:=by linarith
  have hpN:PN ≤ p:=by linarith
  have hpR:PR ≤ p:=by linarith
  have hpC:PC ≤ p:=by linarith
  obtain ⟨S,z,c,hSc,hzc,hcc,hpoint,hC1⟩:=hFix p hpF d hdp hdk hdx htube
  refine ⟨S,z,c,hSc,hzc,hcc,?_,hC1⟩
  intro t
  let dt:=d t
  let a:ℝ:=(Real.exp (-(dt.p*concentrationRate dt.κ)))^η
  let F:= -dt.closedResidual+closedNonlinearPair hb dt.p (dt.κ*dt.p) dt.hp dt.hq
    dt.closedV dt.closedU (z t)
  let w:E→ℝ:=residualWeight σ (fun j=>Real.exp (-(dt.p*concentrationRate dt.κ+(dt.z j).1))) dt.ξ
  obtain ⟨hz,hzsum,hrad,hfix,hceq,hsol,hunique⟩:=hpoint t
  have hNL:NonlinearRemainderEstimates Ω w (closedDatumExtension dt.closedV)
      (closedDatumExtension dt.closedU) dt.p (dt.κ*dt.p) CN 1:=
    dt.nonlinear_closed_estimates (hNon dt (by simpa only [dt,hdp t] using hpN)).2.2
  have hR:pairWeightedSize w dt.closedResidual ≤ CR*a/dt.p := by
    rw [dt.closedResidual_size]
    exact ((hRes dt.p dt.κ (by simpa only [dt,hdp t] using hpR) dt.hκ).2.2
      dt.hp dt.hq dt.ξ dt.hξ dt.z dt.hz dt.RU dt.RV dt.hspec dt.hmatch
      (fun i x hx=>⟨dt.herr i x hx,dt.hrem i x hx⟩)).2.2
  have ha:0 < a:=Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hw:∀x∈Ω,1 ≤ w x:=fun x _=>(residualWeight_bounds σ _ dt.ξ (fun _=>Real.exp_pos _) x).1
  have hforce:pairWeightedSize w F ≤ CR*a/dt.p+4*CN*dt.p*M^2*a^2 := by
    have hh:=closed_nonlinear_total_forcing hb hw dt.hp dt.hq hCN.le dt.closedV dt.closedU hNL
      (mul_pos hM ha) (by simpa only [mul_assoc] using hrad) dt.closedResidual (z t) hR hz
    simpa only [mul_pow,mul_assoc] using hh
  have hcoef:(∑j,|c t j|) ≤ CC*(pairWeightedSize w F+a*(‖(z t).1‖+‖(z t).2‖)) := by
    have hh:=hCoef dt (by simpa only [dt,hdp t] using hpL)
      (closedDatumExtension F.1) (closedDatumExtension F.2)
      (closedDatumExtension (z t).1) (closedDatumExtension (z t).2) (c t)
      (closedDatumExtension F.1).continuous.continuousOn
      (closedDatumExtension F.2).continuous.continuousOn hsol
    have hpair:pairSupremum Ω (closedDatumExtension (z t).1) (closedDatumExtension (z t).2) ≤
        ‖(z t).1‖+‖(z t).2‖ := by
      simpa only [closedDatum_starGauge_one hb] using pairSupremum_le_component_suprema hb
        (closedDatumExtension (z t).1).continuous.continuousOn
        (closedDatumExtension (z t).2).continuous.continuousOn
    apply hh.trans
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hpair ha.le)) hCC.le
  have hbound:(∑j,|c t j|) ≤ C*a/dt.p:=hMul dt.p dt.κ
    (by simpa only [dt,hdp t] using hpC) dt.hκ _ _ _ hforce hzsum hcoef
  exact ⟨hz,hzsum,hrad,hfix,hceq,hsol,hbound,hunique⟩

end PlanarArxiv.Construction
