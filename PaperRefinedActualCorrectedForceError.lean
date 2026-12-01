import RefinedActualCorrectedForceError
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperRefinedActualBackgroundOperatorError
import ReducedCorrectedCircleJetError
import ReducedC1UniformLogRate
import CorrectionCircleNeighborhood

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ReducedEquations
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching MatchingGreen Geometric ProjectionCell LinearInverse ReducedC1
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge TransportCorrection
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual projected family and its correction are combined on the
original circles. The background bound comes from the matching and Poisson
data; gradient addition and both genuine configuration derivatives come
from physical joint C1 regularity. No force derivative or force convergence
is assumed. -/
theorem actual_exact_corrected_force_operator_error {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ:ℝ} (hJ:ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀:0<k₀) (hk:k₀≤k₁) (hm:2 < m) (hρ:0<ρ)
    {K:Set (Fin N→E)} (hK:IsCompact K) (hsub:K⊆admissibleConfigurations N Ω)
    (hinside:∀ξ∈K,∀j,ball (ξ j) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) :
    ∃P CB:ℝ,1<P ∧ 0<CB ∧ ∀p κ:ℝ,P≤p → κ∈Icc k₀ k₁ →
    ∀hp:1<p,∀hq:1<κ*p,∀U:Set (Fin N→E),IsOpen U → K⊆U →
    ∀z:(Fin N→E)→Fin N→ℝ×ℝ,ContDiffOn ℝ 1 z U →
    (∀β∈U,‖z β-leadingConfiguration κ (canonicalRobin hΩ hb hgraph)
      (fun x q=>canonicalGreen hΩ hb hgraph (x,q)) β‖≤1 ∧
      matchingSystem p κ (canonicalRobin hΩ hb hgraph)
        (fun x q=>canonicalGreen hΩ hb hgraph (x,q)) β (z β)=0) →
    ∀RU RV:(Fin N→E)→Fin N→E→ℝ,
    (∀β∈U,ActualProjectionSpec hΩ hb hgraph p κ hp hq β (z β) (RU β) (RV β)) →
    let PU:=fun β x=>∑j,matchedProjectionU hΩ hb hgraph p κ hp hq β (z β) (RU β) j x
    let PV:=fun β x=>∑j,matchedProjectionV hΩ hb hgraph p κ hp hq β (z β) (RV β) j x
    ∀φ ψ:(Fin N→E)→E→ℝ,
    (∀β∈U,∀x∈Ω,ContDiffAt ℝ 1 (physicalFullField PU PV) (β,x)) →
    (∀ξ∈K,∀x∈Ω,(∀j,15*ρ/16<‖x-ξ j‖) →
      ContDiffAt ℝ 1 (physicalFullField φ ψ) (ξ,x)) →
    ∀η Ac₀ Ac:ℝ,0≤Ac₀ → 0≤Ac →
    (∀ξ∈K,∀i:Fin N,∀θ:ℝ,
      let C:(Fin N→E)×ℝ→ForceCircleJet:=fun w=>
        actualForceCircleJet (fun β=>β i) (3*ρ) φ ψ w.1 w.2
      ‖p • C (ξ,θ)‖≤Ac₀*p*(Real.exp (-(p*concentrationRate κ)))^η) →
    (∀ξ∈K,∀i:Fin N,∀θ:ℝ,
      let C:(Fin N→E)×ℝ→ForceCircleJet:=fun w=>
        actualForceCircleJet (fun β=>β i) (3*ρ) φ ψ w.1 w.2
      ‖p • C (ξ,θ)‖+‖p • movingParameterDerivative C (ξ,θ)‖≤
        Ac*p^2*(Real.exp (-(p*concentrationRate κ)))^η) →
    ∀ξ∈K,∀i:Fin N,∀θ:ℝ,
    let F:(Fin N→E)×ℝ→ForceCircleJet:=fun w=>actualForceCircleJet (fun β=>β i) (3*ρ)
      (fun β x=>PU β x+φ β x) (fun β x=>PV β x+ψ β x) w.1 w.2
    let L:(Fin N→E)×ℝ→ForceCircleJet:=fun w=>weightedForceCircleJet hΩ hb hgraph ρ
      (fun β j=>exactOuterAlpha p κ (z β j).1 (z β j).2 hp hq)
      (fun β j=>exactOuterBeta p κ (z β j).1 (z β j).2 hp hq) i w.1 w.2
    ContDiffAt ℝ 1 F (ξ,θ) ∧
      HasFDerivAt (fun β=>F (β,θ)) (movingParameterDerivative F (ξ,θ)) ξ ∧
      ‖p • F (ξ,θ)-L (ξ,θ)‖≤(CB+Ac₀)*
        ((Real.exp (-(p*concentrationRate κ)))^(m-2)+p*(Real.exp (-(p*concentrationRate κ)))^η) ∧
      ‖p • movingParameterDerivative F (ξ,θ)-movingParameterDerivative L (ξ,θ)‖≤
        (CB+Ac)*((Real.exp (-(p*concentrationRate κ)))^(m-2)+p^2*(Real.exp (-(p*concentrationRate κ)))^η) := by
  obtain ⟨P,CB,hP,hCB,hback⟩:=actual_exact_background_force_operator_error hΩ hb hgraph hholder hα₀ hα₀1 hJ
    hk₀ hk hm hρ hK hsub hinside hsep
  refine ⟨P,CB,hP,hCB,?_⟩
  intro p κ hpP hκ hp hq U hU hKU z hz hmatch RU RV hspec PU PV φ ψ hB hC η Ac₀ Ac hAc₀ hAc hc₀ hc
    ξ hξ i θ F L
  have hξU:=hKU hξ
  have hnear:=Filter.eventually_of_mem (hU.mem_nhds hξU) (fun β hβ=>hmatch β hβ)
  have hspecnear:=Filter.eventually_of_mem (hU.mem_nhds hξU) (fun β hβ=>hspec β hβ)
  have hzDiff: DifferentiableAt ℝ z ξ:=(hz.contDiffAt (hU.mem_nhds hξU)).differentiableAt
    (by norm_num)
  let x:=ξ i+(3*ρ) • circleNormal θ
  have hann:|‖x-ξ i‖-3*ρ|<ρ/8 := by
    simp only [x,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,circleNormal_norm,
      mul_one,abs_of_pos (by positivity : 0<3*ρ),sub_self,abs_zero]
    positivity
  obtain ⟨hxball,hfar⟩:=integration_circle_neighborhood_geometry hρ ξ
    (hinside ξ hξ) (hsep ξ hξ) i hann
  have hx0:x∈ball x (ρ/8):=mem_ball_self (by positivity)
  have hxΩ:=hxball hx0
  have hxFar j:15*ρ/16<‖x-ξ j‖ :=
    lt_of_lt_of_le (by linarith : 15*ρ/16<2*ρ) ((hfar x hx0).2 j)
  have hbJoint:=hB ξ hξU x hxΩ
  have hcJoint:=hC ξ hξ x hxΩ hxFar
  let J:((Fin N→E)×ℝ)→((Fin N→E)×E):=fun w=>(w.1,w.1 i+(3*ρ) • circleNormal w.2)
  have hJC:ContDiff ℝ 1 J:=contDiff_fst.prodMk
    (((contDiff_apply ℝ E i).comp contDiff_fst).add
      ((circleNormal_contDiff.comp contDiff_snd).const_smul (3*ρ)))
  have hbCircle:=hbJoint.comp (ξ,θ) hJC.contDiffAt
  have hbackError:=hback p κ hpP hκ hp hq z ξ hξ hzDiff hnear RU RV hspecnear i θ hbCircle
  have htotal:=actual_corrected_circle_jet_error (fun β:Fin N→E=>β i) (3*ρ)
    PU PV φ ψ ξ θ (contDiff_apply ℝ E i).contDiffAt hbJoint hcJoint p
    (L (ξ,θ)) (movingParameterDerivative L (ξ,θ))
    (CB*(Real.exp (-(p*concentrationRate κ)))^(m-2))
    (Ac*p^2*(Real.exp (-(p*concentrationRate κ)))^η)
    hbackError.1 hbackError.2 (hc ξ hξ i θ)
  let epsm:=(Real.exp (-(p*concentrationRate κ)))^(m-2)
  let epsη:=(Real.exp (-(p*concentrationRate κ)))^η
  have hem:0≤epsm:=Real.rpow_nonneg (Real.exp_pos _).le _
  have heη:0≤epsη:=Real.rpow_nonneg (Real.exp_pos _).le _
  have hp0:0<p:=zero_lt_one.trans hp
  have hrate:CB*epsm+Ac*p^2*epsη≤(CB+Ac)*(epsm+p^2*epsη):=by
    nlinarith [mul_nonneg hCB.le (mul_nonneg (sq_nonneg p) heη),mul_nonneg hAc hem]
  have hvalue:‖p • F (ξ,θ)-L (ξ,θ)‖≤CB*epsm+Ac₀*p*epsη:=by
    have hadd:F (ξ,θ)=actualForceCircleJet (fun β:Fin N→E=>β i) (3*ρ) PU PV ξ θ+
        actualForceCircleJet (fun β:Fin N→E=>β i) (3*ρ) φ ψ ξ θ:=htotal.2.2.1
    calc
      _ = ‖(p • actualForceCircleJet (fun β:Fin N→E=>β i) (3*ρ) PU PV ξ θ-L (ξ,θ))+
          p • actualForceCircleJet (fun β:Fin N→E=>β i) (3*ρ) φ ψ ξ θ‖:=by
        rw [hadd,smul_add]
        congr 1
        abel
      _ ≤ ‖p • actualForceCircleJet (fun β:Fin N→E=>β i) (3*ρ) PU PV ξ θ-L (ξ,θ)‖+
          ‖p • actualForceCircleJet (fun β:Fin N→E=>β i) (3*ρ) φ ψ ξ θ‖:=norm_add_le _ _
      _ ≤ _:=add_le_add hbackError.1 (hc₀ ξ hξ i θ)
  have hrate₀:CB*epsm+Ac₀*p*epsη≤(CB+Ac₀)*(epsm+p*epsη):=by
    nlinarith [mul_nonneg hCB.le (mul_nonneg hp0.le heη),mul_nonneg hAc₀ hem]
  exact ⟨htotal.1,htotal.2.1,hvalue.trans hrate₀,htotal.2.2.2.2.2.trans hrate⟩

end PlanarArxiv.Construction
