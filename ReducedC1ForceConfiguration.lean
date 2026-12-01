import ReducedC1ForceJetMap
import ReducedC1MovingCircleEnergy
import ReducedC1CompactFDerivIntegral
import ReducedC1IntegralRegularity
import ReducedVectorPohozaev

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
namespace RadialPower.ReducedC1

theorem compact_interval_parameter_frechet_contDiffOn
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {U : Set X} (hU : IsOpen U) {a b : ℝ} (hab : a≤b)
    (F : X → ℝ → Y) (DF : X → ℝ → X →L[ℝ] Y)
    (hF : ContinuousOn (fun z : X×ℝ => F z.1 z.2) (U ×ˢ Icc a b))
    (hDF : ContinuousOn (fun z : X×ℝ => DF z.1 z.2) (U ×ˢ Icc a b))
    (hd : ∀ t∈U,∀ θ∈Icc a b,HasFDerivAt (fun s => F s θ) (DF t θ) t) :
    ContDiffOn ℝ 1 (fun t => ∫ θ in a..b,F t θ) U := by
  have hderiv t (ht : t∈U) := compact_interval_parameter_hasFDerivAt hU ht hab F DF hF hDF hd
  change ContDiffOn ℝ ((0 : WithTop ℕ∞)+1) _ U
  apply (contDiffOn_succ_iff_fderiv_of_isOpen hU).mpr
  refine ⟨fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt,by simp,?_⟩
  apply contDiffOn_zero.mpr
  apply (compact_interval_integral_continuousOn hab DF hDF).congr
  intro t ht
  exact (hderiv t ht).fderiv

end RadialPower.ReducedC1

namespace RadialPower.ReducedEquations
open RadialPower.ReducedC1
local notation "E" => EuclideanSpace ℝ (Fin 2)

def actualForceCircleJet {X : Type*} (ξ : X → E) (R : ℝ) (u v : X → E → ℝ)
    (t : X) (θ : ℝ) : ForceCircleJet :=
  ((u t (ξ t+R • circleNormal θ),v t (ξ t+R • circleNormal θ)),
    (DeGiorgi.smoothGradField (u t) (ξ t+R • circleNormal θ),
      DeGiorgi.smoothGradField (v t) (ξ t+R • circleNormal θ)))

def nonlinearForceDifferential {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p q R : ℝ) (F : X → ℝ → ForceCircleJet) (DF : X → ℝ → X →L[ℝ] ForceCircleJet)
    (t : X) : X →L[ℝ] E :=
  R • ∫ θ in -Real.pi..Real.pi,
    forceJetParameterDerivative p q (F t θ) (DF t θ) (circleNormal θ)

/-- Genuine configuration C1 of the literal nonlinear force. The four
circle fields and their four Fréchet derivatives are bundled as a value
jet and a linear-map jet; all eight fields are jointly continuous.
No regularity of the force integral itself is an assumption. -/
theorem nonlinearForce_configuration_contDiffOn {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    {S : Set X} (hS : IsOpen S) {p q : ℝ} (hp : 0<p) (hq : 0<q)
    (R : ℝ) (ξ : X → E) (u v : X → E → ℝ)
    (DF : X → ℝ → X →L[ℝ] ForceCircleJet)
    (hF : ContinuousOn (fun z : X×ℝ => actualForceCircleJet ξ R u v z.1 z.2)
      (S ×ˢ Icc (-Real.pi) Real.pi))
    (hDF : ContinuousOn (fun z : X×ℝ => DF z.1 z.2) (S ×ˢ Icc (-Real.pi) Real.pi))
    (hd : ∀ t∈S,∀ θ∈Icc (-Real.pi) Real.pi,
      HasFDerivAt (fun s => actualForceCircleJet ξ R u v s θ) (DF t θ) t) :
    ContDiffOn ℝ 1 (fun t => nonlinearForce p q (u t) (v t) (ξ t) R) S ∧
    ∀ t∈S,HasFDerivAt (fun s => nonlinearForce p q (u s) (v s) (ξ s) R)
      (nonlinearForceDifferential p q R (actualForceCircleJet ξ R u v) DF t) t := by
  let F := actualForceCircleJet ξ R u v
  let A := fun t θ => forceJetMap p q (F t θ,circleNormal θ)
  let DA := fun t θ => forceJetParameterDerivative p q (F t θ) (DF t θ) (circleNormal θ)
  have hn : ContinuousOn (fun z : X×ℝ => circleNormal z.2) (S ×ˢ Icc (-Real.pi) Real.pi) :=
    (circleNormal_continuous.comp continuous_snd).continuousOn
  have hA : ContinuousOn (fun z : X×ℝ => A z.1 z.2) (S ×ˢ Icc (-Real.pi) Real.pi) :=
    (forceJetMap_contDiff_one hp hq).continuous.comp_continuousOn (hF.prodMk hn)
  have hDA : ContinuousOn (fun z : X×ℝ => DA z.1 z.2) (S ×ˢ Icc (-Real.pi) Real.pi) :=
    forceJetParameterDerivative_continuousOn hp hq hF hDF hn
  have hderiv t (ht : t∈S) θ (hθ : θ∈Icc (-Real.pi) Real.pi) :
      HasFDerivAt (fun s => A s θ) (DA t θ) t :=
    forceJetMap_parameter_hasFDerivAt hp hq (hd t ht θ hθ) (circleNormal θ)
  have hC := compact_interval_parameter_frechet_contDiffOn hS
    (by linarith [Real.pi_pos]) A DA hA hDA hderiv
  refine ⟨hC.const_smul R,?_⟩
  intro t ht
  exact (compact_interval_parameter_hasFDerivAt hS ht (by linarith [Real.pi_pos])
    A DA hA hDA hderiv).const_smul R

/-- The operator derivative acts by the explicit stress and energy first
variations in every direction; this is the interface for quantitative
mixed-gradient error estimates. -/
theorem nonlinearForceDifferential_apply {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {p q : ℝ} (hp : 0<p) (hq : 0<q)
    (R : ℝ) (F : ℝ → ForceCircleJet) (DF : ℝ → X →L[ℝ] ForceCircleJet)
    (hF : Continuous F) (hDF : Continuous DF) (v : X) :
    (R • ∫ θ in -Real.pi..Real.pi,
      forceJetParameterDerivative p q (F θ) (DF θ) (circleNormal θ)) v =
    circleStressFirstVariation R (fun θ => (F θ).2.1) (fun θ => (F θ).2.2)
      (fun θ => (DF θ v).2.1) (fun θ => (DF θ v).2.2)+
    circleEnergyFirstVariation R p q (fun θ => (F θ).1.1) (fun θ => (F θ).1.2)
      (fun θ => (DF θ v).1.1) (fun θ => (DF θ v).1.2) := by
  have hD : Continuous (fun θ => forceJetParameterDerivative p q (F θ) (DF θ) (circleNormal θ)) := by
    rw [←continuousOn_univ]
    exact forceJetParameterDerivative_continuousOn hp hq hF.continuousOn hDF.continuousOn
      circleNormal_continuous.continuousOn
  have hDa : Continuous (fun θ => DF θ v) := hDF.clm_apply continuous_const
  have hstress : Continuous (fun θ => crossStressFirstVariation (F θ).2.1 (F θ).2.2
      (DF θ v).2.1 (DF θ v).2.2 (circleNormal θ)) :=
    (crossStress_continuous hDa.snd.fst hF.snd.snd circleNormal_continuous).add
      (crossStress_continuous hF.snd.fst hDa.snd.snd circleNormal_continuous)
  have henergy : Continuous (fun θ =>
      ((max (F θ).1.1 0)^q*(DF θ v).1.1+(max (F θ).1.2 0)^p*(DF θ v).1.2) • circleNormal θ) :=
    ((((hF.fst.fst.max continuous_const).rpow_const (fun _ => Or.inr hq.le)).mul hDa.fst.fst).add
      (((hF.fst.snd.max continuous_const).rpow_const (fun _ => Or.inr hp.le)).mul hDa.fst.snd)).smul
      circleNormal_continuous
  rw [smul_apply,ContinuousLinearMap.intervalIntegral_apply (hD.intervalIntegrable _ _) v]
  simp_rw [forceJetParameterDerivative_apply hp hq]
  rw [intervalIntegral.integral_add (hstress.intervalIntegrable _ _) (henergy.intervalIntegrable _ _),smul_add]
  rfl

end RadialPower.ReducedEquations
