import ReducedC1StressCalculus
import ReducedC1CircleEnergy

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter
open scoped Topology ContDiff RealInnerProductSpace
namespace RadialPower.ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Values of the two fields followed by their two actual spatial gradients. -/
abbrev ForceCircleJet := (ℝ×ℝ)×(E×E)

def forceJetMap (p q : ℝ) (z : ForceCircleJet×E) : E :=
  crossStress z.1.2.1 z.1.2.2 z.2+
    ((max z.1.1.1 0)^(q+1)/(q+1)+(max z.1.1.2 0)^(p+1)/(p+1)) • z.2

theorem forceJetMap_contDiff_one {p q : ℝ} (hp : 0<p) (hq : 0<q) :
    ContDiff ℝ 1 (forceJetMap p q) := by
  have hqpow := ProjectedLinear.max_rpow_contDiff_one (show 1<q+1 by linarith)
  have hppow := ProjectedLinear.max_rpow_contDiff_one (show 1<p+1 by linarith)
  have hU : ContDiff ℝ 1 (fun z : ForceCircleJet×E => (max z.1.1.1 0)^(q+1)) :=
    hqpow.comp contDiff_fst.fst.fst
  have hV : ContDiff ℝ 1 (fun z : ForceCircleJet×E => (max z.1.1.2 0)^(p+1)) :=
    hppow.comp contDiff_fst.fst.snd
  unfold forceJetMap crossStress
  exact ((((contDiff_fst.snd.snd.inner ℝ contDiff_snd).smul contDiff_fst.snd.fst).add
    ((contDiff_fst.snd.fst.inner ℝ contDiff_snd).smul contDiff_fst.snd.snd)).sub
    ((contDiff_fst.snd.fst.inner ℝ contDiff_fst.snd.snd).smul contDiff_snd)).add
    (((hU.div_const (q+1)).add (hV.div_const (p+1))).smul contDiff_snd)

/-- The normal component has zero parameter derivative after using the
fixed angular parametrization of the translated circle. -/
def forceJetParameterDerivative {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p q : ℝ) (a : ForceCircleJet) (D : X →L[ℝ] ForceCircleJet) (n : E) : X →L[ℝ] E :=
  (fderiv ℝ (forceJetMap p q) (a,n)).comp (D.prod 0)

theorem forceJetMap_parameter_hasFDerivAt {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {p q : ℝ} (hp : 0<p) (hq : 0<q)
    {F : X → ForceCircleJet} {D : X →L[ℝ] ForceCircleJet} {t : X}
    (hF : HasFDerivAt F D t) (n : E) :
    HasFDerivAt (fun s => forceJetMap p q (F s,n))
      (forceJetParameterDerivative p q (F t) D n) t :=
  ((forceJetMap_contDiff_one hp hq).contDiffAt.differentiableAt (by norm_num)).hasFDerivAt.comp t
    (hF.prodMk (hasFDerivAt_const n t))

theorem forceJetParameterDerivative_continuousOn {X T : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace T]
    {p q : ℝ} (hp : 0<p) (hq : 0<q) {U : Set T}
    {F : T → ForceCircleJet} {D : T → X →L[ℝ] ForceCircleJet} {n : T → E}
    (hF : ContinuousOn F U) (hD : ContinuousOn D U) (hn : ContinuousOn n U) :
    ContinuousOn (fun t => forceJetParameterDerivative p q (F t) (D t) (n t)) U := by
  have hj := (forceJetMap_contDiff_one hp hq).continuous_fderiv (by norm_num)
  have hdp : ContinuousOn (fun t => (D t).prod (0 : X →L[ℝ] E)) U := by
    change ContinuousOn (fun t => (ContinuousLinearMap.inl ℝ ForceCircleJet E).comp (D t)) U
    exact continuousOn_const.clm_comp hD
  exact (hj.comp_continuousOn (hF.prodMk hn)).clm_comp hdp

theorem forceJetParameterDerivative_apply {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {p q : ℝ} (hp : 0<p) (hq : 0<q)
    (a : ForceCircleJet) (D : X →L[ℝ] ForceCircleJet) (n : E) (v : X) :
    forceJetParameterDerivative p q a D n v =
      crossStressFirstVariation a.2.1 a.2.2 (D v).2.1 (D v).2.2 n+
      ((max a.1.1 0)^q*(D v).1.1+(max a.1.2 0)^p*(D v).1.2) • n := by
  have hline {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (a b : Y) :
      HasDerivAt (fun t : ℝ => a+t • b) b 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const b).const_add a
  have hU := hline a.1.1 (D v).1.1
  have hV := hline a.1.2 (D v).1.2
  have hA := hline a.2.1 (D v).2.1
  have hB := hline a.2.2 (D v).2.2
  have ht := ((hU.prodMk hV).prodMk (hA.prodMk hB)).prodMk (hasDerivAt_const (0:ℝ) n)
  have hglobal := ((forceJetMap_contDiff_one hp hq).contDiffAt.differentiableAt (by norm_num)).hasFDerivAt
    |>.comp_hasDerivAt 0 ht
  have hactual := (crossStress_hasDerivAt hA hB n).add
    ((scalar_circle_energy_hasDerivAt hp hq hU hV).smul_const n)
  have he := hglobal.unique hactual
  simpa only [forceJetParameterDerivative,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply,zero_apply,zero_smul,add_zero] using he

end RadialPower.ReducedEquations
