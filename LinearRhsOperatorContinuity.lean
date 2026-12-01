import LinearFiniteInverseContinuity
import LinearClosedDirichletGraphBridge

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction BigOperators
namespace RadialPower.ProjectedLinear
open ProjectionWeak
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {Ω : Set E} {ι T : Type*} [Fintype ι] [TopologicalSpace T]
local notation "X" => closure Ω →ᵇ ℝ
local notation "Y" => (X×X)×(ι→ℝ)

def coupledRhsOperatorU (A : X) (Q : ι→X) (S : (X×X)→L[ℝ]Y) : (X×X)→L[ℝ]X :=
  (ContinuousLinearMap.mul ℝ X A).comp
    ((ContinuousLinearMap.snd ℝ X X).comp ((ContinuousLinearMap.fst ℝ (X×X) (ι→ℝ)).comp S))+
  (ContinuousLinearMap.fst ℝ X X+(finiteClosedSource Q).comp
    ((ContinuousLinearMap.snd ℝ (X×X) (ι→ℝ)).comp S))

def coupledRhsOperatorV (B : X) (Q : ι→X) (S : (X×X)→L[ℝ]Y) : (X×X)→L[ℝ]X :=
  (ContinuousLinearMap.mul ℝ X B).comp
    ((ContinuousLinearMap.fst ℝ X X).comp ((ContinuousLinearMap.fst ℝ (X×X) (ι→ℝ)).comp S))+
  (ContinuousLinearMap.snd ℝ X X+(finiteClosedSource Q).comp
    ((ContinuousLinearMap.snd ℝ (X×X) (ι→ℝ)).comp S))

theorem coupledRhsOperatorU_apply (A : X) (Q : ι→X) (S : (X×X)→L[ℝ]Y) (h : X×X) :
    coupledRhsOperatorU A Q S h=A*(S h).1.2+(h.1+finiteClosedSource Q (S h).2) := rfl

theorem coupledRhsOperatorV_apply (B : X) (Q : ι→X) (S : (X×X)→L[ℝ]Y) (h : X×X) :
    coupledRhsOperatorV B Q S h=B*(S h).1.1+(h.2+finiteClosedSource Q (S h).2) := rfl

theorem coupledRhsOperators_continuousAt {A B : T→X} {Q : T→ι→X}
    {S : T→(X×X)→L[ℝ]Y} {t₀ : T}
    (hA : ContinuousAt A t₀) (hB : ContinuousAt B t₀)
    (hQ : ∀ j,ContinuousAt (fun t=>Q t j) t₀) (hS : ContinuousAt S t₀) :
    ContinuousAt (fun t=>coupledRhsOperatorU (A t) (Q t) (S t)) t₀ ∧
    ContinuousAt (fun t=>coupledRhsOperatorV (B t) (Q t) (S t)) t₀ := by
  have hU : ContinuousAt (fun t=>(ContinuousLinearMap.fst ℝ X X).comp
      ((ContinuousLinearMap.fst ℝ (X×X) (ι→ℝ)).comp (S t))) t₀ :=
    continuousAt_const.clm_comp (continuousAt_const.clm_comp hS)
  have hV : ContinuousAt (fun t=>(ContinuousLinearMap.snd ℝ X X).comp
      ((ContinuousLinearMap.fst ℝ (X×X) (ι→ℝ)).comp (S t))) t₀ :=
    continuousAt_const.clm_comp (continuousAt_const.clm_comp hS)
  have hcoeff : ContinuousAt (fun t=>(ContinuousLinearMap.snd ℝ (X×X) (ι→ℝ)).comp (S t)) t₀ :=
    continuousAt_const.clm_comp hS
  constructor
  · exact (((ContinuousLinearMap.mul ℝ X).continuous.continuousAt.comp hA).clm_comp hV).add
      (continuousAt_const.add ((finiteClosedSource_continuousAt hQ).clm_comp hcoeff))
  · exact (((ContinuousLinearMap.mul ℝ X).continuous.continuousAt.comp hB).clm_comp hU).add
      (continuousAt_const.add ((finiteClosedSource_continuousAt hQ).clm_comp hcoeff))

theorem actual_coupled_rhs_poisson (hΩ : IsOpen Ω)
    (A B : X) (Q : ι→X) (a b : E→ℝ) (q : ι→E→ℝ)
    (hA : ∀ x : closure Ω,A x=a x) (hB : ∀ x : closure Ω,B x=b x)
    (hQ : ∀ j (x : closure Ω),Q j x=q j x)
    (S : (X×X)→L[ℝ]Y) (h : X×X)
    (hSol : ContinuousCoupledSolution Ω a b q (closedDatumExtension h.1) (closedDatumExtension h.2)
      (closedDatumExtension (S h).1.1) (closedDatumExtension (S h).1.2) (S h).2) :
    IsH01Poisson Ω (closedDatumExtension (coupledRhsOperatorU A Q S h)) (closedDatumExtension (S h).1.1) ∧
    IsH01Poisson Ω (closedDatumExtension (coupledRhsOperatorV B Q S h)) (closedDatumExtension (S h).1.2) := by
  constructor
  · apply isH01Poisson_source_congr hΩ hSol.hPu
    intro x hx
    simp only [closedDatumExtension_apply _ x (subset_closure hx),coupledRhsOperatorU_apply,
      BoundedContinuousFunction.add_apply,BoundedContinuousFunction.mul_apply,
      finiteClosedSource_apply,BoundedContinuousFunction.sum_apply,
      BoundedContinuousFunction.smul_apply,smul_eq_mul,hA,hQ]
  · apply isH01Poisson_source_congr hΩ hSol.hPv
    intro x hx
    simp only [closedDatumExtension_apply _ x (subset_closure hx),coupledRhsOperatorV_apply,
      BoundedContinuousFunction.add_apply,BoundedContinuousFunction.mul_apply,
      finiteClosedSource_apply,BoundedContinuousFunction.sum_apply,
      BoundedContinuousFunction.smul_apply,smul_eq_mul,hB,hQ]

end RadialPower.ProjectedLinear
