import LinearRhsOperatorContinuity
import LinearDirichletH1Continuity
import LinearAllSpacesOperatorContinuity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 4
noncomputable section
open scoped NNReal
open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction
namespace PlanarArxiv.Construction
open RadialPower RadialPower.ProjectedLinear RadialPower.LinearInverse
open ProjectionWeak ProjectionBoundaryRegularity ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {Ω : Set E} {ι T : Type*} [Fintype ι] [TopologicalSpace T]
local notation "X" => closure Ω →ᵇ ℝ
local notation "Y" => (X×X)×(ι→ℝ)

/-- H01 operator continuity of the same actual solution, uniformly on the whole unit forcing ball and for every weak gradient witness. No boundary smoothness is needed. -/
theorem coupled_inverse_H01_operator_continuousAt
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (A B : T→X) (Q : T→ι→X) (S : T→(X×X)→L[ℝ]Y)
    (a b : T→E→ℝ) (q : T→ι→E→ℝ)
    (hA : ∀ t (x : closure Ω),A t x=a t x) (hB : ∀ t (x : closure Ω),B t x=b t x)
    (hQ : ∀ t j (x : closure Ω),Q t j x=q t j x)
    (hSol : ∀ t (h : X×X),ContinuousCoupledSolution Ω (a t) (b t) (q t)
      (closedDatumExtension h.1) (closedDatumExtension h.2)
      (closedDatumExtension (S t h).1.1) (closedDatumExtension (S t h).1.2) (S t h).2)
    {t₀ : T} (hAc : ContinuousAt A t₀) (hBc : ContinuousAt B t₀)
    (hQc : ∀ j,ContinuousAt (fun t=>Q t j) t₀) (hSc : ContinuousAt S t₀) :
    H01OperatorContinuousAt S t₀ := by
  let RU := fun t=>coupledRhsOperatorU (A t) (Q t) (S t)
  let RV := fun t=>coupledRhsOperatorV (B t) (Q t) (S t)
  have hp (t) (h : X×X) := actual_coupled_rhs_poisson hΩ (A t) (B t) (Q t)
    (a t) (b t) (q t) (hA t) (hB t) (hQ t) (S t) h (hSol t h)
  have he := coupledRhsOperators_continuousAt hAc hBc hQc hSc
  obtain ⟨D,hD,hdb⟩ := closed_dirichlet_H1_stability hΩ hb
  have ht : Tendsto (fun t=>D*(‖RU t-RU t₀‖+‖RV t-RV t₀‖)) (𝓝 t₀) (𝓝 0) := by
    have hu := ((he.1.tendsto.sub (tendsto_const_nhds (x:=RU t₀))).norm)
    have hv := ((he.2.tendsto.sub (tendsto_const_nhds (x:=RV t₀))).norm)
    simpa only [RU,RV,sub_self,norm_zero,zero_add,mul_zero] using
      (tendsto_const_nhds (x:=D)).mul (hu.add hv)
  constructor
  · intro t h
    exact ⟨(closed_dirichlet_difference_poisson hΩ (RU t h) (RU t₀ h) _ _ (hp t h).1 (hp t₀ h).1).1,
      (closed_dirichlet_difference_poisson hΩ (RV t h) (RV t₀ h) _ _ (hp t h).2 (hp t₀ h).2).1⟩
  · intro ε hε
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with t hs
    intro h hh
    have hu : ‖RU t h-RU t₀ h‖≤‖RU t-RU t₀‖ := by
      rw [←sub_apply]
      exact ((RU t-RU t₀).le_opNorm h).trans
        ((mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans_eq (mul_one _))
    have hv : ‖RV t h-RV t₀ h‖≤‖RV t-RV t₀‖ := by
      rw [←sub_apply]
      exact ((RV t-RV t₀).le_opNorm h).trans
        ((mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans_eq (mul_one _))
    have hDsmall : D*(‖RU t h-RU t₀ h‖+‖RV t h-RV t₀ h‖)<ε :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add hu hv) hD.le) hs
    intro wU wV
    have hU := hdb (RU t h) (RU t₀ h) _ _ (hp t h).1 (hp t₀ h).1 wU
    have hV := hdb (RV t h) (RV t₀ h) _ _ (hp t h).2 (hp t₀ h).2 wV
    linarith

end PlanarArxiv.Construction
