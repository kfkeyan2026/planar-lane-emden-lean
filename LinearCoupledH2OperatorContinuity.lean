import LinearRhsOperatorContinuity
import LinearDirichletH2Continuity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 4
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction
namespace RadialPower.ProjectedLinear
open ProjectionWeak ProjectionBoundaryRegularity ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {Ω : Set E} {ι T : Type*} [Fintype ι] [TopologicalSpace T]
local notation "X" => closure Ω →ᵇ ℝ
local notation "Y" => (X×X)×(ι→ℝ)

/-- True W2,2 operator-norm continuity, expressed uniformly on the full
unit forcing ball and for all genuine weak Hessian witnesses. The global
H2 theorem supplies the regularity itself; it is not a premise. -/
theorem coupled_inverse_H2_operator_continuousAt
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (A B : T→X) (Q : T→ι→X) (S : T→(X×X)→L[ℝ]Y)
    (a b : T→E→ℝ) (q : T→ι→E→ℝ)
    (hA : ∀ t (x : closure Ω),A t x=a t x) (hB : ∀ t (x : closure Ω),B t x=b t x)
    (hQ : ∀ t j (x : closure Ω),Q t j x=q t j x)
    (hSol : ∀ t (h : X×X),ContinuousCoupledSolution Ω (a t) (b t) (q t)
      (closedDatumExtension h.1) (closedDatumExtension h.2)
      (closedDatumExtension (S t h).1.1) (closedDatumExtension (S t h).1.2) (S t h).2)
    {t₀ : T} (hAc : ContinuousAt A t₀) (hBc : ContinuousAt B t₀)
    (hQc : ∀ j,ContinuousAt (fun t=>Q t j) t₀) (hSc : ContinuousAt S t₀) :
    (∀ t (h : X×X),MemW2 (closedDatumExtension (S t h).1.1) Ω ∧
      MemW2 (closedDatumExtension (S t h).1.2) Ω) ∧
    (∀ t (h : X×X),MemW2
      (fun x=>closedDatumExtension (S t h).1.1 x-closedDatumExtension (S t₀ h).1.1 x) Ω ∧
      MemW2
      (fun x=>closedDatumExtension (S t h).1.2 x-closedDatumExtension (S t₀ h).1.2 x) Ω) ∧
    ∀ ε>0,∀ᶠ t in 𝓝 t₀,∀ h : X×X,‖h‖≤1 →
      ∀ wU : DeGiorgi.MemW1pWitness 2
        (fun x=>closedDatumExtension (S t h).1.1 x-closedDatumExtension (S t₀ h).1.1 x) Ω,
      ∀ wdU : ∀ j : Fin 2,DeGiorgi.MemW1pWitness 2 (fun x=>wU.weakGrad x j) Ω,
      ∀ wV : DeGiorgi.MemW1pWitness 2
        (fun x=>closedDatumExtension (S t h).1.2 x-closedDatumExtension (S t₀ h).1.2 x) Ω,
      ∀ wdV : ∀ j : Fin 2,DeGiorgi.MemW1pWitness 2 (fun x=>wV.weakGrad x j) Ω,
        w22Size wU wdU+w22Size wV wdV<ε := by
  let RU := fun t=>coupledRhsOperatorU (A t) (Q t) (S t)
  let RV := fun t=>coupledRhsOperatorV (B t) (Q t) (S t)
  have hp (t) (h : X×X) := actual_coupled_rhs_poisson hΩ (A t) (B t) (Q t)
    (a t) (b t) (q t) (hA t) (hB t) (hQ t) (S t) h (hSol t h)
  have he := coupledRhsOperators_continuousAt hAc hBc hQc hSc
  obtain ⟨C,hC,hcb⟩ := closed_dirichlet_H2_stability hΩ hb hgraph
  obtain ⟨_D,_hD,hreg⟩ := ProjectionBoundaryGeometry.finite_C4_poisson_global_H2_norm hΩ hb hgraph
  have ht : Tendsto (fun t=>C*(‖RU t-RU t₀‖+‖RV t-RV t₀‖)) (𝓝 t₀) (𝓝 0) := by
    have hu := ((he.1.tendsto.sub (tendsto_const_nhds (x:=RU t₀))).norm)
    have hv := ((he.2.tendsto.sub (tendsto_const_nhds (x:=RV t₀))).norm)
    simpa only [RU,RV,sub_self,norm_zero,zero_add,mul_zero] using
      (tendsto_const_nhds (x:=C)).mul (hu.add hv)
  refine ⟨?_,?_,?_⟩
  · intro t h
    exact ⟨(hreg _ _
        (continuous_memLp_two_bounded hΩ hb (closedDatumExtension (RU t h)).continuous) (hp t h).1).1,
      (hreg _ _
        (continuous_memLp_two_bounded hΩ hb (closedDatumExtension (RV t h)).continuous) (hp t h).2).1⟩
  · intro t h
    exact ⟨(hcb (RU t h) (RU t₀ h) _ _ (hp t h).1 (hp t₀ h).1).1,
      (hcb (RV t h) (RV t₀ h) _ _ (hp t h).2 (hp t₀ h).2).1⟩
  · intro ε hε
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with t hs
    intro h hh wU wdU wV wdV
    have hu : ‖RU t h-RU t₀ h‖≤‖RU t-RU t₀‖ := by
      rw [←sub_apply]
      exact ((RU t-RU t₀).le_opNorm h).trans
        ((mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans_eq (mul_one _))
    have hv : ‖RV t h-RV t₀ h‖≤‖RV t-RV t₀‖ := by
      rw [←sub_apply]
      exact ((RV t-RV t₀).le_opNorm h).trans
        ((mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans_eq (mul_one _))
    have hU := (hcb (RU t h) (RU t₀ h) _ _ (hp t h).1 (hp t₀ h).1).2 wU wdU
    have hV := (hcb (RV t h) (RV t₀ h) _ _ (hp t h).2 (hp t₀ h).2).2 wV wdV
    have hle := mul_le_mul_of_nonneg_left (add_le_add hu hv) hC.le
    linarith

end RadialPower.ProjectedLinear
