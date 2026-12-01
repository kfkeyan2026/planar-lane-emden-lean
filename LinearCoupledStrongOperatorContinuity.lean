import LinearRhsOperatorContinuity
import LinearDirichletC1Stability
import LinearDirichletH1Continuity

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

/-- Uniformity on the entire unit forcing ball proves actual operator-norm
continuity into C1 and H01, with the same genuine weak solution and actual
within derivative. The H1 assertion holds for every actual difference witness. -/
theorem coupled_inverse_strong_operator_continuousAt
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
    (∀ t (h : X×X),DeGiorgi.MemH01
      (fun x=>closedDatumExtension (S t h).1.1 x-closedDatumExtension (S t₀ h).1.1 x) Ω ∧
      DeGiorgi.MemH01
      (fun x=>closedDatumExtension (S t h).1.2 x-closedDatumExtension (S t₀ h).1.2 x) Ω) ∧
    ∀ ε>0,∀ᶠ t in 𝓝 t₀,∀ h : X×X,‖h‖≤1 →
      (∀ x∈closure Ω,
        |closedDatumExtension (S t h).1.1 x-closedDatumExtension (S t₀ h).1.1 x|+
        ‖fderivWithin ℝ (closedDatumExtension (S t h).1.1) (closure Ω) x-
          fderivWithin ℝ (closedDatumExtension (S t₀ h).1.1) (closure Ω) x‖+
        (|closedDatumExtension (S t h).1.2 x-closedDatumExtension (S t₀ h).1.2 x|+
        ‖fderivWithin ℝ (closedDatumExtension (S t h).1.2) (closure Ω) x-
          fderivWithin ℝ (closedDatumExtension (S t₀ h).1.2) (closure Ω) x‖)<ε) ∧
      ∀ wU : DeGiorgi.MemW1pWitness 2
        (fun x=>closedDatumExtension (S t h).1.1 x-closedDatumExtension (S t₀ h).1.1 x) Ω,
      ∀ wV : DeGiorgi.MemW1pWitness 2
        (fun x=>closedDatumExtension (S t h).1.2 x-closedDatumExtension (S t₀ h).1.2 x) Ω,
        w12Size wU+w12Size wV<ε := by
  let RU := fun t=>coupledRhsOperatorU (A t) (Q t) (S t)
  let RV := fun t=>coupledRhsOperatorV (B t) (Q t) (S t)
  have hp (t) (h : X×X) := actual_coupled_rhs_poisson hΩ (A t) (B t) (Q t)
    (a t) (b t) (q t) (hA t) (hB t) (hQ t) (S t) h (hSol t h)
  have he := coupledRhsOperators_continuousAt hAc hBc hQc hSc
  obtain ⟨C,hC,hcb⟩ := closed_dirichlet_C1_stability hΩ hb hgraph
  obtain ⟨D,hD,hdb⟩ := closed_dirichlet_H1_stability hΩ hb
  have ht : Tendsto (fun t=>(C+D)*(‖RU t-RU t₀‖+‖RV t-RV t₀‖)) (𝓝 t₀) (𝓝 0) := by
    have hu := ((he.1.tendsto.sub (tendsto_const_nhds (x:=RU t₀))).norm)
    have hv := ((he.2.tendsto.sub (tendsto_const_nhds (x:=RV t₀))).norm)
    simpa only [RU,RV,sub_self,norm_zero,zero_add,mul_zero] using
      (tendsto_const_nhds (x:=C+D)).mul (hu.add hv)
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
    have hCsmall : C*(‖RU t h-RU t₀ h‖+‖RV t h-RV t₀ h‖)<ε := by
      have hle := mul_le_mul_of_nonneg_left (add_le_add hu hv) hC.le
      have hz := mul_nonneg hD.le (add_nonneg (norm_nonneg (RU t-RU t₀)) (norm_nonneg (RV t-RV t₀)))
      nlinarith
    have hDsmall : D*(‖RU t h-RU t₀ h‖+‖RV t h-RV t₀ h‖)<ε := by
      have hle := mul_le_mul_of_nonneg_left (add_le_add hu hv) hD.le
      have hz := mul_nonneg hC.le (add_nonneg (norm_nonneg (RU t-RU t₀)) (norm_nonneg (RV t-RV t₀)))
      nlinarith
    constructor
    · intro x hx
      have hU := (hcb (RU t h) (RU t₀ h) _ _ (hp t h).1 (hp t₀ h).1
        (hSol t h).hu (hSol t₀ h).hu).2.2 x hx
      have hV := (hcb (RV t h) (RV t₀ h) _ _ (hp t h).2 (hp t₀ h).2
        (hSol t h).hv (hSol t₀ h).hv).2.2 x hx
      linarith
    · intro wU wV
      have hU := hdb (RU t h) (RU t₀ h) _ _ (hp t h).1 (hp t₀ h).1 wU
      have hV := hdb (RV t h) (RV t₀ h) _ _ (hp t h).2 (hp t₀ h).2 wV
      linarith

end RadialPower.ProjectedLinear
