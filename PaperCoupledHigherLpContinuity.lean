import LinearRhsOperatorContinuity
import PaperDirichletHigherLpStability

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 4
noncomputable section
open PlanarPDE.NormalizedBoundary
open scoped NNReal
open Set Filter MeasureTheory
open scoped Topology ENNReal BoundedContinuousFunction
namespace PlanarArxiv.Construction
open RadialPower RadialPower.ProjectedLinear RadialPower.LinearInverse
open ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
open DifferentialGeometry.Analysis.Sobolev.Euclidean
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {Ω : Set E} {ι T : Type*} [Fintype ι] [TopologicalSpace T]
local notation "X" => closure Ω →ᵇ ℝ
local notation "Y" => (X×X)×(ι→ℝ)

/-- Actual higher Sobolev operator continuity, uniformly over the full unit
forcing ball, for the same coupled inverse and all weak representatives. -/
theorem coupled_inverse_higher_Lp_operator_continuousAt
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω,C2GraphBoundaryAt Ω x)
    {r : ℝ} (hr : 2 ≤ r)
    (A B : T→X) (Q : T→ι→X) (S : T→(X×X)→L[ℝ]Y)
    (a b : T→E→ℝ) (q : T→ι→E→ℝ)
    (hA : ∀ t (x : closure Ω),A t x=a t x) (hB : ∀ t (x : closure Ω),B t x=b t x)
    (hQ : ∀ t j (x : closure Ω),Q t j x=q t j x)
    (hSol : ∀ t (h : X×X),ContinuousCoupledSolution Ω (a t) (b t) (q t)
      (closedDatumExtension h.1) (closedDatumExtension h.2)
      (closedDatumExtension (S t h).1.1) (closedDatumExtension (S t h).1.2) (S t h).2)
    {t₀ : T} (hAc : ContinuousAt A t₀) (hBc : ContinuousAt B t₀)
    (hQc : ∀ j,ContinuousAt (fun t=>Q t j) t₀) (hSc : ContinuousAt S t₀) :
    (∀ t (h : X×X),MemWkp 2 (ENNReal.ofReal r) (closedDatumExtension (S t h).1.1) Ω ∧
      MemWkp 2 (ENNReal.ofReal r) (closedDatumExtension (S t h).1.2) Ω) ∧
    (∀ t (h : X×X),MemWkp 2 (ENNReal.ofReal r)
      (fun x=>closedDatumExtension (S t h).1.1 x-closedDatumExtension (S t₀ h).1.1 x) Ω ∧
      MemWkp 2 (ENNReal.ofReal r)
      (fun x=>closedDatumExtension (S t h).1.2 x-closedDatumExtension (S t₀ h).1.2 x) Ω) ∧
    ∀ ε>0,∀ᶠ t in 𝓝 t₀,∀ h : X×X,‖h‖≤1 →
      ∀ wU : DeGiorgi.MemW1pWitness (ENNReal.ofReal r)
        (fun x=>closedDatumExtension (S t h).1.1 x-closedDatumExtension (S t₀ h).1.1 x) Ω,
      ∀ wdU : ∀ j : Fin 2,DeGiorgi.MemW1pWitness (ENNReal.ofReal r) (fun x=>wU.weakGrad x j) Ω,
      ∀ wV : DeGiorgi.MemW1pWitness (ENNReal.ofReal r)
        (fun x=>closedDatumExtension (S t h).1.2 x-closedDatumExtension (S t₀ h).1.2 x) Ω,
      ∀ wdV : ∀ j : Fin 2,DeGiorgi.MemW1pWitness (ENNReal.ofReal r) (fun x=>wV.weakGrad x j) Ω,
        secondWeakLpSize wU wdU+secondWeakLpSize wV wdV<ε := by
  let RU := fun t=>coupledRhsOperatorU (A t) (Q t) (S t)
  let RV := fun t=>coupledRhsOperatorV (B t) (Q t) (S t)
  have hp (t) (h : X×X) := actual_coupled_rhs_poisson hΩ (A t) (B t) (Q t)
    (a t) (b t) (q t) (hA t) (hB t) (hQ t) (S t) h (hSol t h)
  have he := coupledRhsOperators_continuousAt hAc hBc hQc hSc
  obtain ⟨C,hC,hcb⟩ := closed_dirichlet_higher_Lp_stability hΩ hb hgraph hr
  have ht : Tendsto (fun t=>C*(‖RU t-RU t₀‖+‖RV t-RV t₀‖)) (𝓝 t₀) (𝓝 0) := by
    have hu := ((he.1.tendsto.sub (tendsto_const_nhds (x:=RU t₀))).norm)
    have hv := ((he.2.tendsto.sub (tendsto_const_nhds (x:=RV t₀))).norm)
    simpa only [RU,RV,sub_self,norm_zero,zero_add,mul_zero] using
      (tendsto_const_nhds (x:=C)).mul (hu.add hv)
  refine ⟨?_,?_,?_⟩
  · intro t h
    exact ⟨finite_C2_continuous_poisson_global_W2_all hΩ hb hgraph
      (closedDatumExtension (RU t h)).continuous.continuousOn (hp t h).1
      (closedDatumExtension (S t h).1.1).continuous.continuousOn (by linarith),
      finite_C2_continuous_poisson_global_W2_all hΩ hb hgraph
      (closedDatumExtension (RV t h)).continuous.continuousOn (hp t h).2
      (closedDatumExtension (S t h).1.2).continuous.continuousOn (by linarith)⟩
  · intro t h
    exact ⟨(hcb (RU t h) (RU t₀ h) _ _ (hp t h).1 (hp t₀ h).1
      (closedDatumExtension (S t h).1.1).continuous.continuousOn
      (closedDatumExtension (S t₀ h).1.1).continuous.continuousOn).1,
      (hcb (RV t h) (RV t₀ h) _ _ (hp t h).2 (hp t₀ h).2
      (closedDatumExtension (S t h).1.2).continuous.continuousOn
      (closedDatumExtension (S t₀ h).1.2).continuous.continuousOn).1⟩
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
    have hU := (hcb (RU t h) (RU t₀ h) _ _ (hp t h).1 (hp t₀ h).1
      (closedDatumExtension (S t h).1.1).continuous.continuousOn
      (closedDatumExtension (S t₀ h).1.1).continuous.continuousOn).2 wU wdU
    have hV := (hcb (RV t h) (RV t₀ h) _ _ (hp t h).2 (hp t₀ h).2
      (closedDatumExtension (S t h).1.2).continuous.continuousOn
      (closedDatumExtension (S t₀ h).1.2).continuous.continuousOn).2 wV wdV
    have hle := mul_le_mul_of_nonneg_left (add_le_add hu hv) hC.le
    linarith

end PlanarArxiv.Construction
