import PaperDirichletC1Stability
import LinearFiniteInverseContinuity
import PaperContinuousCoupledFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.ProjectedLinear RadialPower.NonlinearFixedPoint
open scoped NNReal
open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction BigOperators
namespace PlanarArxiv.Construction
open ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A continuous family of actual weak coupled solutions has continuous
true C1 representatives. The proof uses the actual difference forcing and
the bounded Dirichlet estimate, and never asserts C2 regularity for C0 data. -/
theorem continuous_coupled_family_C1_continuousAt {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {T ι : Type*} [TopologicalSpace T] [Fintype ι]
    (A B F H U V : T→closure Ω →ᵇ ℝ) (Q : T→ι→closure Ω →ᵇ ℝ)
    (c : T→ι→ℝ) (a b : T→E→ℝ) (q : T→ι→E→ℝ)
    (hA : ∀ t (x : closure Ω),A t x=a t x)
    (hB : ∀ t (x : closure Ω),B t x=b t x)
    (hQ : ∀ t j (x : closure Ω),Q t j x=q t j x)
    (hSol : ∀ t,ContinuousCoupledSolution Ω (a t) (b t) (q t)
      (closedDatumExtension (F t)) (closedDatumExtension (H t))
      (closedDatumExtension (U t)) (closedDatumExtension (V t)) (c t))
    {t₀ : T} (hAc : ContinuousAt A t₀) (hBc : ContinuousAt B t₀)
    (hFc : ContinuousAt F t₀) (hHc : ContinuousAt H t₀)
    (hUc : ContinuousAt U t₀) (hVc : ContinuousAt V t₀)
    (hQc : ∀ j,ContinuousAt (fun t=>Q t j) t₀) (hcc : ContinuousAt c t₀) :
    (∀ t,ContDiffOn ℝ 1 (closedDatumExtension (U t)) (closure Ω) ∧
      ContDiffOn ℝ 1 (closedDatumExtension (V t)) (closure Ω)) ∧
    ∀ ε>0,∀ᶠ t in 𝓝 t₀,∀ x∈closure Ω,
      |closedDatumExtension (U t) x-closedDatumExtension (U t₀) x|+
      ‖fderivWithin ℝ (closedDatumExtension (U t)) (closure Ω) x-
        fderivWithin ℝ (closedDatumExtension (U t₀)) (closure Ω) x‖+
      (|closedDatumExtension (V t) x-closedDatumExtension (V t₀) x|+
      ‖fderivWithin ℝ (closedDatumExtension (V t)) (closure Ω) x-
        fderivWithin ℝ (closedDatumExtension (V t₀)) (closure Ω) x‖)<ε := by
  let RU := fun t=>A t*V t+(F t+finiteClosedSource (Q t) (c t))
  let RV := fun t=>B t*U t+(H t+finiteClosedSource (Q t) (c t))
  have hpc (t) : IsH01Poisson Ω (closedDatumExtension (RU t)) (closedDatumExtension (U t)) := by
    apply isH01Poisson_source_congr hΩ (hSol t).hPu
    intro x hx
    simp only [closedDatumExtension_apply _ x (subset_closure hx),RU,
      BoundedContinuousFunction.add_apply,BoundedContinuousFunction.mul_apply,
      finiteClosedSource_apply,BoundedContinuousFunction.sum_apply,
      BoundedContinuousFunction.smul_apply,smul_eq_mul,hA,hQ]
  have hqc (t) : IsH01Poisson Ω (closedDatumExtension (RV t)) (closedDatumExtension (V t)) := by
    apply isH01Poisson_source_congr hΩ (hSol t).hPv
    intro x hx
    simp only [closedDatumExtension_apply _ x (subset_closure hx),RV,
      BoundedContinuousFunction.add_apply,BoundedContinuousFunction.mul_apply,
      finiteClosedSource_apply,BoundedContinuousFunction.sum_apply,
      BoundedContinuousFunction.smul_apply,smul_eq_mul,hB,hQ]
  have hsource := (finiteClosedSource_continuousAt hQc).clm_apply hcc
  obtain ⟨hu1,hu⟩ := closed_dirichlet_family_C1_continuousAt hΩ hb hgraph RU
    (fun t=>closedDatumExtension (U t)) hpc (fun t=>(hSol t).hu)
    ((hAc.mul hVc).add (hFc.add hsource))
  obtain ⟨hv1,hv⟩ := closed_dirichlet_family_C1_continuousAt hΩ hb hgraph RV
    (fun t=>closedDatumExtension (V t)) hqc (fun t=>(hSol t).hv)
    ((hBc.mul hUc).add (hHc.add hsource))
  refine ⟨fun t=>⟨hu1 t,hv1 t⟩,?_⟩
  intro ε hε
  filter_upwards [hu (ε/2) (half_pos hε),hv (ε/2) (half_pos hε)] with t ht ht'
  intro x hx
  linarith [ht x hx,ht' x hx]

end PlanarArxiv.Construction
