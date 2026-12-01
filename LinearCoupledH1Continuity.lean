import LinearDirichletH1Continuity
import LinearFiniteInverseContinuity
import LinearContinuousCoupledFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction BigOperators
namespace RadialPower.ProjectedLinear
open ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Continuous actual coupled solutions vary in the genuine H01 topology.
Actual difference witnesses and their convergent Sobolev norms are produced. -/
theorem continuous_coupled_family_H1_continuousAt {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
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
    (∀ t,DeGiorgi.MemH01 (fun x=>closedDatumExtension (U t) x-closedDatumExtension (U t₀) x) Ω ∧
      DeGiorgi.MemH01 (fun x=>closedDatumExtension (V t) x-closedDatumExtension (V t₀) x) Ω) ∧
    ∃ wU : ∀ t,DeGiorgi.MemW1pWitness 2
        (fun x=>closedDatumExtension (U t) x-closedDatumExtension (U t₀) x) Ω,
    ∃ wV : ∀ t,DeGiorgi.MemW1pWitness 2
        (fun x=>closedDatumExtension (V t) x-closedDatumExtension (V t₀) x) Ω,
      Tendsto (fun t=>ProjectionBoundaryRegularity.w12Size (wU t)+
        ProjectionBoundaryRegularity.w12Size (wV t)) (𝓝 t₀) (𝓝 0) := by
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
  obtain ⟨hu,wU,hwu,_⟩ := closed_dirichlet_family_H1_continuousAt hΩ hb RU
    (fun t=>closedDatumExtension (U t)) hpc ((hAc.mul hVc).add (hFc.add hsource))
  obtain ⟨hv,wV,hwv,_⟩ := closed_dirichlet_family_H1_continuousAt hΩ hb RV
    (fun t=>closedDatumExtension (V t)) hqc ((hBc.mul hUc).add (hHc.add hsource))
  exact ⟨fun t=>⟨hu t,hv t⟩,wU,wV,by simpa only [zero_add] using hwu.add hwv⟩

end RadialPower.ProjectedLinear
