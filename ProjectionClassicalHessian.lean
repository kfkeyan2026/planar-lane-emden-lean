import ProjectionClassicalRepresentatives

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENNReal
namespace RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

/-- A matrix of actual weak-gradient representatives, acting on increments. -/
def rowDerivative (H : Fin d → V) : V →L[ℝ] V :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi (fun i => innerSL ℝ (H i))

@[simp] theorem rowDerivative_apply (H : Fin d → V) (v : V) (i : Fin d) :
    rowDerivative H v i = innerSL ℝ (H i) v := rfl

/-- Actual first and second within-jets coincide with the continuous weak
jet representatives. Unique differentiability excludes arbitrary boundary
extensions of derivatives. -/
theorem within_jets_eq_of_continuous_weak_jets
    {u : V → ℝ} {G : V → V} {H : Fin d → V → V} {Ω : Set V}
    (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω)
    (hu : Continuous u) (hG : Continuous G) (hH : ∀ i, Continuous (H i))
    (hweak : ∀ j, DeGiorgi.HasWeakPartialDeriv j (fun x => G x j) u Ω)
    (hweak2 : ∀ i j, DeGiorgi.HasWeakPartialDeriv j (fun x => H i x j) (fun x => G x i) Ω)
    (hunique : UniqueDiffOn ℝ (closure Ω)) {x : V} (hx : x ∈ closure Ω) :
    fderivWithin ℝ u (closure Ω) x = innerSL ℝ (G x) ∧
    (∀ m : Fin 2 → V, iteratedFDerivWithin ℝ 2 u (closure Ω) x m =
      innerSL ℝ (rowDerivative (fun i => H i x) (m 0)) (m 1)) ∧
    (∀ i j : Fin d, iteratedFDerivWithin ℝ 2 u (closure Ω) x
      ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] = H j x i) := by
  obtain ⟨_,hd,hrow⟩ := contDiffOn_two_closure_of_continuous_weak_jets
    hΩ hconv hu hG hH hweak hweak2
  have he (y : V) (hy : y ∈ closure Ω) :
      fderivWithin ℝ u (closure Ω) y = innerSL ℝ (G y) :=
    (hd y).fderivWithin (hunique y hy)
  have hDG : HasFDerivWithinAt G (rowDerivative (fun i => H i x)) (closure Ω) x := by
    apply (hasFDerivWithinAt_piLp 2).mpr
    intro i
    convert! hrow i x using 1
  have hD : HasFDerivWithinAt (fun y => innerSL ℝ (G y))
      ((innerSL ℝ).comp (rowDerivative (fun i => H i x))) (closure Ω) x :=
    (innerSL ℝ).hasFDerivAt.comp_hasFDerivWithinAt x hDG
  have hDD : HasFDerivWithinAt (fderivWithin ℝ u (closure Ω))
      ((innerSL ℝ).comp (rowDerivative (fun i => H i x))) (closure Ω) x :=
    hD.congr' he hx
  have hh (m : Fin 2 → V) : iteratedFDerivWithin ℝ 2 u (closure Ω) x m =
      innerSL ℝ (rowDerivative (fun i => H i x) (m 0)) (m 1) := by
    rw [iteratedFDerivWithin_two_apply u hunique hx,
      hDD.fderivWithin (hunique x hx)]
    rfl
  refine ⟨he x hx,hh,?_⟩
  intro i j
  rw [hh]
  simp [innerSL_apply_apply, EuclideanSpace.inner_single_right]

end RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
