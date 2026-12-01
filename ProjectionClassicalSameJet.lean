import ProjectionClassicalHalfBall
import ProjectionClassicalHessian

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENNReal
namespace RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- The actual within-Hessian on the closed half-ball is exactly the matrix
of continuous representatives of the original second weak derivatives.
This theorem includes boundary points and the curved spherical boundary. -/
theorem closedHalfBall_same_jet_of_sobolev_representatives
    {p q : ℝ≥0∞} {f u : V → ℝ} {G : V → V} {H : Fin 2 → V → V}
    {c : V} {R : ℝ} (hc : 0 ≤ c 1) (hR : 0 < R)
    (w : DeGiorgi.MemW1pWitness p f (ball c R ∩ {x : V | 0 < x 1}))
    (wG : ∀ i, DeGiorgi.MemW1pWitness q (fun x => w.weakGrad x i)
      (ball c R ∩ {x : V | 0 < x 1}))
    (hu : Continuous u) (hG : Continuous G) (hH : ∀ i, Continuous (H i))
    (huf : f =ᵐ[volume.restrict (ball c R ∩ {x : V | 0 < x 1})] u)
    (hGw : w.weakGrad =ᵐ[volume.restrict (ball c R ∩ {x : V | 0 < x 1})] G)
    (hHw : ∀ i, (wG i).weakGrad =ᵐ[volume.restrict (ball c R ∩ {x : V | 0 < x 1})] H i) :
    ContDiffOn ℝ 2 u (closedBall c R ∩ {x : V | 0 ≤ x 1}) ∧
    ∀ x ∈ closedBall c R ∩ {x : V | 0 ≤ x 1},
      fderivWithin ℝ u (closedBall c R ∩ {x : V | 0 ≤ x 1}) x = innerSL ℝ (G x) ∧
      (∀ m : Fin 2 → V,
        iteratedFDerivWithin ℝ 2 u (closedBall c R ∩ {x : V | 0 ≤ x 1}) x m =
          innerSL ℝ (rowDerivative (fun i => H i x) (m 0)) (m 1)) ∧
      (∀ i j : Fin 2,
        iteratedFDerivWithin ℝ 2 u (closedBall c R ∩ {x : V | 0 ≤ x 1}) x
          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] = H j x i) := by
  obtain ⟨ho,hconv,he,huq⟩ := halfBall_geometry hc hR
  have hw (j : Fin 2) : DeGiorgi.HasWeakPartialDeriv j (fun x => G x j) u
      (ball c R ∩ {x : V | 0 < x 1}) :=
    weakPartial_congr_ae (w.isWeakGrad j) huf
      (hGw.mono fun x hx => congrArg (fun z : V => z j) hx)
  have hw2 (i j : Fin 2) : DeGiorgi.HasWeakPartialDeriv j (fun x => H i x j)
      (fun x => G x i) (ball c R ∩ {x : V | 0 < x 1}) :=
    weakPartial_congr_ae ((wG i).isWeakGrad j)
      (hGw.mono fun x hx => congrArg (fun z : V => z i) hx)
      ((hHw i).mono fun x hx => congrArg (fun z : V => z j) hx)
  refine ⟨(contDiffOn_two_closedHalfBall_of_sobolev_representatives hc hR
    w wG hu hG hH huf hGw hHw).1, ?_⟩
  intro x hx
  have h := within_jets_eq_of_continuous_weak_jets ho hconv hu hG hH hw hw2
    (he ▸ huq) (he ▸ hx)
  simpa only [he] using h

end RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
