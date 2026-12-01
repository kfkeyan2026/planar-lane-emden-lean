import ProjectionClassicalClosure

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENNReal
namespace RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

/-- Transport a genuine weak partial through representatives of both functions. -/
theorem weakPartial_congr_ae
    {Ω : Set V} {f g u v : V → ℝ} {j : Fin d}
    (h : DeGiorgi.HasWeakPartialDeriv j g f Ω)
    (hf : f =ᵐ[volume.restrict Ω] u) (hg : g =ᵐ[volume.restrict Ω] v) :
    DeGiorgi.HasWeakPartialDeriv j v u Ω := by
  intro φ hφ hc hs
  calc
    _ = ∫ y in Ω, f y*(fderiv ℝ φ y) (EuclideanSpace.single j 1) := by
      apply integral_congr_ae
      filter_upwards [hf] with y hy
      rw [hy]
    _ = -(∫ y in Ω, g y*φ y) := h φ hφ hc hs
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hg] with y hy
      rw [hy]

/-- The continuous representatives of an actual Sobolev function, its actual
weak gradient, and the actual weak gradients of that gradient form the same
classical C2 jet, including on the boundary of a convex domain. -/
theorem contDiffOn_two_closure_of_sobolev_representatives
    {p q : ℝ≥0∞} {f u : V → ℝ} {G : V → V} {H : Fin d → V → V} {Ω : Set V}
    (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω)
    (w : DeGiorgi.MemW1pWitness p f Ω)
    (wG : ∀ i, DeGiorgi.MemW1pWitness q (fun x => w.weakGrad x i) Ω)
    (hu : Continuous u) (hG : Continuous G) (hH : ∀ i, Continuous (H i))
    (huf : f =ᵐ[volume.restrict Ω] u)
    (hGw : w.weakGrad =ᵐ[volume.restrict Ω] G)
    (hHw : ∀ i, (wG i).weakGrad =ᵐ[volume.restrict Ω] H i) :
    ContDiffOn ℝ 2 u (closure Ω) ∧
    (∀ x, HasFDerivWithinAt u (innerSL ℝ (G x)) (closure Ω) x) ∧
    (∀ i x, HasFDerivWithinAt (fun y => G y i) (innerSL ℝ (H i x)) (closure Ω) x) := by
  apply contDiffOn_two_closure_of_continuous_weak_jets hΩ hconv hu hG hH
  · intro j
    exact weakPartial_congr_ae (w.isWeakGrad j) huf
      (hGw.mono fun x hx => congrArg (fun z : V => z j) hx)
  · intro i j
    exact weakPartial_congr_ae ((wG i).isWeakGrad j)
      (hGw.mono fun x hx => congrArg (fun z : V => z i) hx)
      ((hHw i).mono fun x hx => congrArg (fun z : V => z j) hx)

end RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
