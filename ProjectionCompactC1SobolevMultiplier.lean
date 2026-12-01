import ProjectionNormalFluxRecovery

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace RadialPower.ProjectionBoundaryRegularity
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A compact finite-C1 multiplier preserves the genuine W12 witness, with
its literal weak gradient. Boundedness follows from compact support. -/
def compactC1MultiplyWitness {Ω : Set E} (hΩ : IsOpen Ω) {u η : E → ℝ}
    (w : DeGiorgi.MemW1pWitness 2 u Ω) (hη : ContDiff ℝ 1 η)
    (hc : HasCompactSupport η) :
    DeGiorgi.MemW1pWitness 2 (fun x => η x*u x) Ω := by
  let C := Classical.choose (hη.continuous.bounded_above_of_compact_support hc)
  have hC := Classical.choose_spec (hη.continuous.bounded_above_of_compact_support hc)
  have hb (x : E) : |η x| ≤ C := by simpa only [Real.norm_eq_abs] using hC x
  refine {
    memLp := bounded_continuous_multiplier_memLp hη.continuous hb w.memLp
    weakGrad := fun x => WithLp.toLp 2 (fun i =>
      η x*w.weakGrad x i+(fderiv ℝ η x) (EuclideanSpace.single i 1)*u x)
    weakGrad_component_memLp := ?_
    isWeakGrad := ?_ }
  · intro i
    have hd : Continuous (fun x => (fderiv ℝ η x) (EuclideanSpace.single i 1)) :=
      (hη.continuous_fderiv (by simp)).clm_apply continuous_const
    obtain ⟨D,hD⟩ := hd.bounded_above_of_compact_support (hc.fderiv_apply (𝕜 := ℝ) _)
    have hdb (x : E) : |(fderiv ℝ η x) (EuclideanSpace.single i 1)| ≤ D := by
      simpa only [Real.norm_eq_abs] using hD x
    exact (bounded_continuous_multiplier_memLp hη.continuous hb
      (w.weakGrad_component_memLp i)).add
        (bounded_continuous_multiplier_memLp hd hdb w.memLp)
  · intro i
    exact weakPartial_mul_C1 hΩ (w.isWeakGrad i) hη w.memLp (w.weakGrad_component_memLp i)

theorem compactC1MultiplyWitness_gradient {Ω : Set E} (hΩ : IsOpen Ω)
    {u η : E → ℝ} (w : DeGiorgi.MemW1pWitness 2 u Ω)
    (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η) (x : E) (i : Fin d) :
    (compactC1MultiplyWitness hΩ w hη hc).weakGrad x i =
      η x*w.weakGrad x i+(fderiv ℝ η x) (EuclideanSpace.single i 1)*u x := rfl

theorem compactC1_mul_memW12 {Ω : Set E} (hΩ : IsOpen Ω)
    {u η : E → ℝ} (hu : DeGiorgi.MemW1p 2 u Ω)
    (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η) :
    DeGiorgi.MemW1p 2 (fun x => η x*u x) Ω :=
  (compactC1MultiplyWitness hΩ hu.someWitness hη hc).memW1p

#print axioms compactC1MultiplyWitness
#print axioms compactC1MultiplyWitness_gradient
#print axioms compactC1_mul_memW12
end RadialPower.ProjectionBoundaryRegularity
