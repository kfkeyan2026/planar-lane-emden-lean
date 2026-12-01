import ProjectionGraphBoundedDomain
import ProjectionGraphH01Pullback

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
noncomputable section

namespace RadialPower.ProjectionBoundaryGeometry

theorem euclideanGraphLift_compact_comp {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) {φ : EuclideanPlane → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (φ ∘ euclideanGraphLift ψ) := by
  have hi : Continuous (euclideanGraphFlatten ψ) := by
    rw [euclideanGraphFlatten_eq_lift_neg]
    exact (euclideanGraphLift_contDiff hψ.neg).continuous
  apply (hφ.isCompact.image hi).of_isClosed_subset (isClosed_tsupport _)
  intro x hx
  refine ⟨euclideanGraphLift ψ x,?_,(euclideanGraphLift_inverse ψ).1 x⟩
  exact tsupport_comp_subset_preimage φ (euclideanGraphLift_contDiff hψ).continuous hx

/-- A C1 compactly supported function has a genuine W1,2 witness on an
arbitrary open domain, without a bounded-domain assumption. -/
def compactC1Witness {Ω : Set EuclideanPlane} (hΩ : IsOpen Ω)
    {φ : EuclideanPlane → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    DeGiorgi.MemW1pWitness 2 φ Ω where
  memLp := (hφ.continuous.memLp_of_hasCompactSupport hc).restrict Ω
  weakGrad := DeGiorgi.smoothGradField φ
  weakGrad_component_memLp := by
    intro i
    exact (((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply (𝕜 := ℝ) _)).restrict Ω
  isWeakGrad := by
    intro i
    exact DeGiorgi.HasWeakPartialDeriv.of_contDiff hΩ hφ

/-- Real mollification, via the accepted supported-Sobolev approximation
theorem, upgrades C1 compact tests to the literal H01 predicate. -/
theorem compactC1_memH01 {Ω : Set EuclideanPlane} (hΩ : IsOpen Ω)
    {φ : EuclideanPlane → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ω) : DeGiorgi.MemH01 φ Ω := by
  have hm : DeGiorgi.MemW1p (ENNReal.ofReal (2 : ℝ)) φ Ω := by
    simpa using (compactC1Witness hΩ hφ hc).memW1p
  simpa using DeGiorgi.memW01p_of_memW1p_of_tsupport_subset hΩ (p := 2) (by norm_num) hm hc hs

theorem graph_compact_test_memH01 {Ω : Set EuclideanPlane} (hΩ : IsOpen Ω)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) {φ : EuclideanPlane → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
    DeGiorgi.MemH01 (φ ∘ euclideanGraphLift ψ) (euclideanGraphLift ψ ⁻¹' Ω) := by
  apply compactC1_memH01 (hΩ.preimage (euclideanGraphLift_contDiff hψ).continuous)
    (hφ.comp (euclideanGraphLift_contDiff hψ)) (euclideanGraphLift_compact_comp hψ hc)
  exact (tsupport_comp_subset_preimage φ (euclideanGraphLift_contDiff hψ).continuous).trans
    (preimage_mono hs)

end RadialPower.ProjectionBoundaryGeometry
