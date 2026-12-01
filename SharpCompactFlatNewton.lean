import SharpFlatOddNewton

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff NNReal
namespace RadialPower.SharpSchauder
open DifferentialGeometry.Analysis

/-- Compact Holder data create their own integrability, support and bound
witnesses. The actual odd Newton solution has C2,alpha regularity up to the
flat boundary on every fixed half-disk, with genuine zero trace and PDE. -/
theorem compact_holder_flat_newton_solution {f : ℂ → ℝ} (hc : HasCompactSupport f)
    {α K : ℝ≥0} (hα : 0<α) (hα1 : α<1) (hf : HolderWith K α f)
    {r : ℝ} (hr : 0<r) :
    ∃ u : ℂ → ℝ, HasCompactSupport u ∧ ContDiff ℝ 2 u ∧
      (∃ C : ℝ≥0,HolderWith C α (iteratedFDeriv ℝ 2 u)) ∧
      EqOn u (logarithmicPotential (oddReflection f)) {z : ℂ | ‖z‖≤r ∧ 0≤z.im} ∧
      (∀ x : ℝ,‖(x:ℂ)‖≤r → u (x:ℂ)=0) ∧
      ∀ z : ℂ,‖z‖<r → 0<z.im → -Laplacian.laplacian u z=f z := by
  have hfc := hf.continuous hα
  have hi := hfc.integrable_of_hasCompactSupport hc (μ:=volume)
  have hig : Integrable (oddReflection f) := by
    unfold oddReflection
    exact (hi.indicator ((isOpen_lt continuous_const Complex.continuous_im).measurableSet)).sub
      ((Complex.conjLIE.measurePreserving.integrable_comp_of_integrable hi).indicator
        ((isOpen_lt Complex.continuous_im continuous_const).measurableSet))
  have hgc := hasCompactSupport_oddReflection hc
  obtain ⟨R,hrR,hsR⟩ := hgc.isCompact.isBounded.subset_closedBall_lt r (0:ℂ)
  have hs : ∀ᵐ y ∂volume,y∉closedBall (0:ℂ) R → oddReflection f y=0 :=
    Eventually.of_forall fun y hy=>image_eq_zero_of_notMem_tsupport (fun ht=>hy (hsR ht))
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuous hfc
  have hM0 : 0≤M := (norm_nonneg (f 0)).trans (hM 0)
  have hb : ∀ᵐ y ∂volume,|oddReflection f y|≤M :=
    Eventually.of_forall fun y=>by simpa only [Real.norm_eq_abs] using
      oddReflection_norm_le_of_bound (fun z _=>hM z) y
  exact odd_newton_flat_holder_extension hr hrR hig hs hM0 hb hα hα1 (hf.holderOnWith _)

end RadialPower.SharpSchauder
