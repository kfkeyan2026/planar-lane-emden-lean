import DifferentialGeometry.External.DeGiorgi.WeakFormulation.ExistenceTheory

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace RadialPower.ProjectionWeak

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem continuous_memLp_two_bounded {Ω : Set E} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {f : E → ℝ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict Ω) := by
  let : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr (hΩb.measure_lt_top.ne)
  have hc : IsCompact (closure Ω) := hΩb.isCompact_closure
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  apply MemLp.of_bound hf.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
  exact hC x (subset_closure hx)

/-- The Sobolev hypotheses are derived from the actual continuous first
derivatives and compact-closure bounds; no integrability assumption is supplied. -/
theorem contDiff_one_memW1p_two {Ω : Set E} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {f : E → ℝ} (hf : ContDiff ℝ 1 f) :
    DeGiorgi.MemW1p 2 f Ω := by
  refine ⟨continuous_memLp_two_bounded hΩ hΩb hf.continuous,?_⟩
  intro i
  refine ⟨fun x => fderiv ℝ f x (EuclideanSpace.single i 1),?_,?_⟩
  · exact continuous_memLp_two_bounded hΩ hΩb
      ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  · exact DeGiorgi.HasWeakPartialDeriv.of_contDiff hΩ hf

end RadialPower.ProjectionWeak

#print axioms RadialPower.ProjectionWeak.continuous_memLp_two_bounded
#print axioms RadialPower.ProjectionWeak.contDiff_one_memW1p_two
