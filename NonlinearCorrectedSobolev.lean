import NonlinearActualCorrection
import LinearActualW2Lower

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set MeasureTheory
open scoped BigOperators ENNReal
namespace RadialPower.NonlinearFixedPoint
open LinearInverse ProjectionCell Residual ProjectedLinear
  ProjectionBoundaryRegularity ProjectionBoundaryRegularity.ClassicalBridge
  DifferentialGeometry.Analysis.Sobolev.Euclidean
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The constructed nonlinear pair has genuine global second weak
derivatives. This lower exponent result does not assert any r>2 estimate. -/
theorem actual_nonlinear_correction_memWkp_lower {N:ℕ} {Ω:Set E}
    {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
    {hgraph:∀x∈frontier Ω,C4GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m:ℝ}
    {K:Set (Fin N→E)}
    {d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K}
    {χ:ℝ→ℝ} {η C:ℝ} (hχ:Continuous χ) (a:ActualNonlinearCorrection d χ η C)
    {q:ℝ≥0∞} (hq:1 ≤ q) (hq2:q ≤ 2) :
    MemWkp 2 q (fun x=>d.sumU x+a.φ x) Ω ∧ MemWkp 2 q (fun x=>d.sumV x+a.ψ x) Ω := by
  have hQ:Continuous (fun x:E=>∑j,a.c j*d.testingWeight χ j x):=
    continuous_finsetSum _ (fun j _=>
      (translationTestingWeight_continuous hχ _ _ _).const_mul (a.c j))
  have hFU:ContinuousOn (fun x:E=>(max (d.sumV x+a.ψ x) 0)^d.p+
      ∑j,a.c j*d.testingWeight χ j x) (closure Ω):=
    ((((continuous_id.max continuous_const).comp_continuousOn a.correctedV_C1.continuousOn).rpow_const
      (fun _ _=>Or.inr (by linarith [d.hp]))).add hQ.continuousOn)
  have hFV:ContinuousOn (fun x:E=>(max (d.sumU x+a.φ x) 0)^(d.κ*d.p)+
      ∑j,a.c j*d.testingWeight χ j x) (closure Ω):=
    ((((continuous_id.max continuous_const).comp_continuousOn a.correctedU_C1.continuousOn).rpow_const
      (fun _ _=>Or.inr (by linarith [d.hq]))).add hQ.continuousOn)
  have hLp {f:E→ℝ} (hf:ContinuousOn f (closure Ω)) : MemLp f 2 (volume.restrict Ω) := by
    let : IsFiniteMeasure (volume.restrict Ω):=isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
    obtain ⟨B,hB⟩:=hb.isCompact_closure.exists_bound_of_continuousOn hf
    apply MemLp.of_bound ((hf.aestronglyMeasurable_of_isCompact hb.isCompact_closure
      isClosed_closure.measurableSet).mono_measure (Measure.restrict_mono_set volume subset_closure)) B
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    exact hB x (subset_closure hx)
  exact ⟨finite_C4_poisson_global_W2_lower hΩ hb hgraph (hLp hFU) a.poissonU hq hq2,
    finite_C4_poisson_global_W2_lower hΩ hb hgraph (hLp hFV) a.poissonV hq hq2⟩

end RadialPower.NonlinearFixedPoint
