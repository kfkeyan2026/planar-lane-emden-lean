import PaperMinimumEnergy
import RobinMinimumQuotientPairing
import RobinMinimumTransportMeasure

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane
open PlanarPDE PlanarPDE.NormalizedBoundary
open PlanarPDE.GreenQuotient PlanarPDE.LeastEnergy PlanarPDE.LeastEnergy.Actual PlanarPDE.EnergyGrowth
  RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- The literal nonlinear sources of any actual positive solution belong to
the two required complete Lp spaces. Their actual Green pairing is the same
physical energy, and both norms are computed from the true energy identity. -/
theorem actual_nonlinear_sources_pairing (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {p q : ℝ} (hp : 2≤p) (hq : 2≤q) (Z : Solution D p q) :
    letI : IsFiniteMeasure (volume.restrict D.region) :=
      isFiniteMeasure_restrict.mpr
        (D.compact.isBounded.subset subset_closure).measure_lt_top.ne
    letI : Fact (1≤ENNReal.ofReal ((p+1)/p)) := ⟨quotient_source_exponent hp⟩
    letI : Fact (1≤ENNReal.ofReal (q+1)) := ⟨quotient_target_exponent hq⟩
    letI : Fact (1≤ENNReal.ofReal ((q+1)/q)) := ⟨quotient_source_exponent hq⟩
    let T := GreenOperator.operator D hg hp hq
    ∃f : Lp ℝ (ENNReal.ofReal ((p+1)/p)) (volume.restrict D.region),
    ∃g : Lp ℝ (ENNReal.ofReal ((q+1)/q)) (volume.restrict D.region),
      (∀ᵐx∂volume.restrict D.region,f x=(Z.v x)^p) ∧
      (∀ᵐx∂volume.restrict D.region,g x=(Z.u x)^q) ∧
      (∀ᵐx∂volume.restrict D.region,T f x=Z.u x) ∧
      ‖f‖=(solutionEnergy Z)^(p/(p+1)) ∧
      ‖g‖=(solutionEnergy Z)^(q/(q+1)) ∧
      (∫x in D.region,T f x*g x)=solutionEnergy Z := by
  let hb := D.compact.isBounded.subset subset_closure
  let : IsFiniteMeasure (volume.restrict D.region) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : Fact (1≤ENNReal.ofReal ((p+1)/p)) := ⟨quotient_source_exponent hp⟩
  let : Fact (1≤ENNReal.ofReal (q+1)) := ⟨quotient_target_exponent hq⟩
  let : Fact (1≤ENNReal.ofReal ((q+1)/q)) := ⟨quotient_source_exponent hq⟩
  dsimp only
  let μ := volume.restrict D.region
  have hp0 : 0<p := by linarith
  have hq0 : 0<q := by linarith
  have hp1 : 0<p+1 := by linarith
  have hq1 : 0<q+1 := by linarith
  have huM : AEStronglyMeasurable Z.u μ :=
    (Z.continuous_u.mono subset_closure).aestronglyMeasurable D.isOpen.measurableSet
  have hvM : AEStronglyMeasurable Z.v μ :=
    (Z.continuous_v.mono subset_closure).aestronglyMeasurable D.isOpen.measurableSet
  have hu0 : 0≤ᵐ[μ] Z.u := by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    exact (Z.positive_u x hx).le
  have hv0 : 0≤ᵐ[μ] Z.v := by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    exact (Z.positive_v x hx).le
  have huB : ∀ᵐx∂μ,Z.u x≤peak D Z.u := by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    exact le_peak D Z.continuous_u (subset_closure hx)
  have hvB : ∀ᵐx∂μ,Z.v x≤peak D Z.v := by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    exact le_peak D Z.continuous_v (subset_closure hx)
  have hfM : MemLp (fun x=>(Z.v x)^p) ∞ μ :=
    bounded_power_source_memLp hvM hv0 hvB hp0.le ∞
  have hgM : MemLp (fun x=>(Z.u x)^q) ∞ μ :=
    bounded_power_source_memLp huM hu0 huB hq0.le ∞
  have hfR := hfM.mono_exponent (le_top : ENNReal.ofReal ((p+1)/p) ≤ ∞)
  have hgR := hgM.mono_exponent (le_top : ENNReal.ofReal ((q+1)/q) ≤ ∞)
  let f := hfR.toLp (fun x=>(Z.v x)^p)
  let g := hgR.toLp (fun x=>(Z.u x)^q)
  have hf : (f:Plane→ℝ)=ᵐ[μ] fun x=>(Z.v x)^p := hfR.coeFn_toLp
  have hgg : (g:Plane→ℝ)=ᵐ[μ] fun x=>(Z.u x)^q := hgR.coeFn_toLp
  let T := GreenOperator.operator D hg hp hq
  have hsrc : ∀ᵐ x ∂μ, -Laplacian.laplacian Z.u x = f x := by
    filter_upwards [hf,ae_restrict_mem D.isOpen.measurableSet] with x hx hΩ
    exact (Z.equation_u x hΩ).trans hx.symm
  have hrep := GreenOperator.classical_representation D hg hp f
    Z.continuous_u Z.boundary_u Z.smooth_u hsrc
  have hTf : (T f:Plane→ℝ)=ᵐ[μ] Z.u := by
    filter_upwards [GreenOperator.operator_ae D hg hp hq f,
      ae_restrict_mem D.isOpen.measurableSet] with x hx hΩ
    exact hx.trans (hrep (subset_closure hΩ)).symm
  obtain ⟨_hiG,hEV,hVU⟩ := PlanarArxiv.LevelTest.solution_energy D
    (by linarith : 1<p) (by linarith : 1<q) Z
  have hfNorm : ‖f‖=(solutionEnergy Z)^(p/(p+1)) := by
    rw [Lp.norm_def,eLpNorm_congr_ae hf,
      positive_power_realLpNorm (div_pos hp1 hp0) hvM hv0]
    have he : p*((p+1)/p)=p+1 := by field_simp
    have hi : 1/((p+1)/p)=p/(p+1) := by field_simp
    rw [he,hi,←hEV]
    rfl
  have hgNorm : ‖g‖=(solutionEnergy Z)^(q/(q+1)) := by
    rw [Lp.norm_def,eLpNorm_congr_ae hgg,
      positive_power_realLpNorm (div_pos hq1 hq0) huM hu0]
    have he : q*((q+1)/q)=q+1 := by field_simp
    have hi : 1/((q+1)/q)=q/(q+1) := by field_simp
    rw [he,hi,←hVU,←hEV]
    rfl
  refine ⟨f,g,hf,hgg,hTf,hfNorm,hgNorm,?_⟩
  calc
    (∫x in D.region,T f x*g x)=∫x in D.region,(Z.u x)^(q+1) := by
      apply integral_congr_ae
      filter_upwards [hTf,hgg,ae_restrict_mem D.isOpen.measurableSet] with x hx hy hxΩ
      rw [hx,hy,Real.rpow_add (Z.positive_u x hxΩ),Real.rpow_one]
      ring
    _=solutionEnergy Z := hVU.symm.trans hEV.symm

end PlanarArxiv.Concentration

