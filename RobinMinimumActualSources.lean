import RobinMinimumActualPairing

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace PlanarPDE.RobinMinimum
open GreenQuotient LeastEnergy LeastEnergy.Actual EnergyGrowth
  RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- The literal nonlinear sources of any actual positive solution belong to
the two required complete Lp spaces. Their actual Green pairing is the same
physical energy, and both norms are computed from the true energy identity. -/
theorem actual_nonlinear_sources_pairing (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    {p q : ℝ} (hp : 2≤p) (hq : 2≤q) (Z : Solution D p q) :
    letI : IsFiniteMeasure (volume.restrict D.region) :=
      isFiniteMeasure_restrict.mpr
        (D.compact.isBounded.subset subset_closure).measure_lt_top.ne
    letI : Fact (1≤ENNReal.ofReal ((p+1)/p)) := ⟨quotient_source_exponent hp⟩
    letI : Fact (1≤ENNReal.ofReal (q+1)) := ⟨quotient_target_exponent hq⟩
    letI : Fact (1≤ENNReal.ofReal ((q+1)/q)) := ⟨quotient_source_exponent hq⟩
    let T := greenLpOperator D.isOpen (D.compact.isBounded.subset subset_closure) hg
      (ENNReal.ofReal ((p+1)/p)) (ENNReal.ofReal (q+1))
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
  let fTop := hfM.toLp (fun x=>(Z.v x)^p)
  let gTop := hgM.toLp (fun x=>(Z.u x)^q)
  let f := linftyInclusion μ (ENNReal.ofReal ((p+1)/p)) fTop
  let g := linftyInclusion μ (ENNReal.ofReal ((q+1)/q)) gTop
  have hf : (f:Plane→ℝ)=ᵐ[μ] fun x=>(Z.v x)^p :=
    (linftyInclusion_coeFn μ _ fTop).trans (MemLp.coeFn_toLp hfM)
  have hgg : (g:Plane→ℝ)=ᵐ[μ] fun x=>(Z.u x)^q :=
    (linftyInclusion_coeFn μ _ gTop).trans (MemLp.coeFn_toLp hgM)
  let T := greenLpOperator D.isOpen hb hg (ENNReal.ofReal ((p+1)/p)) (ENNReal.ofReal (q+1))
  have hPoisson := RadialPower.TubeUniqueness.classical_positive_pair_isH01Poisson
    D.isOpen hb hg (by linarith : 1<p) (by linarith : 1<q)
    (fun x hx=>(Z.smooth_u x hx).contDiffWithinAt)
    (fun x hx=>(Z.smooth_v x hx).contDiffWithinAt)
    Z.continuous_u Z.continuous_v Z.boundary_u Z.boundary_v
    (fun x hx=>⟨Z.positive_u x hx,Z.positive_v x hx⟩)
    (fun x hx=>⟨Z.equation_u x hx,Z.equation_v x hx⟩)
  have hrep := boundedDirichletRep_eq_of_poisson D.isOpen hb hg _ hfM Z.continuous_u hPoisson.1
  obtain ⟨_hfRep,hTRep⟩ := bounded_trial_representatives D.isOpen hb hg
    (ENNReal.ofReal ((p+1)/p)) (ENNReal.ofReal (q+1)) hfM
  let R := diam (closure D.region)+1
  have hR : 0<R := by dsimp [R]; positivity
  have hdiam : ∀x∈closure D.region,∀y∈D.region,‖x-y‖<R := by
    intro x hx y hy
    rw [←dist_eq_norm]
    exact (dist_le_diam_of_mem D.compact.isBounded hx (subset_closure hy)).trans_lt
      (by dsimp [R]; linarith)
  have hr : 1<(p+1)/p := (lt_div_iff₀ hp0).mpr (by linarith)
  have hbound := boundedGreenToLp_has_norm_bound D.isOpen hb hg hR hr
    (original_young_exponents hp hq).2.2.2.1 hdiam
  have hTf : (T f:Plane→ℝ)=ᵐ[μ] Z.u := by
    dsimp only [T,f]
    rw [greenLpOperator_on_bounded D.isOpen hb hg _ _ ENNReal.ofReal_ne_top hbound]
    filter_upwards [hTRep,ae_restrict_mem D.isOpen.measurableSet] with x hx hxΩ
    exact hx.trans (hrep (subset_closure hxΩ))
  obtain ⟨_hiV,_hiU,_hiG,hEV,hVU⟩ := classical_solution_energy_identity D hg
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

end PlanarPDE.RobinMinimum
