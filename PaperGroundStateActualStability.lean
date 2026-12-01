import PaperGroundStateMinimizerStability
import PaperBoundedGreenOperator

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open PlanarPDE PlanarPDE.NormalizedBoundary
open PlanarPDE.LeastEnergy PlanarPDE.LeastEnergy.Actual
open RadialPower.ProjectionWeak RadialPower.ProjectedLinear RadialPower.SignedGreen
open scoped ENNReal Topology
namespace PlanarArxiv.GroundStateIndex
open GreenOperator

private theorem poisson_source_congr {Ω:Set PlanarPDE.Plane} {a b w:PlanarPDE.Plane→ℝ}
    (hw:IsH01Poisson Ω a w) (he:a=ᵐ[volume.restrict Ω]b):IsH01Poisson Ω b w:=by
  refine ⟨hw.1,?_⟩
  intro ww φ hφ wφ
  obtain ⟨hi,hh⟩:=hw.2 ww φ hφ wφ
  have he':(fun x=>a x*φ x)=ᵐ[volume.restrict Ω]fun x=>b x*φ x:=
    he.mono fun x hx=>congrArg (fun t=>t*φ x) hx
  exact ⟨hi.congr he',hh.trans (integral_congr_ae he')⟩

/-- The weighted stability of an original least-energy positive solution.
The perturbation is every essentially bounded multiplier, and `w` is any
actual H01 Poisson representative of the perturbed source. -/
theorem actual_least_energy_weighted_stability (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (hconn:IsPreconnected D.region) {p q:ℝ} (hp:2≤p) (hq:2≤q)
    (Z:Solution D p q) (hZ:IsLeastEnergy Z)
    {k w:PlanarPDE.Plane→ℝ} (hk:MemLp k ∞ (volume.restrict D.region))
    (hw:IsH01Poisson D.region (fun x=>(Z.v x)^p*k x) w)
    (horth:(∫x in D.region,(Z.v x)^(p+1)*k x)=0) :
    q*(∫x in D.region,(Z.u x)^(q-1)*w x^2)≤
      (1/p)*(∫x in D.region,(Z.v x)^(p+1)*k x^2) := by
  let μ:=volume.restrict D.region
  let : IsFiniteMeasure μ:=isFiniteMeasure_restrict.mpr
    (D.compact.isBounded.subset subset_closure).measure_lt_top.ne
  have hp0:0<p:=by linarith
  have hq0:0<q:=by linarith
  have hr:1<(p+1)/p:=(lt_div_iff₀ hp0).mpr (by linarith)
  have hs:2<q+1:=by linarith
  let : Fact (1≤ENNReal.ofReal ((p+1)/p)):=⟨by
    rw[←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hr.le⟩
  let : Fact (1≤ENNReal.ofReal (q+1)):=⟨by
    rw[←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)⟩
  have hfTop:= (ClassicalH01.solution_sources_memLp D hp0 hq0 Z ∞).1
  have hhTop:MemLp (fun x=>(Z.v x)^p*k x) ∞ μ:=hk.mul hfTop
  have hfr:MemLp (fun x=>(Z.v x)^p) (ENNReal.ofReal ((p+1)/p)) μ:=
    hfTop.mono_exponent le_top
  have hhr:MemLp (fun x=>(Z.v x)^p*k x) (ENNReal.ofReal ((p+1)/p)) μ:=
    hhTop.mono_exponent le_top
  let f:=hfr.toLp (fun x=>(Z.v x)^p)
  let h:=hhr.toLp (fun x=>(Z.v x)^p*k x)
  let hTop:=hhTop.toLp (fun x=>(Z.v x)^p*k x)
  let W:=potential D hg hTop
  have hW0:=boundedGreenOperator_poisson D hg hTop
  have hW:IsH01Poisson D.region (fun x=>(Z.v x)^p*k x) W:=
    poisson_source_congr hW0 hhTop.coeFn_toLp
  have hwW:w=ᵐ[μ]W:=hw.ae_unique D.isOpen (D.compact.isBounded.subset subset_closure) hW
  have hWc:= (boundedGreenOperator_continuous_zero D hg hTop).1
  have hWTop:MemLp W ∞ μ:=ClassicalH01.continuous_closed_memLp D hWc.continuousOn ∞
  have huTop:MemLp Z.u ∞ μ:=ClassicalH01.continuous_closed_memLp D Z.continuous_u ∞
  have hkb:=memLp_top_ae_abs_bound hk
  have huB:=memLp_top_ae_abs_bound huTop
  have hWB:=memLp_top_ae_abs_bound hWTop
  let M:ℝ:=(eLpNorm Z.u ∞ μ).toReal+(eLpNorm W ∞ μ).toReal
  have hub:∀ᵐx∂μ,‖Z.u x‖≤M ∧ ‖W x‖≤M:=by
    filter_upwards [huB,hWB] with x hx hy
    constructor <;> dsimp[M] <;> linarith [ENNReal.toReal_nonneg (a:=eLpNorm Z.u ∞ μ),ENNReal.toReal_nonneg (a:=eLpNorm W ∞ μ)]
  obtain ⟨hfu,hnf,hnu⟩:=solution_source_norms D hg hp hq Z f hfr.coeFn_toLp
  obtain ⟨hfne,hmin⟩:=least_energy_source_attains_quotient D hg hconn hp hq Z hZ f hfr.coeFn_toLp
  have hhW:operator D hg hp hq h=ᵐ[μ]W:=by
    filter_upwards [operator_ae D hg hp hq h] with x hx
    exact hx.trans (potential_congr D hg (hhr.coeFn_toLp.trans hhTop.coeFn_toLp.symm) x)
  have hE:0<solutionEnergy Z:= (positive_solution_quotient D hg hp hq Z).1
  have hfn:‖f‖^((p+1)/p)=solutionEnergy Z:=by
    rw[hnf,←Real.rpow_mul hE.le]
    rw[show p/(p+1)*((p+1)/p)=1 by field_simp]
    exact Real.rpow_one _
  have hun:‖operator D hg hp hq f‖^(q+1)=solutionEnergy Z:=by
    rw[hnu,←Real.rpow_mul hE.le,one_div_mul_cancel (by linarith :q+1≠0),Real.rpow_one]
  have hf0:∀ᵐx∂μ,0≤(Z.v x)^p:=by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    exact Real.rpow_nonneg (Z.positive_v x hx).le p
  have hu0:∀ᵐx∂μ,0≤Z.u x:=by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    exact (Z.positive_u x hx).le
  have horthW:(∫x,(Z.u x)^(q+1-1)*W x∂μ)=0:=by
    rw[show q+1-1=q by ring]
    rw[(isH01Poisson_reciprocity hW (ClassicalH01.solution_isH01Poisson D hp0 hq0 Z).2).2.2.symm]
    calc
      (∫x,((Z.v x)^p*k x)*Z.v x∂μ)=∫x,(Z.v x)^(p+1)*k x∂μ:=by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
        rw[Real.rpow_add (Z.positive_v x hx),Real.rpow_one]
        ring
      _=0:=horth
  have hb:=minimizer_multiplicative_stability μ hr hs (operator D hg hp hq)
    (operator_injective D hg hp hq) f h hfne hmin hfr.coeFn_toLp hhr.coeFn_toLp
    hfu hhW hf0 hu0 hk.aestronglyMeasurable ENNReal.toReal_nonneg hE hkb hub hfn hun horthW
  have hleft:(∫x,(Z.u x)^(q+1-2)*W x^2∂μ)=∫x,(Z.u x)^(q-1)*w x^2∂μ:=by
    rw[show q+1-2=q-1 by ring]
    exact integral_congr_ae (hwW.mono fun x hx=>by dsimp only; rw[hx])
  have hright:(∫x,((Z.v x)^p)^((p+1)/p)*k x^2∂μ)=∫x,(Z.v x)^(p+1)*k x^2∂μ:=by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    rw[←Real.rpow_mul (Z.positive_v x hx).le,show p*((p+1)/p)=p+1 by field_simp]
  rw[hleft,hright,show q+1-1=q by ring,show (p+1)/p-1=1/p by field_simp; ring] at hb
  exact hb

end PlanarArxiv.GroundStateIndex
