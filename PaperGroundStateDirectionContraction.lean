import PaperGroundStateWeightedSystem
import PaperGroundStateHyperplaneDensity

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal Topology
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE PlanarPDE.NormalizedBoundary PlanarPDE.LeastEnergy
open RadialPower.ProjectionWeak GroundStateIndex

private theorem poisson_source_ae {Ω:Set PlanarPDE.Plane} {a b w:PlanarPDE.Plane→ℝ}
    (hw:IsH01Poisson Ω a w) (he:a=ᵐ[volume.restrict Ω]b):IsH01Poisson Ω b w:=by
  refine ⟨hw.1,?_⟩
  intro ww φ hφ wφ
  obtain ⟨hi,hh⟩:=hw.2 ww φ hφ wφ
  have hh':(fun x=>a x*φ x)=ᵐ[volume.restrict Ω]fun x=>b x*φ x:=
    he.mono fun x hx=>congrArg (fun t=>t*φ x) hx
  exact ⟨hi.congr hh',hh.trans (integral_congr_ae hh')⟩

/-- The actual Birman--Schwinger operator contracts each bounded
multiplicative direction in the exact source orthogonal hyperplane. -/
theorem direction_contraction (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (hconn:IsPreconnected D.region) {p q:ℝ} (hp:2≤p) (hq:2≤q)
    (Z:Solution D p q) (hZ:IsLeastEnergy Z)
    (k:Lp ℝ ∞ (volume.restrict D.region))
    (horth:inner ℝ (stateV D Z hp)
      (boundedDirections (volume.restrict D.region) (stateV D Z hp) k)=0):
    ‖birmanSchwinger D Z hp hq (boundedDirections (volume.restrict D.region) (stateV D Z hp) k)‖≤
      ‖boundedDirections (volume.restrict D.region) (stateV D Z hp) k‖:=by
  let μ:=volume.restrict D.region
  let : IsFiniteMeasure μ:=isFiniteMeasure_restrict.mpr
    (D.compact.isBounded.subset subset_closure).measure_lt_top.ne
  have hp0:0<p:=by linarith
  have hq0:0<q:=by linarith
  have hv:∀ᵐx∂μ,0<Z.v x:=by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    exact Z.positive_v x hx
  have hu:∀ᵐx∂μ,0<Z.u x:=by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    exact Z.positive_u x hx
  have htop:MemLp (fun x=>(Z.v x)^p*k x) ∞ μ:=
    (Lp.memLp k).mul (ClassicalH01.solution_sources_memLp D hp0 hq0 Z ∞).1
  have htwo:MemLp (fun x=>(Z.v x)^p*k x) 2 μ:=htop.mono_exponent le_top
  let f:=htwo.toLp (fun x=>(Z.v x)^p*k x)
  let j:=valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure)
  let w:=j (j.adjoint f)
  have hw:IsH01Poisson D.region (fun x=>(Z.v x)^p*k x) w:=
    poisson_source_ae (valueMap_adjoint_poisson D.isOpen
      (D.compact.isBounded.subset subset_closure) f) htwo.coeFn_toLp
  rw[statePower_direction_inner μ hv _ (stateV_ae D Z hp)] at horth
  have hst:=actual_least_energy_weighted_stability D hg hconn hp hq Z hZ (Lp.memLp k) hw horth
  have he:birmanSchwinger D Z hp hq (boundedDirections μ (stateV D Z hp) k)=
      Real.sqrt p • rootU D Z hq w:=by
    rw[birmanSchwinger_apply]
    change rootU D Z hq (j (j.adjoint (mulL2 μ _ _ (boundedDirections μ (stateV D Z hp) k))))=_
    rw[rootPower_on_direction μ hv _ _ (stateV_ae D Z hp) k f htwo.coeFn_toLp]
    simp only[map_smul]
    rfl
  have hn:‖birmanSchwinger D Z hp hq (boundedDirections μ (stateV D Z hp) k)‖^2=
      p*(q*(∫x,(Z.u x)^(q-1)*w x^2∂μ)):=by
    rw[he,norm_smul,mul_pow,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hp0.le]
    change p*‖mulL2 μ (fun x=>rootPower q (Z.u x)) _ w‖^2=_
    rw[rootPower_multiplier_norm μ q hq0.le hu]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw[hn,statePower_direction_norm μ hv _ (stateV_ae D Z hp)]
  have hh:=mul_le_mul_of_nonneg_left hst hp0.le
  simpa only[←mul_assoc,mul_one_div_cancel hp0.ne',one_mul] using hh

/-- Density plus the explicit rank-one correction gives contraction on
the entire physical L² hyperplane, with no restriction on test support. -/
theorem actual_hyperplane_contraction (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (hconn:IsPreconnected D.region) {p q:ℝ} (hp:2≤p) (hq:2≤q)
    (Z:Solution D p q) (hZ:IsLeastEnergy Z) :
    ∀x:Lp ℝ 2 (volume.restrict D.region),inner ℝ (stateV D Z hp) x=0→
      ‖birmanSchwinger D Z hp hq x‖≤‖x‖:=by
  let μ:=volume.restrict D.region
  let : IsFiniteMeasure μ:=isFiniteMeasure_restrict.mpr
    (D.compact.isBounded.subset subset_closure).measure_lt_top.ne
  have hc:MemLp (fun _:PlanarPDE.Plane=>(1:ℝ)) ∞ μ:=memLp_const 1
  let one:=hc.toLp (fun _=>1)
  have hone:boundedDirections μ (stateV D Z hp) one=stateV D Z hp:=by
    apply Lp.ext
    filter_upwards [boundedDirections_ae μ (stateV D Z hp) one,hc.coeFn_toLp] with x hx hy
    rw[hx,hy,mul_one]
  have hne:stateV D Z hp≠0:=by
    intro hz
    have hnorm:‖stateV D Z hp‖^2=PlanarPDE.LeastEnergy.Actual.solutionEnergy Z:=
      (states_norm_sq D Z hp hq).1
    rw[hz,norm_zero,zero_pow (by decide)] at hnorm
    have hpE:0<PlanarPDE.LeastEnergy.Actual.solutionEnergy Z:=
      (GreenOperator.positive_solution_quotient D hg hp hq Z).1
    linarith
  exact contraction_hyperplane_of_denseRange (boundedDirections μ (stateV D Z hp))
    (boundedDirections_dense μ _ (stateV_pos D Z hp)) one hone hne
    (birmanSchwinger D Z hp hq) (direction_contraction D hg hconn hp hq Z hZ)

end PlanarArxiv.GroundStateEnergy
