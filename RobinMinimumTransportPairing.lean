import RobinMinimumActualSources
import RobinMinimumTransportMeasure

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace PlanarPDE.RobinMinimum
open GreenQuotient LeastEnergy LeastEnergy.Actual
  RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- Pulling back the two actual nonlinear sources by the same genuine
area transport preserves their exact norms and cannot increase their
actual Green pairing. The original pair really attains the energy. -/
theorem actual_transport_sources_pairing (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region) {p q : ℝ} (hp : 2≤p) (hq : 2≤q)
    (Z : Solution D p q) (hZ : IsLeastEnergy Z)
    {a b : Plane} (Φ : AreaTransport D.region a b) :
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
      let fΦ := Lp.compMeasurePreserving Φ.map.symm Φ.inverse_preserves_domain f
      let gΦ := Lp.compMeasurePreserving Φ.map.symm Φ.inverse_preserves_domain g
      (∀ᵐx∂volume.restrict D.region,f x=(Z.v x)^p) ∧
      (∀ᵐx∂volume.restrict D.region,g x=(Z.u x)^q) ∧
      (∀ᵐx∂volume.restrict D.region,fΦ x=(Z.v (Φ.map.symm x))^p) ∧
      (∀ᵐx∂volume.restrict D.region,gΦ x=(Z.u (Φ.map.symm x))^q) ∧
      ‖fΦ‖=‖f‖ ∧ ‖gΦ‖=‖g‖ ∧
      ‖f‖=(solutionEnergy Z)^(p/(p+1)) ∧
      ‖g‖=(solutionEnergy Z)^(q/(q+1)) ∧
      (∫x in D.region,T f x*g x)=solutionEnergy Z ∧
      (∫x in D.region,T fΦ x*gΦ x)-(∫x in D.region,T f x*g x)≤0 := by
  let hb := D.compact.isBounded.subset subset_closure
  let : IsFiniteMeasure (volume.restrict D.region) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : Fact (1≤ENNReal.ofReal ((p+1)/p)) := ⟨quotient_source_exponent hp⟩
  let : Fact (1≤ENNReal.ofReal (q+1)) := ⟨quotient_target_exponent hq⟩
  let : Fact (1≤ENNReal.ofReal ((q+1)/q)) := ⟨quotient_source_exponent hq⟩
  dsimp only
  obtain ⟨f,g,hf,hg',_hTf,hfn,hgn,hpair⟩ := actual_nonlinear_sources_pairing D hg hp hq Z
  let fΦ := Lp.compMeasurePreserving Φ.map.symm Φ.inverse_preserves_domain f
  let gΦ := Lp.compMeasurePreserving Φ.map.symm Φ.inverse_preserves_domain g
  have hfn' : ‖fΦ‖=‖f‖ := Lp.norm_compMeasurePreserving f Φ.inverse_preserves_domain
  have hgn' : ‖gΦ‖=‖g‖ := Lp.norm_compMeasurePreserving g Φ.inverse_preserves_domain
  have hf' : ∀ᵐx∂volume.restrict D.region,fΦ x=(Z.v (Φ.map.symm x))^p :=
    (Lp.coeFn_compMeasurePreserving f Φ.inverse_preserves_domain).trans
      (Φ.inverse_preserves_domain.quasiMeasurePreserving.ae_eq hf)
  have hg'' : ∀ᵐx∂volume.restrict D.region,gΦ x=(Z.u (Φ.map.symm x))^q :=
    (Lp.coeFn_compMeasurePreserving g Φ.inverse_preserves_domain).trans
      (Φ.inverse_preserves_domain.quasiMeasurePreserving.ae_eq hg')
  have hle := actual_least_energy_pairing_bound D hg hconn hp hq Z hZ fΦ gΦ
    (hfn'.trans hfn).le (hgn'.trans hgn).le
  refine ⟨f,g,hf,hg',hf',hg'',hfn',hgn',hfn,hgn,hpair,?_⟩
  rw [hpair]
  exact sub_nonpos.mpr hle

end PlanarPDE.RobinMinimum
