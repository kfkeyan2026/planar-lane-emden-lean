import RobinMinimumQuotientPairing
import LeastEnergyOriginalExistence

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace PlanarPDE.RobinMinimum
open GreenQuotient LeastEnergy LeastEnergy.Actual
  RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- The genuine least energy identifies the actual full-Lp quotient with
the corresponding power of the same physical energy. -/
theorem actual_least_energy_quotient_power (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region) {p q : ℝ} (hp : 2≤p) (hq : 2≤q)
    (Z : Solution D p q) (hZ : IsLeastEnergy Z) :
    0<solutionEnergy Z ∧ 0<domainGreenQuotient D hg p q hp hq ∧
      (solutionEnergy Z)^(1-(1/(p+1)+1/(q+1)))=domainGreenQuotient D hg p q hp hq := by
  have hE := (positive_solution_quotient D hg hp hq Z).1
  obtain ⟨_C,_hC,hSall,_hlim⟩ := original_green_quotient_quantitative D hg
  have hS := (hSall p q hp hq).1
  have hd : 0<1-(1/(p+1)+1/(q+1)) := by
    linarith [(exponent_sigma_bounds hp hq).2]
  refine ⟨hE,hS,?_⟩
  rw [actual_least_energy_eq_quotient D hg hconn hp hq Z hZ,quotientEnergy,
    ←Real.rpow_mul hS.le,one_div_mul_cancel hd.ne',Real.rpow_one]

/-- Every full-source pair with no larger than the actual nonlinear-source
norms has Green pairing at most the same least energy. No variational
maximality or operator bound is assumed. -/
theorem actual_least_energy_pairing_bound (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region) {p q : ℝ} (hp : 2≤p) (hq : 2≤q)
    (Z : Solution D p q) (hZ : IsLeastEnergy Z) :
    letI : IsFiniteMeasure (volume.restrict D.region) :=
      isFiniteMeasure_restrict.mpr
        (D.compact.isBounded.subset subset_closure).measure_lt_top.ne
    letI : Fact (1≤ENNReal.ofReal ((p+1)/p)) := ⟨quotient_source_exponent hp⟩
    letI : Fact (1≤ENNReal.ofReal (q+1)) := ⟨quotient_target_exponent hq⟩
    letI : Fact (1≤ENNReal.ofReal ((q+1)/q)) := ⟨quotient_source_exponent hq⟩
    let T := greenLpOperator D.isOpen (D.compact.isBounded.subset subset_closure) hg
      (ENNReal.ofReal ((p+1)/p)) (ENNReal.ofReal (q+1))
    ∀f : Lp ℝ (ENNReal.ofReal ((p+1)/p)) (volume.restrict D.region),
    ∀g : Lp ℝ (ENNReal.ofReal ((q+1)/q)) (volume.restrict D.region),
      ‖f‖≤(solutionEnergy Z)^(p/(p+1)) →
      ‖g‖≤(solutionEnergy Z)^(q/(q+1)) →
      (∫x in D.region,T f x*g x) ≤ solutionEnergy Z := by
  let hb := D.compact.isBounded.subset subset_closure
  let : IsFiniteMeasure (volume.restrict D.region) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : Fact (1≤ENNReal.ofReal ((p+1)/p)) := ⟨quotient_source_exponent hp⟩
  let : Fact (1≤ENNReal.ofReal (q+1)) := ⟨quotient_target_exponent hq⟩
  let : Fact (1≤ENNReal.ofReal ((q+1)/q)) := ⟨quotient_source_exponent hq⟩
  dsimp only
  intro f g hf hg'
  have hp0 : 0<p := by linarith
  have hq0 : 0<q := by linarith
  have hq1 : 0<q+1 := by linarith
  have hsps : ((q+1)/q).HolderConjugate (q+1) := by
    apply Real.holderConjugate_iff.mpr
    refine ⟨(lt_div_iff₀ hq0).mpr (by linarith),?_⟩
    field_simp
  let : ENNReal.HolderConjugate (ENNReal.ofReal (q+1)) (ENNReal.ofReal ((q+1)/q)) :=
    hsps.symm.ennrealOfReal
  let T := greenLpOperator D.isOpen hb hg (ENNReal.ofReal ((p+1)/p)) (ENNReal.ofReal (q+1))
  let B := realLpPairing (volume.restrict D.region)
    (ENNReal.ofReal (q+1)) (ENNReal.ofReal ((q+1)/q))
  obtain ⟨hE,hS,he⟩ := actual_least_energy_quotient_power D hg hconn hp hq Z hZ
  have hS' : 0<normQuotientInf T := hS
  have hh := quotient_mul_pairing_le T B
    (realLpPairing_bound (volume.restrict D.region) _ _) hS'.le f g
  have hn : ‖f‖*‖g‖≤(solutionEnergy Z)^(p/(p+1))*(solutionEnergy Z)^(q/(q+1)) :=
    mul_le_mul hf hg' (norm_nonneg g) (Real.rpow_nonneg hE.le _)
  have hprod : (solutionEnergy Z)^(p/(p+1))*(solutionEnergy Z)^(q/(q+1))=
      domainGreenQuotient D hg p q hp hq*solutionEnergy Z := by
    rw [←Real.rpow_add hE,←he]
    have heq : p/(p+1)+q/(q+1)=(1-(1/(p+1)+1/(q+1)))+1 := by
      field_simp
      ring
    rw [heq,Real.rpow_add hE,Real.rpow_one]
  have hfin := hh.trans (hn.trans_eq hprod)
  change domainGreenQuotient D hg p q hp hq*B (T f) g≤
    domainGreenQuotient D hg p q hp hq*solutionEnergy Z at hfin
  have hval := (mul_le_mul_iff_right₀ hS).mp hfin
  simpa only [B,realLpPairing_apply] using hval

end PlanarPDE.RobinMinimum
