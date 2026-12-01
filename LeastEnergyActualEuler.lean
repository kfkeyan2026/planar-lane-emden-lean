import LeastEnergyDualEuler
import LeastEnergyLpReciprocity
import LeastEnergyActualMinimizer

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology
namespace PlanarPDE.LeastEnergy
open GreenQuotient RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- Euler's equation for the actual attained full-source Green quotient.
The true two inverse operators and their reciprocity are supplied internally. -/
theorem actual_normalized_minimizer_euler (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (p q : ℝ) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    letI : IsFiniteMeasure (volume.restrict D.region) :=
      isFiniteMeasure_restrict.mpr
        (D.compact.isBounded.subset subset_closure).measure_lt_top.ne
    letI : Fact (1 ≤ ENNReal.ofReal ((p+1)/p)) := ⟨quotient_source_exponent hp⟩
    letI : Fact (1 ≤ ENNReal.ofReal (q+1)) := ⟨quotient_target_exponent hq⟩
    letI : Fact (1 ≤ ENNReal.ofReal ((q+1)/q)) := ⟨quotient_source_exponent hq⟩
    letI : Fact (1 ≤ ENNReal.ofReal (p+1)) := ⟨quotient_target_exponent hp⟩
    let T := greenLpOperator D.isOpen (D.compact.isBounded.subset subset_closure) hg
      (ENNReal.ofReal ((p+1)/p)) (ENNReal.ofReal (q+1))
    let A := greenLpOperator D.isOpen (D.compact.isBounded.subset subset_closure) hg
      (ENNReal.ofReal ((q+1)/q)) (ENNReal.ofReal (p+1))
    ∀f : Lp ℝ (ENNReal.ofReal ((p+1)/p)) (volume.restrict D.region),
      ‖T f‖ = 1 → ‖f‖ = domainGreenQuotient D hg p q hp hq →
      (∀ᵐx∂volume.restrict D.region,0 ≤ f x) →
      (∀ᵐx∂volume.restrict D.region,0 ≤ T f x) →
      ∃g : Lp ℝ (ENNReal.ofReal ((q+1)/q)) (volume.restrict D.region),
        (∀ᵐx∂volume.restrict D.region,g x = T f x^q) ∧
        ∀ᵐx∂volume.restrict D.region,
          f x^(1/p) = (domainGreenQuotient D hg p q hp hq)^((p+1)/p)*A g x := by
  let hb := D.compact.isBounded.subset subset_closure
  let : IsFiniteMeasure (volume.restrict D.region) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : Fact (1 ≤ ENNReal.ofReal ((p+1)/p)) := ⟨quotient_source_exponent hp⟩
  let : Fact (1 ≤ ENNReal.ofReal (q+1)) := ⟨quotient_target_exponent hq⟩
  let : Fact (1 ≤ ENNReal.ofReal ((q+1)/q)) := ⟨quotient_source_exponent hq⟩
  let : Fact (1 ≤ ENNReal.ofReal (p+1)) := ⟨quotient_target_exponent hp⟩
  dsimp only
  intro f hun hfn hposf hposu
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hp1 : 0 < p+1 := by linarith
  have hq1 : 0 < q+1 := by linarith
  have hr : 1 < (p+1)/p := (lt_div_iff₀ hp0).mpr (by linarith)
  have hsp : 1 < (q+1)/q := (lt_div_iff₀ hq0).mpr (by linarith)
  have hrrp : ((p+1)/p).HolderConjugate (p+1) := by
    apply Real.holderConjugate_iff.mpr
    refine ⟨hr,?_⟩
    field_simp
  have hsps : ((q+1)/q).HolderConjugate (q+1) := by
    apply Real.holderConjugate_iff.mpr
    refine ⟨hsp,?_⟩
    field_simp
  let : ENNReal.HolderConjugate (ENNReal.ofReal ((p+1)/p)) (ENNReal.ofReal (p+1)) :=
    hrrp.ennrealOfReal
  let : ENNReal.HolderConjugate (ENNReal.ofReal (q+1)) (ENNReal.ofReal ((q+1)/q)) :=
    hsps.symm.ennrealOfReal
  let L := diam (closure D.region)+1
  have hL : 0 < L := by dsimp [L]; positivity
  have hdiam : ∀x∈closure D.region,∀y∈D.region,‖x-y‖ < L := by
    intro x hx y hy
    rw [←dist_eq_norm]
    exact (dist_le_diam_of_mem D.compact.isBounded hx (subset_closure hy)).trans_lt
      (by dsimp [L]; linarith)
  have hbr := boundedGreenToLp_has_norm_bound D.isOpen hb hg hL hr
    (original_young_exponents hp hq).2.2.2.1 hdiam
  have hba := boundedGreenToLp_has_norm_bound D.isOpen hb hg hL hsp
    (original_young_exponents hq hp).2.2.2.1 hdiam
  have hS : 0 < domainGreenQuotient D hg p q hp hq := by
    obtain ⟨_,_,_,hS,_,_⟩ := actual_nonnegative_normalized_minimizer D hg p q hp hq
    exact hS
  obtain ⟨g,hgpow,hfpower⟩ := normalized_minimizer_dual_euler (volume.restrict D.region)
    hrrp hsps.symm
    (greenLpOperator D.isOpen hb hg (ENNReal.ofReal ((p+1)/p)) (ENNReal.ofReal (q+1)))
    (greenLpOperator D.isOpen hb hg (ENNReal.ofReal ((q+1)/q)) (ENNReal.ofReal (p+1)))
    (greenLpOperator_injective D.isOpen hb hg _ _ ENNReal.ofReal_ne_top hbr)
    (fun h g => greenLpOperator_reciprocity D.isOpen hb hg _ _ _ _
      ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hbr hba h g)
    f hS hfn hun hposf hposu
  have hdiff : (p+1)/p-1 = 1/p := by field_simp; ring
  refine ⟨g,?_,?_⟩
  · simpa only [add_sub_cancel_right] using hgpow
  · simpa only [hdiff,domainGreenQuotient,pdeGreenQuotient,greenQuotient,hb] using hfpower

end PlanarPDE.LeastEnergy
