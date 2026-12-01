import PaperTransportPairingDifference

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarPDE PlanarPDE.NormalizedBoundary
open PlanarPDE.GreenQuotient PlanarPDE.LeastEnergy PlanarPDE.LeastEnergy.Actual
open PlanarPDE.RobinMinimum
open scoped ENNReal Topology
namespace PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

private theorem pairing_gap_algebra {B E M d : ℝ} (hM : 0<M) (hME : M ≤ E)
    (_hd : 0<d) (hd1 : d ≤ 1) (hB : M^d*B ≤ E^(1+d)) :
    B-E ≤ (E/M)*(E-M) := by
  have hE := hM.trans_le hME
  have ht : 1 ≤ E/M := (le_div_iff₀ hM).mpr (by simpa using hME)
  have ht0 : 0 ≤ E/M := (zero_le_one.trans ht)
  have hr := Real.rpow_le_rpow_of_exponent_le ht hd1
  rw [Real.rpow_one] at hr
  have hdiv : E^(1+d)/M^d=E*(E/M)^d := by
    rw [Real.rpow_add hE,Real.rpow_one,Real.div_rpow hE.le hM.le]
    ring
  have hbound : B ≤ E*(E/M) :=
    ((le_div_iff₀ (Real.rpow_pos_of_pos hM d)).mpr (by simpa only [mul_comm] using hB)).trans
      (hdiv ▸ (mul_le_mul_of_nonneg_left hr hE.le))
  have he : E*(E/M)-E=(E/M)*(E-M) := by field_simp
  exact (sub_le_sub_right hbound E).trans_eq he

/-- Transport comparison from the actual quotient and its attained minimum
energy. No maximality or transport comparison is postulated. -/
theorem actual_transport_energy_gap_bound (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region) {p q : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (Z : Solution D p q) {a b : Plane} (Φ : AreaTransport D.region a b) :
    (∫x in D.region,∫y in D.region,
      (Perron.green D hg (Φ.map x) (Φ.map y)-Perron.green D hg x y)*
        (Z.v y)^p*(Z.u x)^q)  ≤ 
      (solutionEnergy Z/minimumEnergy D p q)*(solutionEnergy Z-minimumEnergy D p q) := by
  let μ := volume.restrict D.region
  let r := ENNReal.ofReal ((p+1)/p)
  let s := ENNReal.ofReal (q+1)
  let t := ENNReal.ofReal ((q+1)/q)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (D.compact.isBounded.subset subset_closure).measure_lt_top.ne
  let : Fact (1  ≤  r) := ⟨quotient_source_exponent hp⟩
  let : Fact (1  ≤  s) := ⟨quotient_target_exponent hq⟩
  let : Fact (1  ≤  t) := ⟨quotient_source_exponent hq⟩
  have hq0 : 0<q := by linarith
  have hc : ((q+1)/q).HolderConjugate (q+1) := by
    apply Real.holderConjugate_iff.mpr
    refine ⟨(lt_div_iff₀ hq0).mpr (by linarith),?_⟩
    field_simp
  let : ENNReal.HolderConjugate s t := hc.symm.ennrealOfReal
  obtain ⟨f,g,hf,hgg,_hTf,hnf,hng,hpair⟩ := actual_nonlinear_sources_pairing D hg hp hq Z
  let fΦ := Lp.compMeasurePreserving Φ.map.symm Φ.inverse_preserves_domain f
  let gΦ := Lp.compMeasurePreserving Φ.map.symm Φ.inverse_preserves_domain g
  let T := GreenOperator.operator D hg hp hq
  let B := realLpPairing μ s t
  have hS := ((GreenOperator.lemma_2_3 D hg).choose_spec.2.1 p q hp hq).1
  have hbound := quotient_mul_pairing_le T B (realLpPairing_bound μ s t) hS.le fΦ gΦ
  have hnfΦ : ‖fΦ‖=‖f‖ := Lp.norm_compMeasurePreserving f Φ.inverse_preserves_domain
  have hngΦ : ‖gΦ‖=‖g‖ := Lp.norm_compMeasurePreserving g Φ.inverse_preserves_domain
  have hE := (GreenOperator.positive_solution_quotient D hg hp hq Z).1
  rw [hnfΦ,hngΦ,hnf,hng,←Real.rpow_add hE] at hbound
  have hexp : p/(p+1)+q/(q+1)=1+(1-sigma p q) := by
    unfold sigma
    field_simp
    ring
  rw [hexp] at hbound
  have hmin := minimumEnergy_power_eq_quotient D hg hconn hp hq
  change (minimumEnergy D p q)^(1-sigma p q)=normQuotientInf T at hmin
  rw [←hmin] at hbound
  have hσ := exponent_sigma_bounds hp hq
  have hd : 0<1-sigma p q := by change 0<1-(1/(p+1)+1/(q+1)); linarith [hσ.2]
  have hd1 : 1-sigma p q ≤ 1 := by change 1-(1/(p+1)+1/(q+1)) ≤ 1; linarith [hσ.1]
  have hgap := pairing_gap_algebra (minimumEnergy_pos D hg hconn hp hq)
    (minimumEnergy_le_solution D hg hconn hp hq Z) hd hd1 hbound
  have hpair' : B (T f) g=solutionEnergy Z := by
    rw [realLpPairing_apply]
    exact hpair
  rw [←GreenOperator.transported_pairing_difference D hg hp hq Φ f g hf hgg]
  change B (T fΦ) gΦ-B (T f) g ≤ _
  rw [hpair']
  exact hgap

end PlanarArxiv.Concentration

