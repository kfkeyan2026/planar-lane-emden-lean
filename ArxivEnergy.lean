import ArxivConcentration
import LeastEnergyOriginalStatement

set_option autoImplicit false
noncomputable section
open Set Filter Metric MeasureTheory PlanarPDE
open PlanarPDE.GreenQuotient PlanarPDE.LeastEnergy PlanarPDE.LeastEnergy.Actual
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
open scoped Topology ENNReal
namespace PlanarArxiv

/-- The fixed interior trial disk is chosen before either real exponent. -/
private theorem trial_disk (D : Domain)
    (hg : ∀ x∈frontier D.region, C4GraphBoundaryAt D.region x) :
    ∃ d:ℝ, 0<d ∧ ∀ p q:ℝ, ∀ hp:2≤p, ∀ hq:2≤q,
      domainGreenQuotient D hg p q hp hq ≤
        4*Real.pi*Real.exp 1*sigma p q*d^(-sigma p q) := by
  let hb := D.compact.isBounded.subset subset_closure
  let : IsFiniteMeasure (volume.restrict D.region) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨c,hc⟩ := D.nonempty
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp D.isOpen c hc
  let R := ε/8
  have hR : 0<R := by dsimp [R]; positivity
  have hi : closedBall c (4*R) ⊆ D.region :=
    (closedBall_subset_ball (by dsimp [R]; linarith)).trans hball
  refine ⟨Real.pi*R^2,by positivity,?_⟩
  intro p q hp hq
  let : Fact (1 ≤ ENNReal.ofReal ((p+1)/p)) := ⟨quotient_source_exponent hp⟩
  let : Fact (1 ≤ ENNReal.ofReal (q+1)) := ⟨quotient_target_exponent hq⟩
  let L := diam (closure D.region)+1
  have hL : 0<L := by dsimp [L]; positivity
  have hdiam : ∀x∈closure D.region, ∀y∈D.region, ‖x-y‖<L := by
    intro x hx y hy
    rw [←dist_eq_norm]
    exact (dist_le_diam_of_mem D.compact.isBounded hx (subset_closure hy)).trans_lt
      (by dsimp [L]; linarith)
  have hr : 1<(p+1)/p := (one_lt_div (by linarith)).mpr (by linarith)
  have hrs := (original_young_exponents hp hq).2.2.2.1
  have hbound := boundedGreenToLp_has_norm_bound D.isOpen hb hg hL hr hrs hdiam
  exact (greenQuotient_actual_trial_upper D.isOpen hb hg hR hr.le (by linarith : 1≤q+1)
    (exponent_sigma_bounds hp hq).1 (quotient_sigma_identity hp hq) hi hbound).2

private theorem log_energy_from_trial {S σ c d H m : ℝ}
    (hS : 0<S) (hσ : 0<σ) (hσ1 : σ<1) (hc : 0<c) (hd : 0<d) (hH : 0<H)
    (hm : 2 ≤ m) (hσlo : 1/(m+1)≤σ) (hσhi : σ≤2/m) (hHσ : H*σ/2≤1)
    (hlarge : 2*(Real.log c+Real.log 2-Real.log d) ≤ Real.log m)
    (htrial : S≤c*σ*d^(-σ)) :
    Real.log (H*S^(1/(1-σ))/(2*c)) ≤ -(Real.log m/(4*m)) := by
  have hm0 : 0 < m := by linarith
  have hden : 0<1-σ := by linarith
  have hT := Real.log_le_log hS htrial
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul hc.ne' hσ.ne',
    Real.log_rpow hd] at hT
  have hP := Real.log_nonpos (by positivity : 0≤H*σ/2) hHσ
  rw [Real.log_div (by positivity) (by norm_num),Real.log_mul hH.ne' hσ.ne'] at hP
  have hlogσ := Real.log_le_log hσ hσhi
  rw [Real.log_div (by norm_num) hm0.ne'] at hlogσ
  have hlogm : 0≤Real.log m := Real.log_nonneg (by linarith)
  have hmin : 1/(2*m)≤σ := (one_div_le_one_div_of_le (by linarith : 0 < m+1)
    (by linarith : m+1≤2*m)).trans hσlo
  have hprod := mul_le_mul_of_nonneg_left (show Real.log c+Real.log σ-Real.log d ≤
    -Real.log m/2 by linarith) hσ.le
  have hgoal : (1-σ)*Real.log (H*S^(1/(1-σ))/(2*c)) ≤ -(σ*Real.log m/2) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul hH.ne' (by positivity),
      Real.log_rpow hS, Real.log_mul (by norm_num) hc.ne']
    field_simp [hden.ne']
    nlinarith only [hT,hprod,mul_nonpos_of_nonneg_of_nonpos hden.le hP]
  have hneg : Real.log (H*S^(1/(1-σ))/(2*c))≤0 :=
    nonpos_of_mul_nonpos_right (hgoal.trans (neg_nonpos.mpr (by positivity))) hden
  have hremove := mul_nonpos_of_nonneg_of_nonpos hσ.le hneg
  have hmin' := mul_le_mul_of_nonneg_left hmin hlogm
  have hid : Real.log m*(1/(2*m))/2 = Real.log m/(4*m) := by ring
  nlinarith only [hgoal,hremove,hmin',hid]

/-- The signed, two-sided rate of Theorem 1.1 / Proposition 2.4 on bounded,
    connected C⁴ domains. The manuscript's larger C² class remains open here. -/
theorem least_energy_deficit_C4 (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C4GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region) :
    ∃ c C m₀ : ℝ, 0<c ∧ c<C ∧ ∀ p q:ℝ, 2≤p → 2≤q → m₀ ≤ min p q →
      ∀ z:Solution D p q, IsLeastEnergy z →
        c*(Real.log (min p q)/min p q) ≤ atomMass-P p q*solutionEnergy z ∧
        atomMass-P p q*solutionEnergy z ≤ C*(Real.log (min p q)/min p q) := by
  obtain ⟨d,hd,htrial⟩ := trial_disk D hg
  obtain ⟨C,hC,_,_,hbudget,_,_⟩ := original_least_energy_all_exponents D hg hconn
  obtain ⟨_,_,hpos,_⟩ := original_green_quotient_quantitative D hg
  let c := 4*Real.pi*Real.exp 1
  have hc : 0<c := by dsimp [c]; positivity
  have hmass : 2*c=atomMass := by unfold c atomMass; ring
  refine ⟨atomMass/8,C+atomMass,Real.exp (2*(Real.log c+Real.log 2-Real.log d)),
    div_pos atomMass_pos (by norm_num),by linarith [atomMass_pos],?_⟩
  intro p q hp hq hlarge z hz
  let m := min p q
  obtain ⟨hm,hlo,hhi⟩ := minimum_exponent_sigma_bounds hp hq
  obtain ⟨hs,hsu⟩ := exponent_sigma_bounds hp hq
  obtain ⟨hP,_,hPσ⟩ := harmonic_exponent_normalization hp hq
  have hL := Real.log_le_log (Real.exp_pos _) hlarge
  rw [Real.log_exp] at hL
  have h := log_energy_from_trial (hpos p q hp hq).1 hs (by linarith) hc hd hP hm
    hlo hhi hPσ hL (htrial p q hp hq)
  have he := actual_least_energy_eq_quotient D hg hconn hp hq z hz
  rw [hmass] at h
  change Real.log (P p q*quotientEnergy D hg p q hp hq/atomMass) ≤ _ at h
  rw [← he] at h
  have hG : 0<P p q*solutionEnergy z := by
    rw [he]
    exact mul_pos hP (Real.rpow_pos_of_pos (hpos p q hp hq).1 _)
  obtain ⟨h0,h1⟩ := log_minimum_rate_bounds hm
  have hid : Real.log m/(4*m)=(Real.log m/m)/4 := by ring
  rw [hid] at h
  have hlow := deficit_from_log_upper hG (by positivity) (by linarith) h
  have hu := (abs_le.mp (hbudget p q hp hq z hz).2).1
  change -(C*Real.log m/m) ≤ P p q*solutionEnergy z-atomMass at hu
  constructor
  · linarith only [hlow]
  · have hh := mul_nonneg atomMass_pos.le h0
    rw [mul_div_assoc] at hu
    rw [add_mul]
    linarith only [hu,hh]
end PlanarArxiv
