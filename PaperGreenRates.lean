import PaperGreenEuler
import ArxivEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set MeasureTheory Metric Filter PlanarPDE PlanarPDE.NormalizedBoundary
open PlanarPDE.LeastEnergy PlanarPDE.LeastEnergy.Actual PlanarPDE.GreenQuotient
open scoped Topology
namespace PlanarArxiv.GreenOperator

def energyValue (D : Domain)
    (hg : ∀x∈frontier D.region, C2GraphBoundaryAt D.region x)
    (p q : ℝ) (hp : 2 ≤ p) (hq : 2 ≤ q) : ℝ :=
  (quotient D hg p q hp hq)^(1/(1-(1/(p+1)+1/(q+1))))

theorem actual_quotient_energy_log_budget (D : Domain)
    (hg : ∀x∈frontier D.region, C2GraphBoundaryAt D.region x) :
    ∃C : ℝ, 0 < C ∧ ∀p q : ℝ, ∀hp : 2 ≤ p, ∀hq : 2 ≤ q,
      |Real.log ((2*p*q/(p+q))*energyValue D hg p q hp hq/(8*Real.pi*Real.exp 1))| ≤
        C*Real.log (min p q)/(min p q) := by
  obtain ⟨C,hC,hbudget,_⟩ := lemma_2_3 D hg
  obtain ⟨K,hK,htransfer⟩ := quotient_log_budget_to_energy
    (by positivity : 0 < 4*Real.pi*Real.exp 1) hC.le
  let B := 2*(1/Real.log 2+2)
  have hB : 0 < B := by
    have hh : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp [B]
    positivity
  refine ⟨K*B,mul_pos hK hB,?_⟩
  intro p q hp hq
  obtain ⟨hσ,hσu⟩ := exponent_sigma_bounds hp hq
  obtain ⟨hP,hlo,hup⟩ := harmonic_exponent_normalization hp hq
  have hh := htransfer hσ hσu hP (hbudget p q hp hq).1 hlo hup (hbudget p q hp hq).2
  have he : 2*(4*Real.pi*Real.exp 1) = 8*Real.pi*Real.exp 1 := by ring
  rw [he] at hh
  change |Real.log ((2*p*q/(p+q))*energyValue D hg p q hp hq/(8*Real.pi*Real.exp 1))| ≤ _ at hh
  apply hh.trans
  have hrate := mul_le_mul_of_nonneg_left (sigma_log_le_minimum_rate hp hq) hK.le
  dsimp [B]
  convert hrate using 1 <;> ring

/-- The normalized actual quotient energy has the full original quantitative
rate, uniformly over all p,q≥2 and with no ratio restriction. -/
theorem actual_quotient_energy_value_budget (D : Domain)
    (hg : ∀x∈frontier D.region, C2GraphBoundaryAt D.region x) :
    ∃C : ℝ, 0 < C ∧ ∀p q : ℝ, ∀hp : 2 ≤ p, ∀hq : 2 ≤ q,
      |(2*p*q/(p+q))*energyValue D hg p q hp hq-8*Real.pi*Real.exp 1| ≤
        C*Real.log (min p q)/(min p q) := by
  obtain ⟨C,hC,hbudget⟩ := actual_quotient_energy_log_budget D hg
  obtain ⟨_C0,_hC0,hpos,_⟩ := lemma_2_3 D hg
  refine ⟨(8*Real.pi*Real.exp 1)*C*Real.exp C,by positivity,?_⟩
  intro p q hp hq
  obtain ⟨hr,hr1⟩ := log_minimum_rate_bounds (le_min hp hq)
  have hP := (harmonic_exponent_normalization hp hq).1
  have hQ : 0 < energyValue D hg p q hp hq :=
    Real.rpow_pos_of_pos (hpos p q hp hq).1 _
  have hh := relative_log_error_to_value (mul_pos hP hQ)
    (by positivity : 0 < 8*Real.pi*Real.exp 1) hC.le hr hr1
    (by simpa only [mul_div_assoc] using hbudget p q hp hq)
  simpa only [mul_div_assoc] using hh

theorem actual_quotient_minimum_energy_bound (D : Domain)
    (hg : ∀x∈frontier D.region, C2GraphBoundaryAt D.region x) :
    ∃C : ℝ, 0 < C ∧ ∀p q : ℝ, ∀hp : 2 ≤ p, ∀hq : 2 ≤ q,
      (min p q)*energyValue D hg p q hp hq ≤ C := by
  obtain ⟨C,hC,hbudget⟩ := actual_quotient_energy_value_budget D hg
  refine ⟨8*Real.pi*Real.exp 1+C,by positivity,?_⟩
  intro p q hp hq
  have hr := (log_minimum_rate_bounds (le_min hp hq)).2
  have hb := (abs_le.mp (hbudget p q hp hq)).2
  have hCupper : C*Real.log (min p q)/(min p q) ≤ C := by
    simpa only [mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left hr hC.le
  have hmono := mul_le_mul_of_nonneg_right (minimum_le_harmonic_exponent hp hq)
    (Real.rpow_nonneg (by
      obtain ⟨_C0,_hC0,hpos,_⟩ := lemma_2_3 D hg
      exact (hpos p q hp hq).1.le) (1/(1-(1/(p+1)+1/(q+1)))))
  change (min p q)*energyValue D hg p q hp hq ≤ (2*p*q/(p+q))*energyValue D hg p q hp hq at hmono
  linarith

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

/-- Least energy, without an exponent-ratio bound, on a bounded connected C² domain. -/
theorem proposition_2_4 (D : Domain)
    (hg : ∀ x∈frontier D.region,C2GraphBoundaryAt D.region x) (hconn : IsPreconnected D.region) :
    (∀ p q : ℝ, ∀ hp : 2≤p, ∀ hq : 2≤q,
      ∃ w : Solution D p q, IsLeastEnergy w ∧ solutionEnergy w = energyValue D hg p q hp hq) ∧
    (∃ M : ℝ, 0<M ∧ ∀ p q : ℝ, ∀ hp : 2≤p, ∀ hq : 2≤q, ∀ z : Solution D p q,
      IsLeastEnergy z → solutionEnergy z = energyValue D hg p q hp hq ∧ (min p q)*solutionEnergy z ≤ M) ∧
    ∃ c C m₀ : ℝ, 0<c ∧ c<C ∧ ∀ p q : ℝ, 2≤p → 2≤q → m₀ ≤ min p q →
      ∀ z : Solution D p q, IsLeastEnergy z →
        c*(Real.log (min p q)/min p q) ≤ atomMass-PlanarArxiv.P p q*solutionEnergy z ∧
        atomMass-PlanarArxiv.P p q*solutionEnergy z ≤ C*(Real.log (min p q)/min p q) := by
  have heq {p q : ℝ} (hp : 2≤p) (hq : 2≤q) (z : Solution D p q) (hz : IsLeastEnergy z) :
      solutionEnergy z = energyValue D hg p q hp hq := by
    obtain ⟨w,hw,he⟩ := least_energy_attained D hg hp hq hconn
    exact (le_antisymm (hz w) (hw z)).trans he
  refine ⟨fun _ _ hp hq => least_energy_attained D hg hp hq hconn,?_,?_⟩
  · obtain ⟨M,hM,hm⟩ := actual_quotient_minimum_energy_bound D hg
    refine ⟨M,hM,fun p q hp hq z hz=>⟨heq hp hq z hz,?_⟩⟩
    rw [heq hp hq z hz]
    exact hm p q hp hq
  · obtain ⟨d,hd,htrial⟩ := uniform_trial_upper D hg
    obtain ⟨C,hC,hbudget⟩ := actual_quotient_energy_value_budget D hg
    obtain ⟨_,_,hpos,_⟩ := lemma_2_3 D hg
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
    have he := heq hp hq z hz
    rw [hmass] at h
    change Real.log (P p q*energyValue D hg p q hp hq/atomMass) ≤ _ at h
    rw [← he] at h
    have hG : 0<P p q*solutionEnergy z := by
      rw [he]
      exact mul_pos hP (Real.rpow_pos_of_pos (hpos p q hp hq).1 _)
    obtain ⟨h0,h1⟩ := log_minimum_rate_bounds hm
    have hid : Real.log m/(4*m)=(Real.log m/m)/4 := by ring
    rw [hid] at h
    have hlow := deficit_from_log_upper hG (by positivity) (by linarith) h
    have hu := (abs_le.mp (hbudget p q hp hq)).1
    rw [←he] at hu
    change -(C*Real.log m/m) ≤ P p q*solutionEnergy z-atomMass at hu
    constructor
    · linarith only [hlow]
    · have hh := mul_nonneg atomMass_pos.le h0
      rw [mul_div_assoc] at hu
      rw [add_mul]
      linarith only [hu,hh]

end PlanarArxiv.GreenOperator
