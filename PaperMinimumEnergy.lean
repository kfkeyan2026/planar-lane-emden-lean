import PaperGreenRates
import PaperCorollary29

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory PlanarPDE
open PlanarPDE.NormalizedBoundary PlanarPDE.LeastEnergy PlanarPDE.LeastEnergy.Actual
open PlanarPDE.GreenQuotient PlanarPDE.CommonConcentration
open scoped Topology
namespace PlanarArxiv.Concentration

/-- The infimum of the actual physical energies of all positive solutions
on the original domain. Its variational identification is proved below. -/
def minimumEnergy (D : Domain) (p q : ℝ) : ℝ :=
  sInf (range (fun Z : Solution D p q => solutionEnergy Z))

theorem minimumEnergy_eq_energyValue (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region) {p q : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    minimumEnergy D p q=GreenOperator.energyValue D hg p q hp hq := by
  obtain ⟨W,_hW,hE⟩ := GreenOperator.least_energy_attained D hg hp hq hconn
  change solutionEnergy W=GreenOperator.energyValue D hg p q hp hq at hE
  have hb : BddBelow (range (fun Z : Solution D p q => solutionEnergy Z)) := by
    refine ⟨GreenOperator.energyValue D hg p q hp hq,?_⟩
    rintro _ ⟨Z,rfl⟩
    exact GreenOperator.positive_solution_energy_lower D hg hp hq Z
  apply le_antisymm
  · exact csInf_le hb ⟨W,hE⟩
  · apply le_csInf ⟨solutionEnergy W,mem_range_self W⟩
    rintro _ ⟨Z,rfl⟩
    exact GreenOperator.positive_solution_energy_lower D hg hp hq Z

theorem minimumEnergy_pos (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region) {p q : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    0 < minimumEnergy D p q := by
  rw [minimumEnergy_eq_energyValue D hg hconn hp hq]
  exact Real.rpow_pos_of_pos (((GreenOperator.lemma_2_3 D hg).choose_spec.2.1 p q hp hq).1) _

theorem minimumEnergy_le_solution (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region) {p q : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (Z : Solution D p q) : minimumEnergy D p q ≤ solutionEnergy Z := by
  rw [minimumEnergy_eq_energyValue D hg hconn hp hq]
  exact GreenOperator.positive_solution_energy_lower D hg hp hq Z

theorem minimumEnergy_power_eq_quotient (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region) {p q : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    (minimumEnergy D p q)^(1-sigma p q)=GreenOperator.quotient D hg p q hp hq := by
  rw [minimumEnergy_eq_energyValue D hg hconn hp hq]
  have hS := ((GreenOperator.lemma_2_3 D hg).choose_spec.2.1 p q hp hq).1
  have hd : 0 < 1-sigma p q := by
    have hh := (exponent_sigma_bounds hp hq).2
    change 0 < 1-(1/(p+1)+1/(q+1))
    linarith
  unfold GreenOperator.energyValue
  change ((GreenOperator.quotient D hg p q hp hq)^(1/(1-sigma p q)))^(1-sigma p q)=_
  rw [←Real.rpow_mul hS.le,one_div_mul_cancel hd.ne',Real.rpow_one]

/-- The actual minimum energy has the sharp harmonic-scale limit on the
entire exponent path; the finite prefix has no positivity restriction. -/
theorem minimumEnergy_scaled_tendsto (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region) (p q : ℕ → ℝ)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop) :
    Tendsto (fun n => P (p n) (q n)*minimumEnergy D (p n) (q n)) atTop (𝓝 atomMass) := by
  obtain ⟨C,hC,hbudget⟩ := GreenOperator.actual_quotient_energy_value_budget D hg
  have hr := minimum_log_rate_tendsto_zero hpt hqt
  have ht : Tendsto (fun n => C*Real.log (min (p n) (q n))/min (p n) (q n)) atTop (𝓝 0) := by
    simpa only [mul_zero,mul_div_assoc] using hr.const_mul C
  have he : Tendsto (fun n => |P (p n) (q n)*minimumEnergy D (p n) (q n)-atomMass|)
      atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
    · filter_upwards [hpt.eventually_ge_atTop 2,hqt.eventually_ge_atTop 2] with n hn hm
      rw [minimumEnergy_eq_energyValue D hg hconn hn hm]
      exact hbudget (p n) (q n) hn hm
    · exact ht
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using he)

theorem energy_div_minimumEnergy_tendsto_one (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region) (p q : ℕ → ℝ)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀ n, Solution D (p n) (q n))
    (hEt : Tendsto (fun n => P (p n) (q n)*solutionEnergy (Z n)) atTop (𝓝 atomMass)) :
    Tendsto (fun n => solutionEnergy (Z n)/minimumEnergy D (p n) (q n)) atTop (𝓝 1) := by
  have hm := minimumEnergy_scaled_tendsto D hg hconn p q hpt hqt
  have ha : atomMass ≠ 0 := ne_of_gt (by unfold atomMass; positivity)
  have ht := hEt.div hm ha
  rw [div_self ha] at ht
  apply ht.congr'
  filter_upwards [hpt.eventually_gt_atTop 0,hqt.eventually_gt_atTop 0] with n hn hm
  have hP : P (p n) (q n) ≠ 0 := by
    apply ne_of_gt
    unfold P
    positivity
  exact mul_div_mul_left _ _ hP

end PlanarArxiv.Concentration
