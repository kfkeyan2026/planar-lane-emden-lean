import PaperSourceTotalMass
import PaperCompactSourceDecay
import PaperKSUniformPeaks

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.LeastEnergy.Actual PlanarPDE.CommonConcentration
open PlanarArxiv.Concentration

/-- The energy budget needed for blow-up extraction is a consequence of
one given finite energy-measure limit. It is not a new assumption. -/
theorem energy_bound_of_finite_energy_limit (D : Domain)
    (p q : ℕ→ℝ) (hp : ∀n,0<p n) (hq : ∀n,0<q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n)) {μ : FiniteMeasure (closure D.region)}
    (hμ : Tendsto (fun n=>Real.toNNReal (P (p n) (q n)) •
      domainPowerClosureFinite D (Z n).v (Z n).continuous_v (p n+1) (by linarith [hp n]))
      atTop (𝓝 μ)) :
    Tendsto (fun n=>P (p n) (q n)*solutionEnergy (Z n)) atTop
      (𝓝 ((μ : Measure (closure D.region)).real univ)) ∧
    ∃B>0,∀n,P (p n) (q n)*solutionEnergy (Z n) ≤ B := by
  have hP n : 0 ≤ P (p n) (q n) := by
    unfold P
    exact (div_pos (mul_pos (mul_pos (by norm_num) (hp n)) (hq n)) (add_pos (hp n) (hq n))).le
  have ht := scaled_source_total_mass_tendsto D (fun n=>(Z n).v)
    (fun n=>(Z n).continuous_v) (fun n=>(Z n).positive_v)
    (fun n=>p n+1) (fun n=>P (p n) (q n)) (fun n=>by linarith [hp n]) hP hμ
  have he : Tendsto (fun n=>P (p n) (q n)*solutionEnergy (Z n)) atTop
      (𝓝 ((μ : Measure (closure D.region)).real univ)) := by
    apply ht.congr'
    filter_upwards [hpt.eventually_gt_atTop 1,hqt.eventually_gt_atTop 1] with n hn hm
    rw [←(LevelTest.solution_energy D hn hm (Z n)).2.1]
    rfl
  obtain ⟨B,hB⟩ := he.isBoundedUnder_le.bddAbove_range
  exact ⟨he,max B 1,zero_lt_one.trans_le (le_max_right _ _),
    fun n=>(hB (mem_range_self n)).trans (le_max_left _ _)⟩

/-- A compact exponent-ratio interval converts the minimum exponent
in the all-path estimates to the actual p used for the inner scale. -/
theorem comparable_minimum_lower {p q k₀ : ℝ} (hp : 0<p)
    (hk : k₀ ≤ q/p) : min 1 k₀*p ≤ min p q := by
  apply le_min
  · exact (mul_le_mul_of_nonneg_right (min_le_left 1 k₀) hp.le).trans_eq (one_mul p)
  · exact (mul_le_mul_of_nonneg_right (min_le_right 1 k₀) hp.le).trans
      ((le_div_iff₀ hp).mp hk)

/-- On every compact set disjoint from the atoms of the two given energy
limits, the actual fields have the manuscript O(1/p) bound, including
closed-domain boundary observations. -/
theorem energy_nonatom_compact_value_bound (D : Domain)
    (p q : ℕ→ℝ) (hp : ∀n,0<p n) (hq : ∀n,0<q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n))
    {k₀ : ℝ} (hk₀ : 0<k₀) (hratio : ∀n,k₀ ≤ q n/p n)
    {μ ν : FiniteMeasure (closure D.region)}
    (hμ : Tendsto (fun n=>Real.toNNReal (P (p n) (q n)) •
      domainPowerClosureFinite D (Z n).v (Z n).continuous_v (p n+1) (by linarith [hp n]))
      atTop (𝓝 μ))
    (hν : Tendsto (fun n=>Real.toNNReal (P (p n) (q n)) •
      domainPowerClosureFinite D (Z n).u (Z n).continuous_u (q n+1) (by linarith [hq n]))
      atTop (𝓝 ν))
    {S : Set Plane} (hS : IsCompact S) (hSD : S⊆closure D.region)
    (hzero : ∀x∈S,∀hx:x∈closure D.region,
      (μ : Measure (closure D.region)) {⟨x,hx⟩}=0 ∧ (ν : Measure (closure D.region)) {⟨x,hx⟩}=0) :
    ∃C>0,∀ᶠn in atTop,∀x∈S,|(Z n).u x|+|(Z n).v x| ≤ C/p n := by
  obtain ⟨_hEt,B,_hB,hB⟩ := energy_bound_of_finite_energy_limit D p q hp hq hpt hqt Z hμ
  obtain ⟨K,hK,hlocal⟩ := compact_bound_of_local_bounds D p q hpt hqt Z hS (by
    intro x hx
    exact local_smallness_of_energy_nonatoms D p q hp hq hpt hqt Z hB hμ hν
      ⟨x,hSD hx⟩ (hzero x hx _).1 (hzero x hx _).2)
  have hc : 0 < min 1 k₀ := lt_min zero_lt_one hk₀
  refine ⟨K/min 1 k₀,by positivity,?_⟩
  filter_upwards [hlocal] with n hn x hx
  by_cases hxin : x∈D.region
  · rw [abs_of_pos ((Z n).positive_u x hxin),abs_of_pos ((Z n).positive_v x hxin)]
    calc
      _ ≤ K/min (p n) (q n) := hn x ⟨hxin,hx⟩
      _ ≤ K/(min 1 k₀*p n) := div_le_div_of_nonneg_left hK.le (mul_pos hc (hp n))
        (comparable_minimum_lower (hp n) (hratio n))
      _ = (K/min 1 k₀)/p n := by ring
  · have hfr := PlanarPDE.mem_frontier_of_not_mem D (hSD hx) hxin
    rw [(Z n).boundary_u x hfr,(Z n).boundary_v x hfr,abs_zero,add_zero]
    exact div_nonneg (div_nonneg hK.le hc.le) (hp n).le

/-- The actual two source integrals have a uniform O(1/p) budget derived
from energy concentration, with no source-budget premise. -/
theorem energy_limit_source_budget (D : Domain)
    (p q : ℕ→ℝ) (hp : ∀n,0<p n) (hq : ∀n,0<q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n))
    {k₀ : ℝ} (hk₀ : 0<k₀) (hratio : ∀n,k₀ ≤ q n/p n)
    {μ : FiniteMeasure (closure D.region)}
    (hμ : Tendsto (fun n=>Real.toNNReal (P (p n) (q n)) •
      domainPowerClosureFinite D (Z n).v (Z n).continuous_v (p n+1) (by linarith [hp n]))
      atTop (𝓝 μ)) :
    ∃C>0,∀ᶠn in atTop,
      (∫x in D.region,((Z n).v x)^(p n)) ≤ C/p n ∧
      (∫x in D.region,((Z n).u x)^(q n)) ≤ C/p n := by
  obtain ⟨_hEt,B,_hB,hB⟩ := energy_bound_of_finite_energy_limit D p q hp hq hpt hqt Z hμ
  have hc : 0 < min 1 k₀ := lt_min zero_lt_one hk₀
  refine ⟨(max B 1+1)/min 1 k₀,by positivity,?_⟩
  filter_upwards [Regularity.source_mass_explicit_bound D p q hpt hqt Z hB] with n hn
  have hbnd : (max B 1+1)/min (p n) (q n) ≤ ((max B 1+1)/min 1 k₀)/p n := by
    calc
      _ ≤ (max B 1+1)/(min 1 k₀*p n) := div_le_div_of_nonneg_left (by positivity)
        (mul_pos hc (hp n)) (comparable_minimum_lower (hp n) (hratio n))
      _ = _ := by ring
  exact ⟨hn.1.trans hbnd,hn.2.trans hbnd⟩

end PlanarArxiv.Multicore
