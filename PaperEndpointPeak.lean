import PaperProposition22
import PaperCommonConcentration

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter MeasureTheory PlanarPDE PlanarPDE.EnergyGrowth
open PlanarPDE.LeastEnergy.Actual
open scoped Topology InnerProductSpace
namespace PlanarArxiv.Concentration

/-- The original bounded harmonic-scale energy and q/p tending to infinity
give the actual smaller peak limit on an arbitrary bounded original domain.
Exponent ordering and the above-two threshold are only eventual conclusions. -/
theorem actual_endpoint_small_peak (D : Domain) (p q : ℕ → ℝ)
    (hp : ∀ n, 0 < p n) (hq : ∀ n, 0 < q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (hr : Tendsto (fun n => q n/p n) atTop atTop)
    (Z : ∀ n, Solution D (p n) (q n))
    {B : ℝ} (hB : ∀ n, P (p n) (q n)*solutionEnergy (Z n) ≤ B) :
    Tendsto (fun n => peak D (Z n).u) atTop (𝓝 1) := by
  have hE0 : 0 < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨C,hC,hbound⟩ := Growth.growth_from_cross_energy D hE0
  apply Growth.peak_limit D Z hpt hqt hr hC
  filter_upwards [hpt.eventually_ge_atTop 2,hr.eventually_ge_atTop 1] with n hpn hratio
  have hpq : p n ≤ q n := (one_le_div (hp n)).mp hratio
  have hP : p n ≤ P (p n) (q n) := by
    unfold P
    apply (le_div_iff₀ (add_pos (hp n) (hq n))).mpr
    nlinarith [mul_nonneg (hp n).le (sub_nonneg.mpr hpq)]
  have hi := LevelTest.solution_energy D (by linarith : 1 < p n) (by linarith : 1 < q n) (Z n)
  have hE : 0 ≤ solutionEnergy (Z n) := by
    unfold solutionEnergy
    rw [hi.2.1]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    exact Real.rpow_nonneg ((Z n).positive_v x hx).le _
  have hb : p n*solutionEnergy (Z n) ≤ max B 1 :=
    (mul_le_mul_of_nonneg_right hP hE).trans ((hB n).trans (le_max_left _ _))
  exact (hbound (Z n) hpn hpq hb).2

end PlanarArxiv.Concentration
