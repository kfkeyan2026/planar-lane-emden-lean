import PaperEnergyBoundary
import PaperClassicalEnergy
import PaperLocalSmallnessScalar
import ArxivConcentration
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory PlanarPDE
open PlanarPDE.LeastEnergy.Actual
open scoped Topology
namespace PlanarArxiv.Regularity

theorem source_mass_explicit_bound (D : Domain) (p q : ℕ→ℝ)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n))
    {B : ℝ} (hB : ∀n,P (p n) (q n)*solutionEnergy (Z n)≤B) :
    ∀ᶠn in atTop,
      (∫x in D.region,((Z n).v x)^(p n))≤(max B 1+1)/min (p n) (q n) ∧
      (∫x in D.region,((Z n).u x)^(q n))≤(max B 1+1)/min (p n) (q n) := by
  let C := max B 1
  have hC : 0<C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hE : ∀ᶠn in atTop,
      (2*p n*q n/(p n+q n))*(∫x in D.region,((Z n).u x)^(q n+1))≤C ∧
      (2*p n*q n/(p n+q n))*(∫x in D.region,((Z n).v x)^(p n+1))≤C := by
    filter_upwards [hpt.eventually_gt_atTop 1,hqt.eventually_gt_atTop 1] with n hp hq
    obtain ⟨_,hev,hvu⟩ := LevelTest.solution_energy D hp hq (Z n)
    rw [←hvu,←hev]
    exact ⟨(hB n).trans (le_max_left _ _),(hB n).trans (le_max_left _ _)⟩
  have hs := (energy_boundary_average D p q hpt hqt Z hE).1 1 zero_lt_one
  filter_upwards [hs,hpt.eventually_gt_atTop 0,hqt.eventually_gt_atTop 0] with n hn hp hq
  have hm : 0 < min (p n) (q n) := lt_min hp hq
  have hP : 0<2*p n*q n/(p n+q n) := by positivity
  have hmin := minimum_le_harmonic hp hq
  have hdiv := div_le_div_of_nonneg_left (show 0≤C+1 by positivity) hm hmin
  exact ⟨((le_div_iff₀ hP).mpr (by nlinarith only [hn.1])).trans hdiv,
    ((le_div_iff₀ hP).mpr (by nlinarith only [hn.2])).trans hdiv⟩

end PlanarArxiv.Regularity
