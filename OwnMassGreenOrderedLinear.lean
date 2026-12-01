import OwnMassGreenFirstSmallness
import OwnMassGreenBoundedPotential

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace PlanarPDE.OwnMassGreen
open EnergyGrowth CommonConcentration AllPathSourceRobin NormalizedBoundary LeastEnergy.Actual
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

private theorem outside_ball_separation {a x y : Plane} {r : ℝ}
    (hx : 2*r≤dist x a) (hy : y∈(ball a r)) : r≤‖x-y‖ := by
  have ht := dist_triangle x y a
  rw [dist_eq_norm x y] at ht
  have hy' : dist y a<r := hy
  linarith

/-- Both original components are O(E), uniformly away from the pole.
The first step is actual energy concentration; two genuine near/far PDE
potential estimates then improve the rate without a bounded exponent ratio. -/
theorem actual_ordered_components_offpole_linear_energy (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (p q : ℕ→ℝ) (hp : ∀n,2≤p n) (hq : ∀n,2≤q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (horder : ∀ᶠn in atTop,p n≤q n)
    (Z : ∀n,Solution D (p n) (q n))
    (hEt : Tendsto (fun n=>(2*p n*q n/(p n+q n))*solutionEnergy (Z n))
      atTop (𝓝 (8*Real.pi*Real.exp 1))) (a : closure D.region)
    (hV : Tendsto (fun n=>domainPowerClosureProbability D (Z n).v
      (Z n).continuous_v (Z n).positive_v (p n+1) (by linarith [hp n]))
      atTop (𝓝 (diracProba a))) :
    ∀ρ>0,∃C>0,∀ᶠn in atTop,∀x∈closure D.region,
      ρ≤dist x (a:Plane) →
      |(Z n).u x|+|(Z n).v x|≤C*solutionEnergy (Z n) := by
  let E := fun n=>solutionEnergy (Z n)
  have hE (n : ℕ) : 0<E n :=
    (actual_normalized_energy_source D hg (hp n) (hq n) (Z n)).1
  have hEz : Tendsto E atTop (𝓝 0) := actual_path_energy_tendsto_zero hp hq hpt hqt hEt
  obtain ⟨c,_A,hc,_hA,hwindow⟩ := actual_ordered_energy_window D hg p q hp hq horder Z hEt
  have hhalf := half_power_div_energy_tendsto hc hpt
    (horder.and hwindow |>.mono (fun n hn=>⟨hp n,hn.1,hn.2.1⟩))
  have hmass := actual_source_eventual_upper D hg p q hp hq hpt hqt Z hEt
  obtain ⟨R,hR,hpot⟩ := actual_local_bounded_potential D hg
  intro ρ hρ
  let bV := max (Real.log (R/(ρ/4))) 0/(2*Real.pi)
  let bU := max (Real.log (R/(ρ/2))) 0/(2*Real.pi)
  have hbV : 0≤bV := div_nonneg (le_max_right _ _) (by positivity)
  have hbU : 0≤bU := div_nonneg (le_max_right _ _) (by positivity)
  let A := R^2+2*bV+1
  let B := R^2*A^2+2*bU+1
  have hA : 0<A := by dsimp only [A]; nlinarith [sq_nonneg R]
  have hB : 0<B := by dsimp only [B]; nlinarith [mul_nonneg (sq_nonneg R) (sq_nonneg A)]
  have husmall := actual_first_component_offpole_tends_zero D hg p q hp hq hpt hqt horder Z hEt a hV
    (ρ/4) (by positivity) (1/2) (by norm_num)
  have hv : ∀ᶠn in atTop,∀x∈closure D.region,ρ/2≤dist x (a:Plane) → (Z n).v x≤A*E n := by
    filter_upwards [husmall,hmass,hhalf.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))]
      with n hn hm hh x hx hxa
    have hfar : ∀y∈D.region\(ball (a:Plane) (ρ/4))ᶜ,ρ/4≤‖x-y‖ := by
      intro y hy
      apply outside_ball_separation (by linarith : 2*(ρ/4)≤dist x (a:Plane))
      simpa only [mem_compl_iff,not_not] using hy.2
    have hsource : ∀y∈D.region∩(ball (a:Plane) (ρ/4))ᶜ,((Z n).u y)^(q n)≤(1/2:ℝ)^(q n) := by
      intro y hy
      have hy' : ρ/4≤dist y (a:Plane) := le_of_not_gt hy.2
      exact Real.rpow_le_rpow ((Z n).positive_u y hy.1).le ((le_abs_self _).trans (hn y (subset_closure hy.1) hy').le) (by linarith [hq n])
    have hhP := (hpot (hp n) (hq n) (Z n) (ball (a:Plane) (ρ/4))ᶜ
      measurableSet_ball.compl (ρ/4) (by positivity) x hx hfar
      ((1/2:ℝ)^(q n)) (Real.rpow_nonneg (by norm_num) _)).2 hsource
    have hhE : (1/2:ℝ)^(q n)≤E n := by
      simpa only [one_mul] using (div_le_iff₀ (hE n)).mp hh.le
    have hM := mul_le_mul_of_nonneg_left hm.2 hbV
    have hP := mul_le_mul_of_nonneg_left hhE (sq_nonneg R)
    change (Z n).v x≤R^2*((1/2:ℝ)^(q n))+bV*_ at hhP
    dsimp only [A]
    nlinarith [hE n]
  have hsmall : ∀ᶠn in atTop,A*E n≤1 ∧ E n≤1 := by
    have ht := hEz.const_mul A
    simp only [mul_zero] at ht
    filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),
      hEz.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with n h1 h2
    exact ⟨h1.le,h2.le⟩
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [hv,hmass,hsmall] with n hvn hm hs x hx hxa
  have hfar : ∀y∈D.region\(ball (a:Plane) (ρ/2))ᶜ,ρ/2≤‖x-y‖ := by
    intro y hy
    apply outside_ball_separation (by linarith : 2*(ρ/2)≤dist x (a:Plane))
    simpa only [mem_compl_iff,not_not] using hy.2
  have hsource : ∀y∈D.region∩(ball (a:Plane) (ρ/2))ᶜ,((Z n).v y)^(p n)≤A^2*E n := by
    intro y hy
    have hy' : ρ/2≤dist y (a:Plane) := le_of_not_gt hy.2
    calc
      _ ≤ (A*E n)^(p n) := Real.rpow_le_rpow ((Z n).positive_v y hy.1).le
        (hvn y (subset_closure hy.1) hy') (by linarith [hp n])
      _ ≤ (A*E n)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_ge'
        (mul_nonneg hA.le (hE n).le) hs.1 (by norm_num) (hp n)
      _ = (A*E n)^2 := Real.rpow_two _
      _ ≤ A^2*E n := by nlinarith [mul_nonneg (sq_nonneg A) (mul_nonneg (hE n).le (sub_nonneg.mpr hs.2))]
  have huP := (hpot (hp n) (hq n) (Z n) (ball (a:Plane) (ρ/2))ᶜ
    measurableSet_ball.compl (ρ/2) (half_pos hρ) x hx hfar
    (A^2*E n) (mul_nonneg (sq_nonneg A) (hE n).le)).1 hsource
  have hM := mul_le_mul_of_nonneg_left hm.1 hbU
  have hvP := hvn x hx (by linarith : ρ/2≤dist x (a:Plane))
  change (Z n).u x≤R^2*(A^2*E n)+bU*_ at huP
  rw [abs_of_nonneg (nonneg_on_closure D (Z n).positive_u (Z n).boundary_u hx),
    abs_of_nonneg (nonneg_on_closure D (Z n).positive_v (Z n).boundary_v hx)]
  dsimp only [B]
  nlinarith [hE n]

end PlanarPDE.OwnMassGreen
