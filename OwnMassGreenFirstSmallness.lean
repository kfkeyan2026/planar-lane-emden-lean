import OwnMassGreenLocalizedPotential
import OwnMassGreenEnergyWindow
import OwnMassGreenScalar
import CommonConcentrationDiracTails

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace PlanarPDE.OwnMassGreen
open EnergyGrowth CommonConcentration AllPathSourceRobin NormalizedBoundary LeastEnergy.Actual
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- On an ordered path, actual energy concentration and the actual PDE
potential imply uniform smallness of the first component off the pole.
The local power energy and both domain constants are supplied internally. -/
theorem actual_first_component_offpole_tends_zero (D : Domain)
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
    ∀ρ>0,∀ε>0,∀ᶠn in atTop,∀x∈closure D.region,
      ρ≤dist x (a:Plane) → |(Z n).u x|<ε := by
  let E := fun n=>solutionEnergy (Z n)
  have hE (n : ℕ) : 0<E n :=
    (actual_normalized_energy_source D hg (hp n) (hq n) (Z n)).1
  have hEz : Tendsto E atTop (𝓝 0) := actual_path_energy_tendsto_zero hp hq hpt hqt hEt
  obtain ⟨_c,A,_hc,hA,hwindow⟩ := actual_ordered_energy_window D hg p q hp hq horder Z hEt
  obtain ⟨R,C,hR,hC,_hdiam,hpot⟩ := actual_local_power_potential_bounds D hg
  have hmass := actual_source_eventual_upper D hg p q hp hq hpt hqt Z hEt
  intro ρ hρ ε hε
  let μ := fun n=>domainPowerClosureProbability D (Z n).v
    (Z n).continuous_v (Z n).positive_v (p n+1) (by linarith [hp n])
  let θ := fun n=>(μ n : Measure (closure D.region)).real (ball a (ρ/2))ᶜ
  have hθ0 (n : ℕ) : 0≤θ n := ENNReal.toReal_nonneg
  have hθ1 (n : ℕ) : θ n≤1 := measureReal_le_one
  have hθz : Tendsto θ atTop (𝓝 0) := probability_real_compl_ball_tendsto_zero hV (half_pos hρ)
  have hθsqrt : Tendsto (fun n=>(θ n)^((1:ℝ)/2)) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow (by norm_num : (1:ℝ)/2≠0)] using
      hθz.rpow (tendsto_const_nhds (x:=((1:ℝ)/2))) (Or.inr (by norm_num : (0:ℝ)<1/2))
  let b := max (Real.log (R/(ρ/2))) 0/(2*Real.pi)
  have hb : 0≤b := div_nonneg (le_max_right _ _) (by positivity)
  let B := C*(2*max A 1*Real.exp 1)
  have hbudget : Tendsto (fun n=>B*(θ n)^((1:ℝ)/2)+(2*b)*E n) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using (hθsqrt.const_mul B).add (hEz.const_mul (2*b))
  have hlocal (n : ℕ) :
      (∫y in D.region∩(ball (a:Plane) (ρ/2))ᶜ,((Z n).v y)^(p n+1))=E n*θ n := by
    obtain ⟨_,_,_,hEV,_⟩ := classical_solution_energy_identity D hg
      (by linarith [hp n] : 1<p n) (by linarith [hq n] : 1<q n) (Z n)
    have he := domain_power_closure_probability_real_compl_ball D
      (Z n).continuous_v (Z n).positive_v (by linarith [hp n] : 0<p n+1) a (ρ/2)
    change θ n=(∫y in D.region\ball (a:Plane) (ρ/2),((Z n).v y)^(p n+1))/
      (∫y in D.region,((Z n).v y)^(p n+1)) at he
    rw [←hEV] at he
    change θ n=_/E n at he
    rw [Set.sdiff_eq] at he
    exact (eq_div_iff (hE n).ne').mp he |>.symm.trans (mul_comm _ _)
  filter_upwards [hwindow,hmass,hbudget.eventually (gt_mem_nhds hε)] with n hn hm hnε
  intro x hx hxa
  have hfar : ∀y∈D.region\(ball (a:Plane) (ρ/2))ᶜ,ρ/2≤‖x-y‖ := by
    intro y hy
    have hyb : dist y (a:Plane)<ρ/2 := by simpa only [mem_compl_iff,not_not,mem_ball] using hy.2
    have ht := dist_triangle x y (a:Plane)
    rw [dist_eq_norm x y] at ht
    linarith
  have hh := (hpot (hp n) (hq n) (Z n) (ball (a:Plane) (ρ/2))ᶜ
    measurableSet_ball.compl (ρ/2) (half_pos hρ) x hx hfar).1
  rw [hlocal n] at hh
  have hs := localized_holder_energy_budget (hp n) (hE n).le hA hn.2 (hθ0 n) (hθ1 n)
  have hsC := mul_le_mul_of_nonneg_left hs hC.le
  have hmC := mul_le_mul_of_nonneg_left hm.1 hb
  rw [abs_of_nonneg (nonneg_on_closure D (Z n).positive_u (Z n).boundary_u hx)]
  apply lt_of_le_of_lt _ hnε
  change (Z n).u x≤B*(θ n)^((1:ℝ)/2)+(2*b)*E n
  dsimp only [B]
  change (Z n).u x≤_+b*_ at hh
  nlinarith

end PlanarPDE.OwnMassGreen
