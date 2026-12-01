import LinearFinitePotentialLocal
import RadialShootingParameterEstimates

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
noncomputable section
open Set Filter Metric MeasureTheory RadialShooting
open scoped Topology
namespace RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem entire_source_parameter_bound {s t S R r:ℝ}
    (hs:s≤S) (ht:t≤S) (hr:r∈Icc 0 R) :
    |Real.exp ((globalSolution s).v r)-Real.exp ((globalSolution t).v r)|+
      |Real.exp ((globalSolution s).u r)-Real.exp ((globalSolution t).u r)|≤
        ((1+Real.exp S)*Real.exp ((1+Real.exp S)*R^2))*|s-t| := by
  have hv:=exp_difference_le ((globalSolution s).decrease_and_tendsto.2.2.1 r hr.1).2
    ((globalSolution t).decrease_and_tendsto.2.2.1 r hr.1).2
  rw [Real.exp_zero,one_mul] at hv
  have hu:=exp_difference_le
    (((globalSolution s).decrease_and_tendsto.2.2.1 r hr.1).1.trans hs)
    (((globalSolution t).decrease_and_tendsto.2.2.1 r hr.1).1.trans ht)
  have hst:=solution_lipschitz (globalSolution t) (globalSolution s) ht hs hr.1
  have hR:0≤R := hr.1.trans hr.2
  have he:Real.exp ((1+Real.exp S)*r^2)≤Real.exp ((1+Real.exp S)*R^2) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (by nlinarith [hr.1,hr.2] : r^2≤R^2)
      (by positivity)
  have hst':|((globalSolution s).u r)-((globalSolution t).u r)|+
      |((globalSolution s).v r)-((globalSolution t).v r)|≤
      |s-t| * Real.exp ((1+Real.exp S)*R^2) :=
    hst.trans (mul_le_mul_of_nonneg_left he (abs_nonneg _))
  have hh:=mul_le_mul_of_nonneg_left hst' (show 0≤1+Real.exp S by positivity)
  nlinarith [abs_nonneg ((globalSolution s).u r-(globalSolution t).u r),
    mul_nonneg (Real.exp_pos S).le (abs_nonneg ((globalSolution s).v r-(globalSolution t).v r))]

/-- Actual finite first source derivatives converge locally uniformly on the
plane to the entire exponential potentials, even for moving central data. -/
theorem finite_potential_tendsto_locally_uniform
    {p q s:ℕ→ℝ} {s₀:ℝ} (a:∀n,PowerSolution (p n) (q n) (s n))
    (hp:Tendsto p atTop atTop) (hq:Tendsto q atTop atTop)
    (hs:Tendsto s atTop (𝓝 s₀)) (R:ℝ) :
    TendstoUniformlyOn (fun n (x:E)=>deriv (powerSource (p n)) ((a n).v ‖x‖))
      (fun x=>Real.exp ((globalSolution s₀).v ‖x‖)) atTop (closedBall 0 R) ∧
    TendstoUniformlyOn (fun n (x:E)=>deriv (powerSource (q n)) ((a n).u ‖x‖))
      (fun x=>Real.exp ((globalSolution s₀).u ‖x‖)) atTop (closedBall 0 R) := by
  by_cases hR:0≤R
  · let S:=|s₀|+1
    have hS:0≤S := by dsimp [S]; positivity
    have hs₀:s₀≤S := by dsimp [S]; linarith [le_abs_self s₀]
    obtain ⟨δ,K,hδ,hK,hbound⟩:=finite_potential_local_entire_bound S R hS hR
    have hpi:Tendsto (fun n=>1/p n) atTop (𝓝 (0:ℝ)) := by
      simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hp
    have hqi:Tendsto (fun n=>1/q n) atTop (𝓝 (0:ℝ)) := by
      simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hq
    let C:ℝ:=(1+Real.exp S)*Real.exp ((1+Real.exp S)*R^2)
    let err:ℕ→ℝ:=fun n=>K*(1/p n+1/q n)+C*|s n-s₀|
    have herr:Tendsto err atTop (𝓝 (0:ℝ)) := by
      simpa only [err,zero_add,mul_zero,sub_self,abs_zero] using
        ((hpi.add hqi).const_mul K).add (((hs.sub_const s₀).abs).const_mul C)
    have hsmall:∀ᶠn in atTop,1<p n ∧ 1<q n ∧ 1/p n≤δ ∧ 1/q n≤δ ∧ |s n|≤S :=
      (hp.eventually (eventually_gt_atTop 1)).and
        ((hq.eventually (eventually_gt_atTop 1)).and
          ((hpi.eventually (Iic_mem_nhds hδ)).and
            ((hqi.eventually (Iic_mem_nhds hδ)).and
              (hs.abs.eventually (Iic_mem_nhds (by dsimp [S]; linarith))))))
    have he:∀ᶠn in atTop,∀x∈closedBall (0:E) R,
        |deriv (powerSource (p n)) ((a n).v ‖x‖)-Real.exp ((globalSolution s₀).v ‖x‖)|+
        |deriv (powerSource (q n)) ((a n).u ‖x‖)-Real.exp ((globalSolution s₀).u ‖x‖)|≤err n := by
      filter_upwards [hsmall] with n hn x hx
      have hr:‖x‖∈Icc 0 R := ⟨norm_nonneg _,by simpa only [mem_closedBall,dist_zero_right] using hx⟩
      have hb:=hbound (p n) (q n) (s n) hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1
        hn.2.2.2.2 (a n) (globalSolution (s n)) ‖x‖ hr
      have hc:=entire_source_parameter_bound ((le_abs_self _).trans hn.2.2.2.2) hs₀ hr
      have hv:=abs_sub_le (deriv (powerSource (p n)) ((a n).v ‖x‖))
        (Real.exp ((globalSolution (s n)).v ‖x‖)) (Real.exp ((globalSolution s₀).v ‖x‖))
      have hu:=abs_sub_le (deriv (powerSource (q n)) ((a n).u ‖x‖))
        (Real.exp ((globalSolution (s n)).u ‖x‖)) (Real.exp ((globalSolution s₀).u ‖x‖))
      dsimp [err,C]
      linarith
    constructor <;> apply Metric.tendstoUniformlyOn_iff.mpr <;> intro ε hε
    · filter_upwards [he,herr.eventually (Iio_mem_nhds hε)] with n hn heps x hx
      rw [Real.dist_eq,abs_sub_comm]
      exact ((le_add_of_nonneg_right (abs_nonneg _)).trans (hn x hx)).trans_lt heps
    · filter_upwards [he,herr.eventually (Iio_mem_nhds hε)] with n hn heps x hx
      rw [Real.dist_eq,abs_sub_comm]
      exact ((le_add_of_nonneg_left (abs_nonneg _)).trans (hn x hx)).trans_lt heps
  · have he:closedBall (0:E) R=∅ := closedBall_eq_empty.mpr (lt_of_not_ge hR)
    simp only [he,tendstoUniformlyOn_empty, and_self]

end RadialPower.ProjectedLinear
