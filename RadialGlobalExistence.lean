import RadialFiniteExistence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
noncomputable section

namespace RadialShooting

theorem FiniteSolution.central_bounds {s R : ℝ} (sol : FiniteSolution s R)
    {r : ℝ} (hr : r ∈ Icc 0 R) : sol.u r ≤ s ∧ sol.v r ≤ 0 := by
  have hR : 0 ≤ R := hr.1.trans hr.2
  have hu := sol.equation_u.neg.strictMonoOn_Icc (R := R) (fun t ht => by
    rw [sol.source_u t ⟨ht.1.le,ht.2.le⟩,neg_neg]
    exact Real.exp_pos _)
  have hv := sol.equation_v.neg.strictMonoOn_Icc (R := R) (fun t ht => by
    rw [sol.source_v t ⟨ht.1.le,ht.2.le⟩,neg_neg]
    exact Real.exp_pos _)
  have hbU := hu.monotoneOn ⟨le_rfl,hR⟩ hr hr.1
  have hbV := hv.monotoneOn ⟨le_rfl,hR⟩ hr hr.1
  rw [sol.initial_u] at hbU
  rw [sol.initial_v] at hbV
  constructor <;> linarith

/-- Independently constructed finite solutions agree wherever their intervals
overlap. This follows from their actual equations and Volterra-Gronwall. -/
theorem FiniteSolution.agree {s R S r : ℝ} (a : FiniteSolution s R)
    (b : FiniteSolution s S) (hr : 0 ≤ r) (hrR : r ≤ R) (hrS : r ≤ S) :
    a.u r = b.u r ∧ a.v r = b.v r := by
  have hD := a.equation_u.sub b.equation_u
  have hE := a.equation_v.sub b.equation_v
  have hh := pair_forcing_bound hD hE (C := 1+Real.exp s) (H := 0)
    (by positivity) le_rfl hr (fun t ht => ?_)
  · simp only [a.initial_u,b.initial_u,a.initial_v,b.initial_v,sub_self,
      abs_zero,add_zero,mul_zero,zero_mul] at hh
    have hU : |a.u r-b.u r| = 0 := by linarith [abs_nonneg (a.u r-b.u r),abs_nonneg (a.v r-b.v r)]
    have hV : |a.v r-b.v r| = 0 := by linarith [abs_nonneg (a.u r-b.u r),abs_nonneg (a.v r-b.v r)]
    exact ⟨sub_eq_zero.mp (abs_eq_zero.mp hU),sub_eq_zero.mp (abs_eq_zero.mp hV)⟩
  · have ha := a.central_bounds ⟨ht.1,ht.2.trans hrR⟩
    have hb := b.central_bounds ⟨ht.1,ht.2.trans hrS⟩
    rw [a.source_u t ⟨ht.1,ht.2.trans hrR⟩,b.source_u t ⟨ht.1,ht.2.trans hrS⟩,
      a.source_v t ⟨ht.1,ht.2.trans hrR⟩,b.source_v t ⟨ht.1,ht.2.trans hrS⟩]
    simp only [neg_sub_neg,abs_sub_comm (Real.exp (b.v t)),abs_sub_comm (Real.exp (b.u t)),add_zero]
    have hU := exp_difference_le ha.1 hb.1
    have hV := exp_difference_le ha.2 hb.2
    rw [Real.exp_zero,one_mul] at hV
    nlinarith [abs_nonneg (a.u t-b.u t),mul_nonneg (Real.exp_pos s).le (abs_nonneg (a.v t-b.v t))]

lemma even_apply_abs {f : ℝ → ℝ} (hf : Function.Even f) (r : ℝ) : f |r|=f r := by
  by_cases hr : 0 ≤ r
  · rw [abs_of_nonneg hr]
  · rw [abs_of_neg (lt_of_not_ge hr)]
    exact hf r

def globalU (s r : ℝ) : ℝ := (finiteSolution s (R := |r|+1) (by positivity)).u r
def globalV (s r : ℝ) : ℝ := (finiteSolution s (R := |r|+1) (by positivity)).v r

theorem global_agrees_finite {s R r : ℝ} (sol : FiniteSolution s R) (hr : |r| ≤ R) :
    globalU s r = sol.u r ∧ globalV s r = sol.v r := by
  let a := finiteSolution s (R := |r|+1) (by positivity)
  have hh := a.agree sol (abs_nonneg r) (by linarith : |r| ≤ |r|+1) hr
  rw [even_apply_abs a.even_u r,even_apply_abs sol.even_u r,
    even_apply_abs a.even_v r,even_apply_abs sol.even_v r] at hh
  exact hh

theorem global_locally_agrees {s R r : ℝ} (sol : FiniteSolution s R) (hr : |r| < R) :
    globalU s =ᶠ[𝓝 r] sol.u ∧ globalV s =ᶠ[𝓝 r] sol.v := by
  have hn := (continuous_abs.tendsto r).eventually (gt_mem_nhds hr)
  constructor
  · filter_upwards [hn] with t ht
    exact (global_agrees_finite sol ht.le).1
  · filter_upwards [hn] with t ht
    exact (global_agrees_finite sol ht.le).2

theorem global_derivative_agrees {s R r : ℝ} (sol : FiniteSolution s R)
    (hr : 0 ≤ r) (hrR : r < R) :
    HasDerivAt (globalU s) (sol.du r) r ∧ HasDerivAt (globalV s) (sol.dv r) r := by
  have he := global_locally_agrees sol (r := r) (by simpa only [abs_of_nonneg hr] using hrR)
  exact ⟨(sol.equation_u.derivative r hr).congr_of_eventuallyEq he.1,
    (sol.equation_v.derivative r hr).congr_of_eventuallyEq he.2⟩

theorem global_functions_continuous (s : ℝ) :
    ContinuousOn (globalU s) (Ici 0) ∧ ContinuousOn (globalV s) (Ici 0) := by
  constructor <;> intro r hr
  · exact (global_derivative_agrees (finiteSolution s (R := r+1) (by change 0 ≤ r at hr; linarith))
      hr (by linarith)).1.continuousAt.continuousWithinAt
  · exact (global_derivative_agrees (finiteSolution s (R := r+1) (by change 0 ≤ r at hr; linarith))
      hr (by linarith)).2.continuousAt.continuousWithinAt

theorem global_slopes_continuous (s : ℝ) :
    ContinuousOn (deriv (globalU s)) (Ici 0) ∧ ContinuousOn (deriv (globalV s)) (Ici 0) := by
  have hloc (r : ℝ) (hr : 0 ≤ r) :
      ContinuousWithinAt (deriv (globalU s)) (Ici 0) r ∧
        ContinuousWithinAt (deriv (globalV s)) (Ici 0) r := by
    let sol := finiteSolution s (R := r+1) (by linarith)
    have hn : ∀ᶠ t : ℝ in 𝓝[Ici 0] r, 0 ≤ t ∧ t < r+1 := by
      filter_upwards [self_mem_nhdsWithin,
        (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show r < r+1 by linarith)))] with t ht hu
      exact ⟨ht,hu⟩
    have hd := global_derivative_agrees sol hr (by linarith)
    constructor
    · change Tendsto (deriv (globalU s)) (𝓝[Ici 0] r) (𝓝 (deriv (globalU s) r))
      rw [hd.1.deriv]
      apply (sol.equation_u.continuous_slope r hr).congr'
      filter_upwards [hn] with t ht
      exact (global_derivative_agrees sol ht.1 ht.2).1.deriv.symm
    · change Tendsto (deriv (globalV s)) (𝓝[Ici 0] r) (𝓝 (deriv (globalV s) r))
      rw [hd.2.deriv]
      apply (sol.equation_v.continuous_slope r hr).congr'
      filter_upwards [hn] with t ht
      exact (global_derivative_agrees sol ht.1 ht.2).2.deriv.symm
  exact ⟨fun r hr => (hloc r hr).1,fun r hr => (hloc r hr).2⟩

theorem global_second_derivatives (s : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (deriv (globalU s)) (-Real.exp (globalV s r)-deriv (globalU s) r/r) r ∧
      HasDerivAt (deriv (globalV s)) (-Real.exp (globalU s r)-deriv (globalV s) r/r) r := by
  let sol := finiteSolution s (R := r+1) (by linarith)
  have hd := global_derivative_agrees sol hr.le (by linarith)
  have he := global_agrees_finite sol (by rw [abs_of_pos hr]; linarith)
  have hn : ∀ᶠ t : ℝ in 𝓝 r, 0 < t ∧ t < r+1 := Ioo_mem_nhds hr (by linarith)
  have hdu : deriv (globalU s) =ᶠ[𝓝 r] sol.du := by
    filter_upwards [hn] with t ht
    exact (global_derivative_agrees sol ht.1.le ht.2).1.deriv
  have hdv : deriv (globalV s) =ᶠ[𝓝 r] sol.dv := by
    filter_upwards [hn] with t ht
    exact (global_derivative_agrees sol ht.1.le ht.2).2.deriv
  constructor
  · have h := (sol.equation_u.equation r hr).congr_of_eventuallyEq hdu
    rw [sol.source_u r ⟨hr.le,by linarith⟩,←he.2,←hd.1.deriv] at h
    exact h
  · have h := (sol.equation_v.equation r hr).congr_of_eventuallyEq hdv
    rw [sol.source_v r ⟨hr.le,by linarith⟩,←he.1,←hd.2.deriv] at h
    exact h

/-- Actual global existence for the singular radial initial-value problem,
constructed from finite-interval Banach fixed points and their uniqueness. -/
def globalSolution (s : ℝ) : Solution s := by
  have hc := global_functions_continuous s
  have hdc := global_slopes_continuous s
  have hd (r : ℝ) (hr : 0 ≤ r) :
      HasDerivAt (globalU s) (deriv (globalU s) r) r ∧
        HasDerivAt (globalV s) (deriv (globalV s) r) r := by
    have h := global_derivative_agrees (finiteSolution s (R := r+1) (by linarith)) hr (by linarith)
    exact ⟨h.1.differentiableAt.hasDerivAt,h.2.differentiableAt.hasDerivAt⟩
  have hz := global_agrees_finite (finiteSolution s (R := 1) (by norm_num))
    (r := 0) (by norm_num)
  have hdz := global_derivative_agrees (finiteSolution s (R := 1) (by norm_num))
    (r := 0) le_rfl (by norm_num)
  refine { u := globalU s
           v := globalV s
           du := deriv (globalU s)
           dv := deriv (globalV s)
           equation_u := ?_
           equation_v := ?_
           initial_u := ?_
           initial_v := ?_
           initial_du := ?_
           initial_dv := ?_ }
  · exact ⟨hc.1,hdc.1,(Real.continuous_exp.comp_continuousOn hc.2).neg,
      fun r hr => (hd r hr).1,fun _ hr => (global_second_derivatives s hr).1⟩
  · exact ⟨hc.2,hdc.2,(Real.continuous_exp.comp_continuousOn hc.1).neg,
      fun r hr => (hd r hr).2,fun _ hr => (global_second_derivatives s hr).2⟩
  · exact hz.1.trans (finiteSolution s (R := 1) (by norm_num)).initial_u
  · exact hz.2.trans (finiteSolution s (R := 1) (by norm_num)).initial_v
  · exact hdz.1.deriv.trans (finiteSolution s (R := 1) (by norm_num)).initial_du
  · exact hdz.2.deriv.trans (finiteSolution s (R := 1) (by norm_num)).initial_dv

theorem exists_global_solution (s : ℝ) : Nonempty (Solution s) := ⟨globalSolution s⟩

end RadialShooting

#print axioms RadialShooting.FiniteSolution.agree
#print axioms RadialShooting.globalSolution
#print axioms RadialShooting.exists_global_solution
