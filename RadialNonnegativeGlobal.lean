import RadialNonnegativeFinite
import RadialGlobalExistence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section
namespace RadialNonnegative

structure Solution (D : SourceData) (s : ℝ) where
  u : ℝ → ℝ
  v : ℝ → ℝ
  du : ℝ → ℝ
  dv : ℝ → ℝ
  equation_u : RegularEquation u du (fun r => -D.F (v r))
  equation_v : RegularEquation v dv (fun r => -D.G (u r))
  initial_u : u 0 = s
  initial_v : v 0 = 0
  initial_du : du 0 = 0
  initial_dv : dv 0 = 0

def globalU (D : SourceData) (s r : ℝ) : ℝ := (finiteSolution D s (R := |r|+1) (by positivity)).u r
def globalV (D : SourceData) (s r : ℝ) : ℝ := (finiteSolution D s (R := |r|+1) (by positivity)).v r

theorem global_agrees_finite {D : SourceData} {s R r : ℝ} (sol : FiniteSolution D s R) (hr : |r| ≤ R) :
    globalU D s r = sol.u r ∧ globalV D s r = sol.v r := by
  let a := finiteSolution D s (R := |r|+1) (by positivity)
  have hh := a.agree sol (abs_nonneg r) (by linarith : |r| ≤ |r|+1) hr
  rw [even_apply_abs a.even_u r,even_apply_abs sol.even_u r,
    even_apply_abs a.even_v r,even_apply_abs sol.even_v r] at hh
  exact hh

theorem global_locally_agrees {D : SourceData} {s R r : ℝ} (sol : FiniteSolution D s R) (hr : |r| < R) :
    globalU D s =ᶠ[𝓝 r] sol.u ∧ globalV D s =ᶠ[𝓝 r] sol.v := by
  have hn := (continuous_abs.tendsto r).eventually (gt_mem_nhds hr)
  constructor
  · filter_upwards [hn] with t ht
    exact (global_agrees_finite sol ht.le).1
  · filter_upwards [hn] with t ht
    exact (global_agrees_finite sol ht.le).2

theorem global_derivative_agrees {D : SourceData} {s R r : ℝ} (sol : FiniteSolution D s R)
    (hr : 0 ≤ r) (hrR : r < R) :
    HasDerivAt (globalU D s) (sol.du r) r ∧ HasDerivAt (globalV D s) (sol.dv r) r := by
  have he := global_locally_agrees sol (r := r) (by simpa only [abs_of_nonneg hr] using hrR)
  exact ⟨(sol.equation_u.derivative r hr).congr_of_eventuallyEq he.1,
    (sol.equation_v.derivative r hr).congr_of_eventuallyEq he.2⟩

theorem global_functions_continuous (D : SourceData) (s : ℝ) :
    ContinuousOn (globalU D s) (Ici 0) ∧ ContinuousOn (globalV D s) (Ici 0) := by
  constructor <;> intro r hr
  · exact (global_derivative_agrees (finiteSolution D s (R := r+1) (by change 0 ≤ r at hr; linarith))
      hr (by linarith)).1.continuousAt.continuousWithinAt
  · exact (global_derivative_agrees (finiteSolution D s (R := r+1) (by change 0 ≤ r at hr; linarith))
      hr (by linarith)).2.continuousAt.continuousWithinAt

theorem global_slopes_continuous (D : SourceData) (s : ℝ) :
    ContinuousOn (deriv (globalU D s)) (Ici 0) ∧ ContinuousOn (deriv (globalV D s)) (Ici 0) := by
  have hloc (r : ℝ) (hr : 0 ≤ r) :
      ContinuousWithinAt (deriv (globalU D s)) (Ici 0) r ∧
        ContinuousWithinAt (deriv (globalV D s)) (Ici 0) r := by
    let sol := finiteSolution D s (R := r+1) (by linarith)
    have hn : ∀ᶠ t : ℝ in 𝓝[Ici 0] r, 0 ≤ t ∧ t < r+1 := by
      filter_upwards [self_mem_nhdsWithin,
        (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show r < r+1 by linarith)))] with t ht hu
      exact ⟨ht,hu⟩
    have hd := global_derivative_agrees sol hr (by linarith)
    constructor
    · change Tendsto (deriv (globalU D s)) (𝓝[Ici 0] r) (𝓝 (deriv (globalU D s) r))
      rw [hd.1.deriv]
      apply (sol.equation_u.continuous_slope r hr).congr'
      filter_upwards [hn] with t ht
      exact (global_derivative_agrees sol ht.1 ht.2).1.deriv.symm
    · change Tendsto (deriv (globalV D s)) (𝓝[Ici 0] r) (𝓝 (deriv (globalV D s) r))
      rw [hd.2.deriv]
      apply (sol.equation_v.continuous_slope r hr).congr'
      filter_upwards [hn] with t ht
      exact (global_derivative_agrees sol ht.1 ht.2).2.deriv.symm
  exact ⟨fun r hr => (hloc r hr).1,fun r hr => (hloc r hr).2⟩

theorem global_second_derivatives (D : SourceData) (s : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (deriv (globalU D s)) (-D.F (globalV D s r)-deriv (globalU D s) r/r) r ∧
      HasDerivAt (deriv (globalV D s)) (-D.G (globalU D s r)-deriv (globalV D s) r/r) r := by
  let sol := finiteSolution D s (R := r+1) (by linarith)
  have hd := global_derivative_agrees sol hr.le (by linarith)
  have he := global_agrees_finite sol (by rw [abs_of_pos hr]; linarith)
  have hn : ∀ᶠ t : ℝ in 𝓝 r, 0 < t ∧ t < r+1 := Ioo_mem_nhds hr (by linarith)
  have hdu : deriv (globalU D s) =ᶠ[𝓝 r] sol.du := by
    filter_upwards [hn] with t ht
    exact (global_derivative_agrees sol ht.1.le ht.2).1.deriv
  have hdv : deriv (globalV D s) =ᶠ[𝓝 r] sol.dv := by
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
def globalSolution (D : SourceData) (s : ℝ) : Solution D s := by
  have hc := global_functions_continuous D s
  have hdc := global_slopes_continuous D s
  have hd (r : ℝ) (hr : 0 ≤ r) :
      HasDerivAt (globalU D s) (deriv (globalU D s) r) r ∧
        HasDerivAt (globalV D s) (deriv (globalV D s) r) r := by
    have h := global_derivative_agrees (finiteSolution D s (R := r+1) (by linarith)) hr (by linarith)
    exact ⟨h.1.differentiableAt.hasDerivAt,h.2.differentiableAt.hasDerivAt⟩
  have hz := global_agrees_finite (finiteSolution D s (R := 1) (by norm_num))
    (r := 0) (by norm_num)
  have hdz := global_derivative_agrees (finiteSolution D s (R := 1) (by norm_num))
    (r := 0) le_rfl (by norm_num)
  refine { u := globalU D s
           v := globalV D s
           du := deriv (globalU D s)
           dv := deriv (globalV D s)
           equation_u := ?_
           equation_v := ?_
           initial_u := ?_
           initial_v := ?_
           initial_du := ?_
           initial_dv := ?_ }
  · exact ⟨hc.1,hdc.1,(D.continuousF.comp_continuousOn hc.2).neg,
      fun r hr => (hd r hr).1,fun _ hr => (global_second_derivatives D s hr).1⟩
  · exact ⟨hc.2,hdc.2,(D.continuousG.comp_continuousOn hc.1).neg,
      fun r hr => (hd r hr).2,fun _ hr => (global_second_derivatives D s hr).2⟩
  · exact hz.1.trans (finiteSolution D s (R := 1) (by norm_num)).initial_u
  · exact hz.2.trans (finiteSolution D s (R := 1) (by norm_num)).initial_v
  · exact hdz.1.deriv.trans (finiteSolution D s (R := 1) (by norm_num)).initial_du
  · exact hdz.2.deriv.trans (finiteSolution D s (R := 1) (by norm_num)).initial_dv

theorem exists_global_solution (D : SourceData) (s : ℝ) : Nonempty (Solution D s) := ⟨globalSolution D s⟩

end RadialNonnegative

#print axioms RadialNonnegative.global_agrees_finite
#print axioms RadialNonnegative.global_locally_agrees
#print axioms RadialNonnegative.global_derivative_agrees
#print axioms RadialNonnegative.global_functions_continuous
#print axioms RadialNonnegative.global_slopes_continuous
#print axioms RadialNonnegative.global_second_derivatives
#print axioms RadialNonnegative.globalSolution
#print axioms RadialNonnegative.exists_global_solution
