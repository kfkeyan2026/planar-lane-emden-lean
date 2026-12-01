import NecessaryLogMomentTightness

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace RadialPower.LocalDefects
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Only eventual core and mass bounds are needed; finite prefixes impose
no artificial uniformity condition on a locally converging sequence. -/
theorem normalized_log_moment_of_eventual_tightness
    {f : ℕ → E → ℝ} {R L : ℕ → ℝ} {C M : ℝ}
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hL : Tendsto L atTop atTop)
    (hR : ∀ᶠ n in atTop, 1 ≤ R n)
    (hlogR : ∀ᶠ n in atTop, Real.log (R n) ≤ 2*L n)
    (hfm : ∀ n, Measurable (f n)) (hfn : ∀ n x, 0 ≤ f n x)
    (hfi : ∀ n, IntegrableOn (f n) (ball (0 : E) (R n)))
    (hlogi : ∀ n, IntegrableOn (fun x : E => |Real.log ‖x‖| * f n x)
      (ball (0 : E) (R n)))
    (hcore : ∀ᶠ n in atTop, ∀ x∈ball (0 : E) 1, f n x ≤ C)
    (hmass : ∀ᶠ n in atTop, (∫ x in ball (0 : E) (R n), f n x) ≤ M)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 1 ≤ K ∧
      ∀ᶠ n in atTop, (∫ x in {x : E | K < ‖x‖ ∧ ‖x‖ < R n}, f n x) ≤ ε) :
    Tendsto (fun n => (∫ x in ball (0 : E) (R n), |Real.log ‖x‖| * f n x)/L n)
      atTop (𝓝 0) := by
  apply tendsto_div_zero_of_sublinear_bounds
  · exact Filter.Eventually.of_forall (fun n => integral_nonneg
      (fun x => mul_nonneg (abs_nonneg _) (hfn n x)))
  · exact hL
  · intro ε hε
    obtain ⟨K,hK,htail⟩ := htight (ε/2) (half_pos hε)
    refine ⟨C*(∫ x in ball (0 : E) 1, |Real.log ‖x‖|)+Real.log K*M, ?_⟩
    filter_upwards [hR,hlogR,htail,hL.eventually (eventually_gt_atTop 0),hcore,hmass]
      with n hr hl ht hp hc hm
    have hb := log_moment_truncation_bound hK hr hp.le hl hC hM
      (hfm n) (hfn n) (hfi n) (hlogi n) hc hm
    have htailmul := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*L n by positivity)
    nlinarith only [hb,htailmul]

end RadialPower.LocalDefects
