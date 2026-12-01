import PowerParameterZeroSmooth

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

theorem parameterPowerExtension_analytic_of_pos {p : ℝ×ℝ} (hp : 0 < 1+p.1*p.2) :
    AnalyticAt ℝ parameterPowerExtension p := by
  have hlog : AnalyticAt ℝ (fun q : ℝ×ℝ => logQuotient (q.1*q.2)) p := by
    apply AnalyticAt.comp _ (analyticAt_fst.mul analyticAt_snd)
    change AnalyticAt ℝ logQuotient (p.1*p.2)
    exact logQuotient_analytic (by linarith)
  exact (analyticAt_snd.mul hlog).rexp'

theorem parameterPower_eventually_extension_of_pos {p : ℝ×ℝ} (hp : 0 < 1+p.1*p.2) :
    (fun q : ℝ×ℝ => parameterPower q.1 q.2) =ᶠ[𝓝[{q | 0 ≤ q.1}] p]
      parameterPowerExtension := by
  have ha : ∀ᶠ q : ℝ×ℝ in 𝓝 p, 0 < 1+q.1*q.2 :=
    (continuous_const.add (continuous_fst.mul continuous_snd)).continuousAt.eventually
      (Ioi_mem_nhds hp)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds ha] with q hq ha
  exact parameterPower_logQuotient hq ha

theorem parameterPower_contDiffWithinAt_of_pos {p : ℝ×ℝ}
    (hr : 0 ≤ p.1) (hp : 0 < 1+p.1*p.2) :
    ContDiffWithinAt ℝ ∞ (fun q : ℝ×ℝ => parameterPower q.1 q.2) {q | 0 ≤ q.1} p :=
  (parameterPowerExtension_analytic_of_pos hp).contDiffAt.contDiffWithinAt.congr_of_eventuallyEq
    (parameterPower_eventually_extension_of_pos hp) (parameterPower_logQuotient hr hp)

theorem parameterPower_analyticAt_of_pos {p : ℝ×ℝ}
    (hr : 0 < p.1) (hp : 0 < 1+p.1*p.2) :
    AnalyticAt ℝ (fun q : ℝ×ℝ => parameterPower q.1 q.2) p := by
  have hρ : ∀ᶠ q : ℝ×ℝ in 𝓝 p, 0 < q.1 :=
    continuous_fst.continuousAt.eventually (Ioi_mem_nhds hr)
  have ha : ∀ᶠ q : ℝ×ℝ in 𝓝 p, 0 < 1+q.1*q.2 :=
    (continuous_const.add (continuous_fst.mul continuous_snd)).continuousAt.eventually
      (Ioi_mem_nhds hp)
  have he : (fun q : ℝ×ℝ => parameterPower q.1 q.2) =ᶠ[𝓝 p] parameterPowerExtension := by
    filter_upwards [hρ,ha] with q hq ha
    exact parameterPower_logQuotient hq.le ha
  exact (parameterPowerExtension_analytic_of_pos hp).congr he.symm

theorem parameterPower_analyticAt_below_threshold {p : ℝ×ℝ}
    (hr : 0 < p.1) (hp : 1+p.1*p.2 < 0) :
    AnalyticAt ℝ (fun q : ℝ×ℝ => parameterPower q.1 q.2) p := by
  have hρ : ∀ᶠ q : ℝ×ℝ in 𝓝 p, 0 < q.1 :=
    continuous_fst.continuousAt.eventually (Ioi_mem_nhds hr)
  have ha : ∀ᶠ q : ℝ×ℝ in 𝓝 p, 1+q.1*q.2 < 0 :=
    (continuous_const.add (continuous_fst.mul continuous_snd)).continuousAt.eventually
      (Iio_mem_nhds hp)
  have he : (fun q : ℝ×ℝ => parameterPower q.1 q.2) =ᶠ[𝓝 p] (fun _ => 0) := by
    filter_upwards [hρ,ha] with q hq ha
    exact parameterPower_threshold_zero hq ha.le
  exact (analyticAt_const (v:=0)).congr he.symm

theorem parameterPower_contDiffAt_away_threshold {p : ℝ×ℝ}
    (hr : 0 < p.1) (hp : 1+p.1*p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℝ×ℝ => parameterPower q.1 q.2) p := by
  rcases lt_or_gt_of_ne hp with h | h
  · exact (parameterPower_analyticAt_below_threshold hr h).contDiffAt
  · exact (parameterPower_analyticAt_of_pos hr h).contDiffAt

end RadialPower

#print axioms RadialPower.parameterPowerExtension_analytic_of_pos
#print axioms RadialPower.parameterPower_eventually_extension_of_pos
#print axioms RadialPower.parameterPower_contDiffWithinAt_of_pos
#print axioms RadialPower.parameterPower_analyticAt_of_pos
#print axioms RadialPower.parameterPower_analyticAt_below_threshold
#print axioms RadialPower.parameterPower_contDiffAt_away_threshold
