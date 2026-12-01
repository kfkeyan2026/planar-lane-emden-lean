import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Filter
open scoped Topology
namespace RadialPower.LocalDefects

/-- Exact finite-parameter identities imply the ratio limit only after both
normalized defects are shown to vanish. No defect smallness is implicit. -/
theorem ratio_limit_of_exact_defects {p q L a b Eu Ev : ℕ → ℝ} {a₀ b₀ : ℝ}
    (hqu : ∀ n,q n=a n*L n+Eu n) (hpv : ∀ n,p n=b n*L n+Ev n)
    (hL : Tendsto L atTop atTop) (ha : Tendsto a atTop (𝓝 a₀))
    (hb : Tendsto b atTop (𝓝 b₀)) (hb₀ : b₀ ≠ 0)
    (hEu : Tendsto (fun n => Eu n/L n) atTop (𝓝 0))
    (hEv : Tendsto (fun n => Ev n/L n) atTop (𝓝 0)) :
    Tendsto (fun n => q n/p n) atTop (𝓝 (a₀/b₀)) := by
  have hn : ∀ᶠ n in atTop,L n ≠ 0 :=
    (hL.eventually (eventually_gt_atTop 0)).mono (fun _ hn => ne_of_gt hn)
  have hqL : Tendsto (fun n => q n/L n) atTop (𝓝 a₀) := by
    have h := ha.add hEu
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [hn] with n hn
    rw [hqu n,add_div,mul_div_cancel_right₀ _ hn]
  have hpL : Tendsto (fun n => p n/L n) atTop (𝓝 b₀) := by
    have h := hb.add hEv
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [hn] with n hn
    rw [hpv n,add_div,mul_div_cancel_right₀ _ hn]
  apply (hqL.div hpL hb₀).congr'
  filter_upwards [hn] with n hn
  exact div_div_div_cancel_right₀ hn (q n) (p n)

end RadialPower.LocalDefects
