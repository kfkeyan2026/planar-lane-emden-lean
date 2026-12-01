import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Filter
open scoped Topology
namespace RadialPower.LocalDefects

theorem tendsto_div_zero_of_sublinear_bounds {W L : ℕ → ℝ}
    (hW : ∀ᶠ n in atTop,0≤W n) (hL : Tendsto L atTop atTop)
    (hbound : ∀ ε : ℝ,0<ε → ∃ C : ℝ,∀ᶠ n in atTop,W n≤C+ε*L n) :
    Tendsto (fun n => W n/L n) atTop (𝓝 0) := by
  have hLp : ∀ᶠ n in atTop,0<L n := hL.eventually (eventually_gt_atTop 0)
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [hW,hLp] with n hn hln
    exact ha.trans_le (div_nonneg hn hln.le)
  · intro b hb
    obtain ⟨C,hC⟩ := hbound (b/2) (half_pos hb)
    have hClim : Tendsto (fun n => C/L n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hL
    have hCs := hClim.eventually (eventually_lt_nhds (half_pos hb))
    filter_upwards [hC,hLp,hCs] with n hn hln hcn
    calc
      W n/L n ≤ (C+(b/2)*L n)/L n := div_le_div_of_nonneg_right hn hln.le
      _ = C/L n+b/2 := by rw [add_div,mul_div_cancel_right₀ _ hln.ne']
      _ < b := by linarith

end RadialPower.LocalDefects
